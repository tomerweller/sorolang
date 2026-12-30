use crate::{Source, diagnostic::format_location, syntax};

/// Reindent without changing comments, literals, or the token sequence.
pub fn format_source(src: &str) -> Result<String, String> {
    Source::new(src, std::path::Path::new(".")).format()
}

fn scan_comment_depth(text: &str, mut depth: usize) -> usize {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if depth == 0 && bytes[i..].starts_with(b"//") {
            break;
        }
        if bytes[i..].starts_with(b"/*") {
            depth += 1;
            i += 2;
        } else if depth > 0 && bytes[i..].starts_with(b"*/") {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    depth
}

impl Source<'_> {
    /// Preserve the entry's tokens and, for buildable contracts, its compiled bytes.
    pub fn format(&self) -> Result<String, String> {
        let src = self.text;
        let tokens = syntax::lex(src).map_err(|(at, e)| format_location(src, at, &e))?;
        // Split statement separators only at lexer token boundaries. Preserve
        // comments and semicolons inside literals, including escaped quotes.
        let mut lines = String::new();
        let mut start = 0;
        for pair in tokens.windows(2) {
            let (tok, i) = pair[0];
            let (next, j) = pair[1];
            if tok == ";"
                && !matches!(next, "}" | "")
                && src[i + 1..j].bytes().all(|b| matches!(b, b' ' | b'\t'))
            {
                lines.push_str(&src[start..=i]);
                lines.push('\n');
                start = j;
            }
        }
        lines.push_str(&src[start..]);
        let lines = lines.replace("\r\n", "\n").replace('\r', "\n");
        let src = &lines;
        let lexed = syntax::lex(src).map_err(|(at, e)| format_location(src, at, &e))?;
        let mut iter = lexed.iter().copied().peekable();
        let mut formatted = String::new();
        let (mut pos, mut depth, mut comment_depth) = (0usize, 0usize, 0usize);
        for line in src.split_inclusive('\n') {
            let end = pos + line.len();
            if comment_depth > 0 {
                // Preserve interior lines of multi-line block comments verbatim.
                formatted.push_str(line.trim_end_matches('\n'));
                formatted.push('\n');
            } else {
                let text = line.trim();
                let leading_close = iter.peek().is_some_and(|&(tok, i)| {
                    i < end
                        && matches!(tok, "}" | ")" | "]")
                        && src[pos..i].bytes().all(|b| b.is_ascii_whitespace())
                });
                let indent = depth.saturating_sub(usize::from(leading_close));
                if !text.is_empty() {
                    formatted += &"    ".repeat(indent);
                    formatted += text;
                }
                formatted.push('\n');
            }
            let mut cursor = pos;
            while let Some(&(tok, i)) = iter.peek() {
                if i >= end {
                    break;
                }
                comment_depth = scan_comment_depth(&src[cursor..i], comment_depth);
                match tok {
                    "{" | "(" | "[" => depth += 1,
                    "}" | ")" | "]" => depth = depth.saturating_sub(1),
                    _ => {}
                }
                cursor = i + tok.len();
                iter.next();
            }
            comment_depth = scan_comment_depth(&src[cursor..end], comment_depth);
            pos = end;
        }
        // The WASM excludes inline tests. Check the entire transformation,
        // including line splitting, against the original source.
        let after =
            syntax::lex(&formatted).map_err(|(at, e)| format_location(&formatted, at, &e))?;
        if tokens.iter().map(|t| t.0).ne(after.iter().map(|t| t.0)) {
            return Err("formatting changed token sequence".into());
        }
        if tokens.first().is_none_or(|&(t, _)| t != "contract") {
            return Ok(formatted);
        }
        match self.compile() {
            Ok(before) => {
                if before != Source::new(&formatted, self.dir).compile()? {
                    return Err("formatting changed generated code".into());
                }
            }
            Err(err) => {
                let suite =
                    |text: &str| syntax::SuiteSource::inline(text.to_owned()).parse(self.dir);
                if suite(self.text).is_err() {
                    return Err(err);
                }
                suite(&formatted)?;
            }
        }
        Ok(formatted)
    }
}

#[test]
fn formatting_preserves_tokens_in_inline_tests_and_fragments() {
    let body = r#"test "escaped \"quotes\"; /*" {
/* outer
  /* inner */ }
*/ assert text() == "a;\"b"; assert true
}"#;
    let suite =
        format!("contract C {{\r\npub fn text() -> String {{ return \"a;\\\"b\" }}\r}}\r\n{body}");
    for src in [suite.as_str(), body] {
        let formatted = format_source(src).unwrap();
        assert!(formatted.contains(";\n    assert true"), "{formatted}");
        assert_eq!(format_source(&formatted).unwrap(), formatted);
        let tokens = |s: &str| {
            syntax::lex(s)
                .unwrap()
                .into_iter()
                .map(|(token, _)| token.to_owned())
                .collect::<Vec<_>>()
        };
        assert_eq!(tokens(src), tokens(&formatted));
    }
}
