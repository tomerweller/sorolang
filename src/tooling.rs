use crate::{Source, format_error, syntax};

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
    /// Reindent the entry source and check that its compiled bytes are unchanged.
    pub fn format(&self) -> Result<String, String> {
        let src = self.text;
        let tokens = syntax::lex(src).map_err(|(at, e)| format_error(src, at, e))?;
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
        let src = &lines;
        let lexed = syntax::lex(src).map_err(|(at, e)| format_error(src, at, e))?;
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
        let check_tokens = || -> Result<(), String> {
            let after =
                syntax::lex(&formatted).map_err(|(at, e)| format_error(&formatted, at, e))?;
            if lexed.len() != after.len() || lexed.iter().zip(&after).any(|((a, _), (b, _))| a != b)
            {
                return Err("formatting changed token sequence".into());
            }
            Ok(())
        };
        if lexed.first().is_some_and(|&(t, _)| t != "contract") {
            check_tokens()?;
            return Ok(formatted);
        }
        match self.compile(crate::DEFAULT_PROTOCOL) {
            Ok(before) => {
                if before != Source::new(&formatted, self.dir).compile(crate::DEFAULT_PROTOCOL)? {
                    return Err("formatting changed generated code".into());
                }
            }
            Err(err)
                if err.contains(&format!(
                    "unavailable on protocol {}",
                    crate::DEFAULT_PROTOCOL
                )) =>
            {
                if self.compile(28)? != Source::new(&formatted, self.dir).compile(28)? {
                    return Err("formatting changed generated code".into());
                }
            }
            Err(err) => {
                if syntax::parse_suite(self.text, self.dir).is_ok() {
                    check_tokens()?;
                    syntax::parse_suite(&formatted, self.dir)
                        .map_err(|(at, e)| format_error(&formatted, at, e))?;
                } else {
                    return Err(err);
                }
            }
        }
        Ok(formatted)
    }
}
