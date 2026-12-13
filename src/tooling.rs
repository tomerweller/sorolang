use crate::{Source, syntax};

/// Reindent without changing comments, literals, or the token sequence.
pub fn format_source(src: &str) -> Result<String, String> {
    Source::new(src, std::path::Path::new(".")).format()
}
impl Source<'_> {
    /// Reindent the entry source and check that its compiled bytes are unchanged.
    pub fn format(&self) -> Result<String, String> {
        let src = self.text;
        let tokens = syntax::lex(src).map_err(|(_, e)| e)?;
        let mut iter = tokens.into_iter().peekable();
        let mut formatted = String::new();
        let (mut pos, mut depth) = (0usize, 0usize);
        for line in src.split_inclusive('\n') {
            let end = pos + line.len();
            let text = line.trim();
            let indent = depth.saturating_sub(usize::from(text.starts_with(['}', ')', ']'])));
            if !text.is_empty() {
                formatted += &"    ".repeat(indent);
                formatted += text;
            }
            formatted.push('\n');
            while let Some(&(tok, i)) = iter.peek() {
                if i >= end {
                    break;
                }
                match tok {
                    "{" | "(" | "[" => depth += 1,
                    "}" | ")" | "]" => depth = depth.saturating_sub(1),
                    _ => {}
                }
                iter.next();
            }
            pos = end;
        }
        if self.compile(30)? != Source::new(&formatted, self.dir).compile(30)? {
            return Err("formatting changed generated code".into());
        }
        Ok(formatted)
    }
}
