use super::*;
pub fn lex(src: &str) -> Result<Vec<(&str, usize)>> {
    scan(src, &mut BTreeMap::new())
}

pub(super) fn scan<'a>(
    src: &'a str,
    docs: &mut BTreeMap<usize, String>,
) -> Result<Vec<(&'a str, usize)>> {
    let mut tokens = vec![];
    let mut pending = Vec::new();
    let mut i = 0;
    let bytes = src.as_bytes();
    while i < bytes.len() {
        let start = i;
        let b = bytes[i];
        i += 1;
        if b.is_ascii_whitespace() {
            continue;
        }
        if src[start..].starts_with("//") {
            i = src[start..].find('\n').map_or(src.len(), |n| start + n);
            if let Some(text) = src[start..i]
                .strip_prefix("///")
                .filter(|v| !v.starts_with('/'))
            {
                pending.push(text.trim());
            } else {
                pending.clear();
            }
            continue;
        }
        if bytes[start..].starts_with(b"/*") {
            // Count nested comments without recursing. Scan bytes, since a
            // comment can contain UTF-8 even where identifiers are ASCII.
            i += 1;
            let mut depth = 1usize;
            while depth != 0 {
                match bytes.get(i..i + 2) {
                    Some(b"/*") => depth += 1,
                    Some(b"*/") => depth -= 1,
                    Some(_) => {
                        i += 1;
                        continue;
                    }
                    None => return Err((start, "unterminated block comment".into())),
                }
                i += 2;
            }
            let text = &src[start + 2..i - 2];
            if let Some(doc) = text.strip_prefix('*').filter(|v| !v.starts_with('*')) {
                pending.extend(doc.trim().lines().map(|line| {
                    let line = line.trim();
                    line.strip_prefix('*').unwrap_or(line).trim()
                }));
            } else {
                pending.clear();
            }
            continue;
        }
        if !pending.is_empty() {
            docs.insert(start, pending.join("\n"));
            pending.clear();
        }
        if b.is_ascii_alphanumeric() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1
            }
        } else if matches!(b, b'\'' | b'"') {
            while i < bytes.len() && bytes[i] != b && bytes[i] != b'\n' {
                if b == b'"' && bytes[i] == b'\\' {
                    i += 1;
                    if !matches!(bytes.get(i), Some(b'"' | b'\\' | b'n' | b'r' | b't')) {
                        return Err((i - 1, "invalid escape".into()));
                    }
                }
                i += 1
            }
            if bytes.get(i) != Some(&b) {
                return Err((start, "unterminated literal".into()));
            }
            i += 1;
        } else if ["->", "==", "!=", ">=", "<=", "=>", "&&", "||", "++", "??"]
            .iter()
            .any(|s| src[start..].starts_with(s))
        {
            i += 1;
        } else if !b"{}()[]:;,.=+-*/%<>!?".contains(&b) {
            return Err((start, "unexpected character".into()));
        }
        tokens.push((&src[start..i], start));
    }
    tokens.push(("", src.len()));
    Ok(tokens)
}
