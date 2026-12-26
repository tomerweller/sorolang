//! Single source of truth for upstream repository revisions and shared parity SHA-256 pins.
use serde::Deserialize;
use std::collections::BTreeMap;
use std::sync::OnceLock;

#[derive(Deserialize)]
struct Manifest {
    repos: BTreeMap<String, [String; 2]>,
    sha256: BTreeMap<String, String>,
}

fn manifest() -> &'static Manifest {
    static PINS: OnceLock<Manifest> = OnceLock::new();
    PINS.get_or_init(|| {
        serde_json::from_str(include_str!("../../../conformance/pins.json"))
            .expect("invalid conformance/pins.json")
    })
}

pub(super) fn revision(repo: &str) -> &'static str {
    manifest()
        .repos
        .get(repo)
        .unwrap_or_else(|| panic!("unknown pinned repo: {repo}"))[1]
        .as_str()
}

pub(super) fn sha256(key: &str) -> &'static str {
    manifest()
        .sha256
        .get(key)
        .unwrap_or_else(|| panic!("unknown pinned sha256: {key}"))
        .as_str()
}

#[test]
fn pins_manifest_has_valid_git_revisions_and_sha256_digests() {
    let is_lower_hex = |s: &str, len: usize| {
        s.len() == len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    };
    let data = manifest();
    let expected_repos = [
        "aquarius",
        "blend",
        "governor",
        "nethermind",
        "oz",
        "pagebook",
        "reflector",
        "soroswap",
        "stellar",
    ];
    let actual_repos: Vec<&str> = data.repos.keys().map(String::as_str).collect();
    assert_eq!(actual_repos, expected_repos);
    for (key, [repo, rev]) in &data.repos {
        assert!(repo.contains('/'), "invalid repo slug for {key}: {repo}");
        assert!(is_lower_hex(rev, 40), "invalid git SHA for {key}: {rev}");
        assert_eq!(revision(key), rev.as_str());
    }
    assert!(!data.sha256.is_empty());
    for (key, digest) in &data.sha256 {
        assert!(
            is_lower_hex(digest, 64),
            "invalid SHA-256 for {key}: {digest}"
        );
        assert_eq!(sha256(key), digest.as_str());
    }
    let aquarius = include_str!("../../../conformance/aquarius-markers.txt")
        .lines()
        .find(|line| line.starts_with("aquarius_calculator\t"))
        .unwrap()
        .rsplit('\t')
        .next()
        .unwrap();
    assert_eq!(sha256("aquarius_calculator_sdk"), aquarius);
}
