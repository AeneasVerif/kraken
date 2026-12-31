use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt::Write as FmtWrite;
use std::fs;
use std::io::{Read as IoRead, Write as IoWrite};
use std::path::{Path, PathBuf};

use flate2::{Compression, GzBuilder};

/// Complete allowlist of custom crates & drivers required to build `bao1x-httpd`
/// reproducibly from `/src.tar.gz`.
const ALLOWED_CRATES: &[&str] = &[
    "bao-traits",
    "bao1x-boot-rt",
    "bao1x-usb-core",
    "bao1x-usb-ncm",
    "tls-slim",
    "ssh-slim",
    "ssh-mldsa44",
    "bao-sftp",
    "http-core",
    "bao-tcp-fast",
    "bao-server",
    "bao-sim-host",
    "acme-min",
    "bao1x-acme-net",
    "bao1x-zkne-sym",
    "bao1x-p256-bio",
    "bao1x-mlkem-bio",
    "bao1x-bio-loader",
    "bao1x-rram-vault",
    "bao1x-telemetry",
    "status-page",
    "src-browser",
];

const ALLOWED_BINS: &[&str] = &["bao1x-httpd"];

/// Static web assets needed by `crates/http-core/build.rs`.
const ALLOWED_SITE_FILES: &[&str] = &[
    "crates/http-core/site/favicon.svg",
    "crates/http-core/site/robots.txt",
];

/// Explicitly allowlisted public site-customization guide at workspace root.
/// Arbitrary `.md` files remain blocked so internal notes can never leak.
const ALLOWED_ROOT_DOCS: &[&str] = &["README.md"];

/// Audited live production BIO binary blobs (`bio-3plus1-ghash` + `pq-mlkem768` = 7 blobs total),
/// each pinned by exact SHA-256 (`XAUD-ROLLING-WEB-W5` `L-03`).
const ALLOWED_BIO_BLOBS: &[(&str, &str)] = &[
    (
        "crates/bao1x-p256-bio/blobs/p256_3core_c0.bin",
        "ef7f4df6f1c493f056e07573ec5930200a606462a40799d37d3f0b3880602209",
    ),
    (
        "crates/bao1x-p256-bio/blobs/p256_3core_c1.bin",
        "3ab7d326ecfc0b59a3906d1c6c9fec2a07ec9dee8874874bf140f03e73d55285",
    ),
    (
        "crates/bao1x-p256-bio/blobs/p256_3core_c2.bin",
        "557e13f233fe1ebfb58efba7b550718bd9a1fb8cea2bf9ef0364a3af0989a922",
    ),
    (
        "crates/bao1x-zkne-sym/blobs/ghash_shoup22_dma_c3.bin",
        "81d4870caedc06e01d8e3555e3871d417a405f09b24e1f0f41436ce7071b78c8",
    ),
    (
        "crates/bao1x-mlkem-bio/blobs/baoweb_2k1p_768_c0.bin",
        "23bcabc55590aff536d2eeda66e5b4d477440a832319937c0492938293790433",
    ),
    (
        "crates/bao1x-mlkem-bio/blobs/baoweb_2k1p_768_c1.bin",
        "10a2516da08632bd06d9f005d4c88fcda52550609cb7bf833f17eda67de1250f",
    ),
    (
        "crates/bao1x-mlkem-bio/blobs/baoweb_2k1p_768_c2.bin",
        "be6b2d413103c1324e873185bdac4ece87ab4a43fc3a5e71035e83b6c453fb76",
    ),
];

/// Public Let's Encrypt ISRG Root X2 DER certificate, pinned by exact SHA-256 so no
/// other `.der` / `.pem` / `.key` file can ever bypass the extension blocklist.
const PINNED_ISRG_ROOT_X2_PATH: &str = "crates/bao1x-acme-net/certs/isrg_root_x2.der";
const PINNED_ISRG_ROOT_X2_SHA256: &str =
    "69729b8e15a86efc177a57afb7171dfc64add28c2fca8cf1507e34453ccb1470";

/// Reproducible lockfiles and manifest-referenced `[[example]]` files included when present.
const ALLOWED_LOCKFILES: &[&str] = &[
    "bins/bao1x-httpd/Cargo.lock",
    "crates/bao-server/examples/rv32_size_check.rs",
    "crates/bao1x-acme-net/examples/rv32_size_check.rs",
    "crates/bao1x-boot-rt/examples/wdt_canary.rs",
];

/// Non-secret template examples included in `/src/` & `/src.tar.gz` when present.
/// Live key files (`*.pub`, `bins/bao1x-httpd/ssh_authorized_keys.pub`) are strictly excluded.
const ALLOWED_EXAMPLE_FILES: &[&str] = &["bins/bao1x-httpd/ssh_authorized_keys.pub.example"];

const ALLOWED_EXTS: &[&str] = &["rs", "toml", "x", "py"];
const EXCLUDED_DIRS: &[&str] = &[
    "target",
    "tests",
    ".git",
    ".cargo-target",
    "examples",
    "asm",
    "__pycache__",
];
const FORBIDDEN_EXTS: &[&str] = &["pem", "key", "der", "p12", "pfx", "crt", "env", "secret", "pub"];

const CSS_LINE: &str = "body{margin:1.2em auto;max-width:78em;padding:0 1em;font:14px/1.45 monospace}table{border-collapse:collapse}td,th{padding:1px 12px 1px 0;text-align:left}pre{overflow-x:auto;margin:.6em 0}.m{color:#555}.r{text-align:right}.box{border:1px solid #ccc;padding:.6em .9em;margin:.8em 0}.box p{margin:.35em 0}";
const FOOTER_HTML: &str = "<hr><p class=m><a href=/>/</a> · <a href=/status>status</a> · <a href=/src/>src</a> · <a href=/src.tar.gz>tar.gz</a> · Bao1x tech demo — not for production use</p>";

/// Generic credential / private-key markers blocked across all self-hosted text files.
/// Assembled with `concat!` so this self-hosted build script does not trigger its own check.
const SECRET_MARKERS_CS: &[&str] = &[
    concat!("BEGIN ", "PRIVATE KEY"),
    concat!("BEGIN ENCRYPTED ", "PRIVATE KEY"),
    concat!("BEGIN RSA ", "PRIVATE KEY"),
    concat!("BEGIN EC ", "PRIVATE KEY"),
    concat!("BEGIN DSA ", "PRIVATE KEY"),
    concat!("BEGIN OPENSSH ", "PRIVATE KEY"),
    concat!("BEGIN PGP ", "PRIVATE KEY BLOCK"),
    concat!("AK", "IA"),
    concat!("AI", "za"),
    concat!("gh", "p_"),
    concat!("gh", "o_"),
    concat!("gh", "u_"),
    concat!("gh", "s_"),
    concat!("gh", "r_"),
    concat!("github_", "pat_"),
    concat!("xo", "xb-"),
    concat!("xo", "xp-"),
];

/// Case-insensitive SSH key prefixes and prohibited foundry/vendor terms blocked across
/// all self-hosted text files even when `BAO_EXTRA_DENY_PATTERNS` is unset (`M-01`, `LOW-02`).
const SECRET_MARKERS_CI: &[&str] = &[
    concat!("ssh-", "ed25519 "),
    concat!("ssh-", "mldsa44-ed25519 AAAA"),
    concat!("ssh-", "rsa "),
    concat!("ssh-", "dss "),
    concat!("ecdsa-sha2-", "nistp256 "),
    concat!("ts", "mc"),
    concat!("t.s.", "m.c."),
    concat!("cross", "bar"),
    concat!("cross-", "bar"),
    concat!("cross_", "bar"),
];

/// Generic workstation home-directory path prefixes blocked case-insensitively across
/// all self-hosted files (`M-01`, `LOW-02`).
const WORKSTATION_PATH_MARKERS: &[&str] = &[
    concat!("/ho", "me/"),
    concat!("/Us", "ers/"),
    concat!("C:\\Us", "ers\\"),
    concat!("/ro", "ot/"),
    concat!("/var/", "folders/"),
];

/// Optional operator-supplied build-time deny list (comma-separated substrings),
/// checked case-insensitively without baking site-specific strings into source.
fn load_extra_deny_patterns() -> Vec<Vec<u8>> {
    let Ok(val) = env::var("BAO_EXTRA_DENY_PATTERNS") else {
        return Vec::new();
    };
    val.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| s.as_bytes().to_vec())
        .collect()
}

struct RawEntry {
    full_path: PathBuf,
    is_binary: bool,
    preloaded_bytes: Option<Vec<u8>>,
}

struct SourceFile {
    rel: String,
    mode: u32,
    bytes: Vec<u8>,
    sha256_prefix: String,
    is_binary: bool,
}

#[derive(Default)]
struct DirNode {
    subdirs: BTreeSet<String>,
    files: Vec<usize>, // indices into sorted `files`
}

struct BakedRoute {
    path: String,
    etag: String,
    body: Vec<u8>,
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=CARGO_FEATURE_EMBED_SOURCE");
    println!("cargo:rerun-if-env-changed=BAO_EXTRA_DENY_PATTERNS");

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));

    if env::var_os("CARGO_FEATURE_EMBED_SOURCE").is_none() {
        let empty = "\
// Auto-generated by crates/src-browser/build.rs (embed-source feature OFF) — DO NOT EDIT.
pub const SRC_FILE_COUNT: usize = 0;
pub const SRC_DIR_COUNT: usize = 0;
pub const SRC_TARBALL_BYTES: usize = 0;
pub const SRC_HTML_GZ_BYTES: usize = 0;
pub static SRC_ROUTES: &[SrcEntry] = &[];
";
        fs::write(out_dir.join("src_routes.rs"), empty).expect("write empty src_routes.rs");
        return;
    }

    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let workspace_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("crates/src-browser must live two levels under workspace root")
        .to_path_buf();
    let canon_root = fs::canonicalize(&workspace_root).unwrap_or_else(|e| {
        panic!(
            "failed to canonicalize workspace root {}: {e}",
            workspace_root.display()
        )
    });

    let mut raw_paths: BTreeMap<String, RawEntry> = BTreeMap::new();

    for crate_name in ALLOWED_CRATES {
        let dir = workspace_root.join("crates").join(crate_name);
        if is_dir_non_symlink(&workspace_root, &canon_root, &dir) {
            collect_allowed_files(&workspace_root, &dir, &mut raw_paths);
        }
    }
    for bin_name in ALLOWED_BINS {
        let dir = workspace_root.join("bins").join(bin_name);
        if is_dir_non_symlink(&workspace_root, &canon_root, &dir) {
            collect_allowed_files(&workspace_root, &dir, &mut raw_paths);
        }
    }

    // Explicitly allowlisted text inputs (`http-core/site/*`, root `README.md`, lockfiles, examples, USB/flash tools).
    const ALLOWED_TOOLS: &[&str] = &[
        "tools/bao_flash.py",
        "tools/bao_usb_reboot_boot1.py",
        "tools/bao_usb_log.py",
    ];
    for rel in ALLOWED_SITE_FILES
        .iter()
        .chain(ALLOWED_ROOT_DOCS)
        .chain(ALLOWED_LOCKFILES)
        .chain(ALLOWED_EXAMPLE_FILES)
        .chain(ALLOWED_TOOLS)
    {
        collect_allowlisted_text_file(&workspace_root, &canon_root, rel, &mut raw_paths);
    }

    // Privacy Gate: live SSH authorized_keys files must NEVER enter `/src/` or `/src.tar.gz`.
    assert!(
        !raw_paths.contains_key("bins/bao1x-httpd/ssh_authorized_keys.pub"),
        "Privacy Gate VIOLATION: bins/bao1x-httpd/ssh_authorized_keys.pub must never enter /src/ or /src.tar.gz"
    );

    // Explicitly allowlisted audited BIO binary blobs + ISRG Root X2 public CA cert (pinned by exact SHA-256).
    // When BIO `.bin` blobs are not checked into git (zero-binary-blob leanqbe layout),
    // assemble all 7 into `$OUT_DIR/bio_blobs/` from canonical `.S` sources via
    // `tools/build_bio_blobs.py` and verify exact SHA-256 parity.
    let bio_blobs_out = out_dir.join("bio_blobs");
    let need_build_bio = ALLOWED_BIO_BLOBS
        .iter()
        .any(|&(rel, _)| !workspace_root.join(rel).is_file());
    if need_build_bio {
        let script = workspace_root.join("tools/build_bio_blobs.py");
        let status = std::process::Command::new("python3")
            .arg(&script)
            .args(["--family", "all", "--out-dir"])
            .arg(&bio_blobs_out)
            .arg("--cargo-rerun")
            .status()
            .expect("failed to invoke python3 tools/build_bio_blobs.py");
        assert!(status.success(), "tools/build_bio_blobs.py --family all failed");
    }
    for &(rel, expected_sha256) in ALLOWED_BIO_BLOBS {
        let full = workspace_root.join(rel);
        if full.is_file() {
            collect_pinned_binary_file(
                &workspace_root,
                &canon_root,
                rel,
                expected_sha256,
                &mut raw_paths,
            );
        } else {
            let fname = Path::new(rel).file_name().unwrap();
            let gen_path = bio_blobs_out.join(fname);
            let bytes = fs::read(&gen_path).unwrap_or_else(|e| {
                panic!("failed to read generated BIO blob {}: {e}", gen_path.display())
            });
            let digest_hex = full_sha256_hex(&bytes);
            assert_eq!(
                digest_hex, expected_sha256,
                "SHA-256 mismatch for generated BIO blob {rel}"
            );
            raw_paths.insert(
                rel.to_string(),
                RawEntry {
                    full_path: gen_path,
                    is_binary: true,
                    preloaded_bytes: Some(bytes),
                },
            );
        }
    }
    collect_pinned_binary_file(
        &workspace_root,
        &canon_root,
        PINNED_ISRG_ROOT_X2_PATH,
        PINNED_ISRG_ROOT_X2_SHA256,
        &mut raw_paths,
    );

    let extra_deny = load_extra_deny_patterns();

    let mut files: Vec<SourceFile> = Vec::with_capacity(raw_paths.len());
    for (rel, entry) in raw_paths {
        assert_valid_rel_path(&rel);
        assert_safety_gate_clean(&format!("path:{rel}"), rel.as_bytes(), &extra_deny);
        let raw = match entry.preloaded_bytes {
            Some(bytes) => bytes,
            None => {
                assert_no_symlink_components(&workspace_root, &canon_root, &entry.full_path);
                read_regular_file_nofollow(&entry.full_path)
            }
        };

        if !entry.is_binary {
            assert_safety_gate_clean(&rel, &raw, &extra_deny);
        }

        // `QW-5`: Strip inline `#[cfg(test)] mod <name> { ... }` blocks from embedded `.rs`
        // files to reclaim ~537+ KiB of XIP RRAM while keeping `/src.tar.gz` 100% `--release`
        // offline-buildable (token-aware across strings, raw strings, char literals & comments).
        let final_bytes = if !entry.is_binary && rel.ends_with(".rs") {
            match std::str::from_utf8(&raw) {
                Ok(text) => strip_cfg_test_modules(text).into_bytes(),
                Err(_) => raw,
            }
        } else {
            raw
        };

        let mode = if rel.ends_with(".py") { 0o755 } else { 0o644 };
        let sha256_prefix = short_sha256_hex(&final_bytes);
        files.push(SourceFile {
            rel,
            mode,
            bytes: final_bytes,
            sha256_prefix,
            is_binary: entry.is_binary,
        });
    }

    assert!(
        !files.is_empty(),
        "src-browser allowlist matched zero source files under {}",
        workspace_root.display()
    );

    // Build deterministic reproducible /src.tar.gz
    let tar_bytes = build_ustar_archive(&files);
    let tgz_bytes = compress_gzip_l9(&tar_bytes);
    let tgz_size = tgz_bytes.len();
    let total_raw_bytes: usize = files.iter().map(|f| f.bytes.len()).sum();

    // Build directory tree
    let mut dirs: BTreeMap<String, DirNode> = BTreeMap::new();
    dirs.entry(String::new()).or_default();

    for (idx, f) in files.iter().enumerate() {
        let parts: Vec<&str> = f.rel.split('/').collect();
        let mut cur = String::new();
        for seg in &parts[..parts.len() - 1] {
            dirs.entry(cur.clone())
                .or_default()
                .subdirs
                .insert((*seg).to_string());
            if !cur.is_empty() {
                cur.push('/');
            }
            cur.push_str(seg);
            dirs.entry(cur.clone()).or_default();
        }
        dirs.entry(cur).or_default().files.push(idx);
    }

    let mut routes: Vec<BakedRoute> = Vec::with_capacity(2 + dirs.len() + files.len());

    // 1. /src.tar.gz route (raw `.tar.gz` payload; HTTP headers formatted dynamically at runtime)
    {
        let etag = format!("\"{}-tgz\"", short_sha256_hex(&tgz_bytes));
        routes.push(BakedRoute {
            path: "/src.tar.gz".to_string(),
            etag,
            body: tgz_bytes,
        });
    }

    // 2. /src/s.css shared stylesheet (plain CSS; deduplicates inline `<style>` across all HTML pages)
    {
        let css_bytes = CSS_LINE.as_bytes().to_vec();
        let etag = format!("\"{}-css\"", short_sha256_hex(&css_bytes));
        routes.push(BakedRoute {
            path: "/src/s.css".to_string(),
            etag,
            body: css_bytes,
        });
    }

    let allowed_rel_paths: BTreeSet<String> = files.iter().map(|f| f.rel.clone()).collect();
    let allowed_dir_paths: BTreeSet<String> = dirs.keys().cloned().collect();
    let mut html_gz_bytes: usize = 0;

    // 3. Directory listing routes: /src/ and /src/<dir>/ (Gzip-9 body only -> saves ~606+ KiB RRAM!)
    for (dir_rel, node) in &dirs {
        let route_path = if dir_rel.is_empty() {
            "/src/".to_string()
        } else {
            format!("/src/{dir_rel}/")
        };
        let html = render_dir_html(
            dir_rel,
            node,
            &files,
            &allowed_rel_paths,
            files.len(),
            total_raw_bytes,
            tgz_size,
        );
        assert_safety_gate_clean(&route_path, html.as_bytes(), &extra_deny);
        let baked = bake_html_route_gz(route_path, html.as_bytes());
        html_gz_bytes += baked.body.len();
        routes.push(baked);
    }

    // 4. File viewer routes: /src/<relpath> (Gzip-9 body only)
    for f in &files {
        let route_path = format!("/src/{}", f.rel);
        let html = if f.is_binary {
            render_binary_file_html(f, tgz_size)
        } else if f.rel == "README.md" {
            render_readme_html(f, tgz_size, &allowed_rel_paths, &allowed_dir_paths)
        } else {
            render_file_html(f, tgz_size)
        };
        assert_safety_gate_clean(&route_path, html.as_bytes(), &extra_deny);
        let baked = bake_html_route_gz(route_path, html.as_bytes());
        html_gz_bytes += baked.body.len();
        routes.push(baked);
    }

    // Sort strictly by route path bytes for O(log N) binary_search_by at runtime.
    routes.sort_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));
    for r in &routes {
        assert!(
            !r.path.ends_with(".pub") && !r.path.ends_with("ssh_authorized_keys.pub"),
            "Privacy Gate VIOLATION: refusing to emit route for .pub key file: {:?}",
            r.path
        );
    }
    for w in routes.windows(2) {
        assert!(
            w[0].path.as_bytes() < w[1].path.as_bytes(),
            "duplicate or unsorted route: {:?} vs {:?}",
            w[0].path,
            w[1].path
        );
    }

    // Emit raw body binary files + slim Rust lookup table in OUT_DIR
    let mut generated = String::with_capacity(64 * 1024);
    generated.push_str("// Auto-generated by crates/src-browser/build.rs — DO NOT EDIT.\n");
    let _ = writeln!(generated, "pub const SRC_FILE_COUNT: usize = {};", files.len());
    let _ = writeln!(generated, "pub const SRC_DIR_COUNT: usize = {};", dirs.len());
    let _ = writeln!(generated, "pub const SRC_TARBALL_BYTES: usize = {};", tgz_size);
    let _ = writeln!(generated, "pub const SRC_HTML_GZ_BYTES: usize = {};", html_gz_bytes);

    generated.push_str("#[repr(C, align(4))]\nstruct Align4<const N: usize>([u8; N]);\n");
    for (idx, r) in routes.iter().enumerate() {
        let name = format!("src_route_{idx}.bin");
        fs::write(out_dir.join(&name), &r.body).expect("write baked route");
        let _ = writeln!(
            generated,
            "static ROUTE_{idx}_ALIGNED: Align4<{}> = Align4(*include_bytes!(concat!(env!(\"OUT_DIR\"), \"/{name}\")));",
            r.body.len()
        );
        let _ = writeln!(
            generated,
            "static ROUTE_{idx}: &[u8] = &ROUTE_{idx}_ALIGNED.0;"
        );
    }

    generated.push_str("pub static SRC_ROUTES: &[SrcEntry] = &[\n");
    for (idx, r) in routes.iter().enumerate() {
        let _ = writeln!(generated, "    SrcEntry {{");
        let _ = writeln!(generated, "        path: {:?},", r.path);
        let _ = writeln!(generated, "        etag: {:?},", r.etag);
        let _ = writeln!(generated, "        body: ROUTE_{idx},");
        let _ = writeln!(generated, "    }},");
    }
    generated.push_str("];\n");

    fs::write(out_dir.join("src_routes.rs"), generated).expect("write src_routes.rs");
}

fn collect_allowlisted_text_file(
    workspace_root: &Path,
    canon_root: &Path,
    rel: &str,
    raw_paths: &mut BTreeMap<String, RawEntry>,
) {
    let full = workspace_root.join(rel);
    if is_regular_non_symlink(workspace_root, canon_root, &full) {
        println!("cargo:rerun-if-changed={}", full.display());
        raw_paths.insert(
            rel.to_string(),
            RawEntry {
                full_path: full,
                is_binary: false,
                preloaded_bytes: None,
            },
        );
    }
}

fn collect_pinned_binary_file(
    workspace_root: &Path,
    canon_root: &Path,
    rel: &str,
    expected_sha256: &str,
    raw_paths: &mut BTreeMap<String, RawEntry>,
) {
    let full = workspace_root.join(rel);
    assert!(
        is_regular_non_symlink(workspace_root, canon_root, &full),
        "missing pinned binary asset {rel} at {}",
        full.display()
    );
    println!("cargo:rerun-if-changed={}", full.display());
    let bytes = read_regular_file_nofollow(&full);
    let digest_hex = full_sha256_hex(&bytes);
    assert_eq!(
        digest_hex, expected_sha256,
        "SHA-256 mismatch for pinned binary asset {rel}"
    );
    raw_paths.insert(
        rel.to_string(),
        RawEntry {
            full_path: full,
            is_binary: true,
            preloaded_bytes: Some(bytes),
        },
    );
}

/// Walk every relative path component from `workspace_root` to `path` and reject
/// any symlinked file or parent/root directory, then verify `fs::canonicalize(path)`
/// remains inside `canon_root` (`MED-01`).
fn assert_no_symlink_components(workspace_root: &Path, canon_root: &Path, path: &Path) {
    let rel = path.strip_prefix(workspace_root).unwrap_or_else(|_| {
        panic!(
            "path {} escapes workspace root {}",
            path.display(),
            workspace_root.display()
        )
    });
    let mut cur = workspace_root.to_path_buf();
    for comp in rel.components() {
        use std::path::Component;
        match comp {
            Component::Normal(seg) => {
                cur.push(seg);
                let meta = fs::symlink_metadata(&cur).unwrap_or_else(|e| {
                    panic!("failed to stat path component {}: {e}", cur.display())
                });
                assert!(
                    !meta.file_type().is_symlink(),
                    "refusing to traverse symlinked path component: {}",
                    cur.display()
                );
            }
            other => panic!(
                "unexpected non-normal path component {other:?} in {}",
                path.display()
            ),
        }
    }
    let canon_path = fs::canonicalize(path)
        .unwrap_or_else(|e| panic!("failed to canonicalize {}: {e}", path.display()));
    assert!(
        canon_path.starts_with(canon_root),
        "canonicalized path {} escapes workspace root {}",
        canon_path.display(),
        canon_root.display()
    );
}

/// Returns `true` iff `path` exists as a directory with no symlinked components under
/// `workspace_root` (`MED-01`).
fn is_dir_non_symlink(workspace_root: &Path, canon_root: &Path, path: &Path) -> bool {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            assert_no_symlink_components(workspace_root, canon_root, path);
            meta.is_dir()
        }
        Err(_) => false,
    }
}

/// Returns `true` iff `path` exists as a regular file and has NO symlink components
/// under `workspace_root` (`L-01`, `MED-01`).
/// Panics if `path` or any parent component under `workspace_root` is a symlink.
fn is_regular_non_symlink(workspace_root: &Path, canon_root: &Path, path: &Path) -> bool {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            assert_no_symlink_components(workspace_root, canon_root, path);
            meta.is_file()
        }
        Err(_) => false,
    }
}

/// Open `path` without following a final-component symlink (`O_NOFOLLOW` on Linux/macOS),
/// verify `fstat` reports a regular file, and read all bytes from that handle (`W37-S3-LOW-01`).
fn read_regular_file_nofollow(path: &Path) -> Vec<u8> {
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "aarch64", target_arch = "arm")
    ))]
    const O_NOFOLLOW: i32 = 0o100000;
    #[cfg(all(
        target_os = "linux",
        not(any(target_arch = "aarch64", target_arch = "arm"))
    ))]
    const O_NOFOLLOW: i32 = 0o400000; // 0x20000 on x86/x86_64/riscv
    #[cfg(target_os = "macos")]
    const O_NOFOLLOW: i32 = 0x0100;

    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        opts.custom_flags(O_NOFOLLOW);
    }

    let mut file = opts.open(path).unwrap_or_else(|e| {
        panic!(
            "failed to open {} with O_NOFOLLOW: {e}",
            path.display()
        )
    });
    let meta = file
        .metadata()
        .unwrap_or_else(|e| panic!("failed to fstat {}: {e}", path.display()));
    assert!(
        meta.is_file(),
        "refusing to read non-regular file: {}",
        path.display()
    );
    let mut buf = Vec::with_capacity(meta.len() as usize);
    file.read_to_end(&mut buf)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
    buf
}

fn collect_allowed_files(root: &Path, dir: &Path, out: &mut BTreeMap<String, RawEntry>) {
    println!("cargo:rerun-if-changed={}", dir.display());
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir {}: {e}", dir.display()))
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();

    for path in entries {
        let meta = match fs::symlink_metadata(&path) {
            Ok(m) => m,
            Err(_) => continue,
        };
        // Never follow symlinks outside the allowlisted tree.
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            let name = match path.file_name().and_then(|n| n.to_str()) {
                Some(n) => n,
                None => continue,
            };
            if name.starts_with('.') || EXCLUDED_DIRS.contains(&name) {
                continue;
            }
            collect_allowed_files(root, &path, out);
        } else if meta.is_file() {
            let file_name = match path.file_name().and_then(|n| n.to_str()) {
                Some(n) => n,
                None => continue,
            };
            // Skip hidden dotfiles and Python unit test files (matching EXCLUDED_DIRS "tests").
            if file_name.starts_with('.') {
                continue;
            }
            let ext = match path.extension().and_then(|e| e.to_str()) {
                Some(e) => e,
                None => continue,
            };
            let ext_lower = ext.to_ascii_lowercase();
            if FORBIDDEN_EXTS.contains(&ext_lower.as_str()) {
                continue;
            }
            if !ALLOWED_EXTS.contains(&ext) {
                continue;
            }
            if ext == "py" && file_name.starts_with("test_") {
                continue;
            }
            println!("cargo:rerun-if-changed={}", path.display());
            let rel = path
                .strip_prefix(root)
                .expect("strip workspace root")
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(
                rel,
                RawEntry {
                    full_path: path,
                    is_binary: false,
                    preloaded_bytes: None,
                },
            );
        }
    }
}

fn assert_valid_rel_path(rel: &str) {
    assert!(
        rel.starts_with("crates/")
            || rel.starts_with("bins/")
            || rel.starts_with("tools/")
            || rel == "Cargo.lock"
            || rel == "README.md",
        "normalized path must be under crates/, bins/, tools/, Cargo.lock, or README.md: {rel:?}"
    );
    assert!(
        !rel.contains("..")
            && !rel.contains('\\')
            && !rel.starts_with('/')
            && !rel.ends_with('/')
            && !rel.contains("//")
            && !rel.contains('?')
            && !rel.contains('#'),
        "unsafe relative path: {rel:?}"
    );
    assert!(
        rel.split('/').all(|s| !s.is_empty() && !s.starts_with('.')),
        "path contains empty or hidden dot segment: {rel:?}"
    );
    assert!(
        rel.bytes().all(|b| (0x21..=0x7E).contains(&b)),
        "path contains non-ASCII or whitespace: {rel:?}"
    );
    assert!(
        !rel.ends_with(".pub") && !rel.ends_with("ssh_authorized_keys.pub"),
        "Privacy Gate VIOLATION: refusing to embed authorized_keys / .pub file: {rel:?}"
    );
}

fn contains_subslice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn contains_subslice_ascii_ci(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || needle.len() > haystack.len() {
        return false;
    }
    haystack
        .windows(needle.len())
        .any(|w| w.eq_ignore_ascii_case(needle))
}

fn assert_safety_gate_clean(label: &str, data: &[u8], extra_deny: &[Vec<u8>]) {
    for pat in SECRET_MARKERS_CS {
        if contains_subslice(data, pat.as_bytes()) {
            panic!("Secret & Path Safety Gate VIOLATION in {label}: found {pat:?}");
        }
    }
    for pat in SECRET_MARKERS_CI {
        if contains_subslice_ascii_ci(data, pat.as_bytes()) {
            panic!("Secret & Path Safety Gate VIOLATION in {label}: found {pat:?}");
        }
    }
    for pat in WORKSTATION_PATH_MARKERS {
        if contains_subslice_ascii_ci(data, pat.as_bytes()) {
            panic!("Secret & Path Safety Gate VIOLATION in {label}: found {pat:?}");
        }
    }
    for pat in extra_deny {
        if contains_subslice_ascii_ci(data, pat) {
            panic!(
                "Secret & Path Safety Gate VIOLATION in {label}: matched BAO_EXTRA_DENY_PATTERNS entry {:?}",
                String::from_utf8_lossy(pat)
            );
        }
    }
}

fn push_html_head(out: &mut String, title: &str) {
    out.push_str("<!doctype html><meta charset=utf-8><title>");
    push_html_escaped(out, title);
    out.push_str("</title><link rel=stylesheet href=/src/s.css>");
}

fn render_dir_html(
    dir_rel: &str,
    node: &DirNode,
    files: &[SourceFile],
    allowed_files: &BTreeSet<String>,
    total_files: usize,
    total_raw_bytes: usize,
    tgz_size: usize,
) -> String {
    let mut h = String::with_capacity(2048);
    let title_path = if dir_rel.is_empty() {
        "src/".to_string()
    } else {
        format!("src/{dir_rel}/")
    };

    push_html_head(&mut h, &title_path);

    push_breadcrumbs(&mut h, dir_rel, None);

    let _ = write!(
        h,
        "<p class=m>Baochip-1x XIP RRAM source tree · {} files ({}) · <a href=\"/src.tar.gz\">src.tar.gz</a> ({})</p>",
        total_files,
        fmt_size_compact(total_raw_bytes),
        fmt_size_compact(tgz_size),
    );

    if dir_rel.is_empty() {
        push_customization_box(&mut h, allowed_files);
    }

    h.push_str("<table><thead><tr><th>mode</th><th class=r>size</th><th>name</th></tr></thead><tbody>");

    if !dir_rel.is_empty() {
        let parent_href = match dir_rel.rfind('/') {
            Some(pos) => format!("/src/{}/", &dir_rel[..pos]),
            None => "/src/".to_string(),
        };
        h.push_str("<tr><td>drwxr-xr-x</td><td class=r>-</td><td><a href=\"");
        push_html_escaped(&mut h, &parent_href);
        h.push_str("\">../</a></td></tr>");
    }

    for sub in &node.subdirs {
        let href = if dir_rel.is_empty() {
            format!("/src/{sub}/")
        } else {
            format!("/src/{dir_rel}/{sub}/")
        };
        h.push_str("<tr><td>drwxr-xr-x</td><td class=r>-</td><td><a href=\"");
        push_html_escaped(&mut h, &href);
        h.push_str("\">");
        push_html_escaped(&mut h, sub);
        h.push_str("/</a></td></tr>");
    }

    for &fidx in &node.files {
        let f = &files[fidx];
        let name = f.rel.rsplit('/').next().unwrap_or(&f.rel);
        let href = format!("/src/{}", f.rel);
        let mode_str = if f.mode == 0o755 {
            "-rwxr-xr-x"
        } else {
            "-rw-r--r--"
        };
        let _ = write!(
            h,
            "<tr><td>{mode_str}</td><td class=r>{}</td><td><a href=\"",
            f.bytes.len()
        );
        push_html_escaped(&mut h, &href);
        h.push_str("\">");
        push_html_escaped(&mut h, name);
        h.push_str("</a></td></tr>");
    }

    h.push_str("</tbody></table>");
    h.push_str(FOOTER_HTML);
    h
}

fn render_binary_file_html(f: &SourceFile, tgz_size: usize) -> String {
    let (dir_rel, file_name) = match f.rel.rfind('/') {
        Some(pos) => (&f.rel[..pos], &f.rel[pos + 1..]),
        None => ("", f.rel.as_str()),
    };
    let parent_href = if dir_rel.is_empty() {
        "/src/".to_string()
    } else {
        format!("/src/{dir_rel}/")
    };

    let full_sha = full_sha256_hex(&f.bytes);
    let mut h = String::with_capacity(1024);
    push_html_head(&mut h, &f.rel);
    push_breadcrumbs(&mut h, dir_rel, Some(file_name));

    let _ = write!(
        h,
        "<p class=m>Binary asset · {} B · sha256 {} · <a href=\"",
        f.bytes.len(),
        f.sha256_prefix,
    );
    push_html_escaped(&mut h, &parent_href);
    let _ = write!(
        h,
        "\">parent</a> · <a href=\"/src.tar.gz\">src.tar.gz</a> ({})</p><hr><pre>binary file ({} bytes)\nsha256: {}\n\nIncluded verbatim inside /src.tar.gz for reproducible builds.\n</pre>",
        fmt_size_compact(tgz_size),
        f.bytes.len(),
        full_sha,
    );
    h.push_str(FOOTER_HTML);
    h
}

fn render_file_html(f: &SourceFile, tgz_size: usize) -> String {
    let text = String::from_utf8_lossy(&f.bytes);
    let line_count = text.lines().count();

    let (dir_rel, file_name) = match f.rel.rfind('/') {
        Some(pos) => (&f.rel[..pos], &f.rel[pos + 1..]),
        None => ("", f.rel.as_str()),
    };
    let parent_href = if dir_rel.is_empty() {
        "/src/".to_string()
    } else {
        format!("/src/{dir_rel}/")
    };

    let mut h = String::with_capacity(f.bytes.len() + 1024);
    push_html_head(&mut h, &f.rel);

    push_breadcrumbs(&mut h, dir_rel, Some(file_name));

    let _ = write!(
        h,
        "<p class=m>{} B · {} lines · sha256 {} · <a href=\"",
        f.bytes.len(),
        line_count,
        f.sha256_prefix,
    );
    push_html_escaped(&mut h, &parent_href);
    let _ = write!(
        h,
        "\">parent</a> · <a href=\"/src.tar.gz\">src.tar.gz</a> ({})</p><hr><pre>",
        fmt_size_compact(tgz_size),
    );

    for line in text.lines() {
        push_html_escaped(&mut h, line);
        h.push('\n');
    }

    h.push_str("</pre>");
    h.push_str(FOOTER_HTML);
    h
}

fn push_allowlisted_link(
    out: &mut String,
    rel: &str,
    label: &str,
    allowed_files: &BTreeSet<String>,
) {
    assert!(
        allowed_files.contains(rel),
        "customization box references non-allowlisted file: {rel}"
    );
    out.push_str("<a href=\"/src/");
    push_html_escaped(out, rel);
    out.push_str("\">");
    push_html_escaped(out, label);
    out.push_str("</a>");
}

fn push_customization_box(out: &mut String, allowed_files: &BTreeSet<String>) {
    out.push_str("<div class=box><p><b>Customizing This Website</b> — ");
    if allowed_files.contains("README.md") {
        push_allowlisted_link(
            out,
            "README.md",
            "Read README.md (plain-English build, content & ACME guide)",
            allowed_files,
        );
    } else {
        out.push_str("Edit static assets or dynamic Rust routes, rebuild, and flash UF2.");
    }
    out.push_str("</p><p><b>Static files:</b> ");
    const STATIC_LINKS: &[(&str, &str)] = &[
        ("crates/http-core/site/favicon.svg", "favicon.svg"),
        ("crates/http-core/site/robots.txt", "robots.txt"),
        ("crates/http-core/build.rs", "http-core/build.rs"),
    ];
    for (i, &(rel, label)) in STATIC_LINKS.iter().enumerate() {
        if i > 0 {
            out.push_str(" · ");
        }
        push_allowlisted_link(out, rel, label, allowed_files);
    }
    out.push_str("</p><p><b>Dynamic pages &amp; routing:</b> ");
    const DYNAMIC_LINKS: &[(&str, &str)] = &[
        ("crates/status-page/src/html.rs", "status-page/html.rs"),
        ("crates/status-page/src/text.rs", "text.rs"),
        ("crates/status-page/src/json.rs", "json.rs"),
        ("crates/status-page/src/cache.rs", "cache.rs"),
        ("crates/status-page/src/http.rs", "http.rs"),
        ("crates/status-page/src/buf.rs", "buf.rs"),
        ("crates/http-core/src/app.rs", "http-core/app.rs"),
        ("bins/bao1x-httpd/src/demo_app.rs", "demo_app.rs"),
        ("bins/bao1x-httpd/src/main.rs", "main.rs"),
        ("crates/src-browser/build.rs", "src-browser/build.rs"),
        ("crates/src-browser/src/lib.rs", "src-browser/lib.rs"),
    ];
    for (i, &(rel, label)) in DYNAMIC_LINKS.iter().enumerate() {
        if i > 0 {
            out.push_str(" · ");
        }
        push_allowlisted_link(out, rel, label, allowed_files);
    }
    out.push_str("</p></div>");
}

fn render_readme_html(
    f: &SourceFile,
    tgz_size: usize,
    allowed_files: &BTreeSet<String>,
    allowed_dirs: &BTreeSet<String>,
) -> String {
    let text = String::from_utf8_lossy(&f.bytes);
    let line_count = text.lines().count();

    let mut h = String::with_capacity(f.bytes.len() * 2 + 1024);
    push_html_head(&mut h, &f.rel);

    push_breadcrumbs(&mut h, "", Some(&f.rel));

    let _ = write!(
        h,
        "<p class=m>{} B · {} lines · sha256 {} · <a href=\"/src/\">parent</a> · <a href=\"/src.tar.gz\">src.tar.gz</a> ({})</p><hr>",
        f.bytes.len(),
        line_count,
        f.sha256_prefix,
        fmt_size_compact(tgz_size),
    );

    let mut in_code = false;
    let mut in_ul = false;
    let mut in_ol = false;
    let close_lists = |out: &mut String, ul: &mut bool, ol: &mut bool| {
        if *ul {
            out.push_str("</ul>");
            *ul = false;
        }
        if *ol {
            out.push_str("</ol>");
            *ol = false;
        }
    };

    for raw_line in text.lines() {
        let trimmed = raw_line.trim();
        if trimmed.starts_with("```") {
            close_lists(&mut h, &mut in_ul, &mut in_ol);
            if in_code {
                h.push_str("</pre>");
                in_code = false;
            } else {
                h.push_str("<pre>");
                in_code = true;
            }
            continue;
        }
        if in_code {
            push_html_escaped(&mut h, raw_line);
            h.push('\n');
            continue;
        }

        if trimmed.is_empty() {
            close_lists(&mut h, &mut in_ul, &mut in_ol);
            continue;
        }

        if trimmed == "---" {
            close_lists(&mut h, &mut in_ul, &mut in_ol);
            h.push_str("<hr>");
            continue;
        }

        if let Some(rest) = trimmed.strip_prefix("### ") {
            close_lists(&mut h, &mut in_ul, &mut in_ol);
            h.push_str("<h3>");
            push_md_inline(&mut h, rest, allowed_files, allowed_dirs);
            h.push_str("</h3>");
        } else if let Some(rest) = trimmed.strip_prefix("## ") {
            close_lists(&mut h, &mut in_ul, &mut in_ol);
            h.push_str("<h2>");
            push_md_inline(&mut h, rest, allowed_files, allowed_dirs);
            h.push_str("</h2>");
        } else if let Some(rest) = trimmed.strip_prefix("# ") {
            close_lists(&mut h, &mut in_ul, &mut in_ol);
            h.push_str("<h1>");
            push_md_inline(&mut h, rest, allowed_files, allowed_dirs);
            h.push_str("</h1>");
        } else if let Some(rest) = trimmed.strip_prefix("- ") {
            if in_ol {
                h.push_str("</ol>");
                in_ol = false;
            }
            if !in_ul {
                h.push_str("<ul>");
                in_ul = true;
            }
            h.push_str("<li>");
            push_md_inline(&mut h, rest, allowed_files, allowed_dirs);
            h.push_str("</li>");
        } else if let Some((num, rest)) = strip_ordered_list_prefix(trimmed) {
            if in_ul {
                h.push_str("</ul>");
                in_ul = false;
            }
            if !in_ol {
                if num == 1 {
                    h.push_str("<ol>");
                } else {
                    let _ = write!(h, "<ol start=\"{num}\">");
                }
                in_ol = true;
            }
            h.push_str("<li>");
            push_md_inline(&mut h, rest, allowed_files, allowed_dirs);
            h.push_str("</li>");
        } else {
            close_lists(&mut h, &mut in_ul, &mut in_ol);
            h.push_str("<p>");
            push_md_inline(&mut h, trimmed, allowed_files, allowed_dirs);
            h.push_str("</p>");
        }
    }

    if in_code {
        h.push_str("</pre>");
    }
    close_lists(&mut h, &mut in_ul, &mut in_ol);

    h.push_str(FOOTER_HTML);
    h
}

fn strip_ordered_list_prefix(line: &str) -> Option<(u32, &str)> {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i > 0 && i + 1 < bytes.len() && bytes[i] == b'.' && bytes[i + 1] == b' ' {
        let num = line[..i].parse::<u32>().ok()?;
        Some((num, &line[i + 2..]))
    } else {
        None
    }
}

/// Render inline Markdown (`code` spans + `**bold**`) with 100% HTML escaping.
/// Code spans that exactly match an allowlisted source file or directory become clickable `/src/...` links.
fn push_md_inline(
    out: &mut String,
    s: &str,
    allowed_files: &BTreeSet<String>,
    allowed_dirs: &BTreeSet<String>,
) {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'`' {
            if let Some(end_off) = s[i + 1..].find('`') {
                let token = &s[i + 1..i + 1 + end_off];
                let lookup = token.strip_prefix("/src/").unwrap_or(token);
                if allowed_files.contains(lookup) {
                    out.push_str("<a href=\"/src/");
                    push_html_escaped(out, lookup);
                    out.push_str("\"><code>");
                    push_html_escaped(out, token);
                    out.push_str("</code></a>");
                } else if let Some(dir_key) = lookup
                    .strip_suffix('/')
                    .filter(|d| !d.is_empty() && allowed_dirs.contains(*d))
                {
                    out.push_str("<a href=\"/src/");
                    push_html_escaped(out, dir_key);
                    out.push_str("/\"><code>");
                    push_html_escaped(out, token);
                    out.push_str("</code></a>");
                } else if !lookup.is_empty() && allowed_dirs.contains(lookup) {
                    out.push_str("<a href=\"/src/");
                    push_html_escaped(out, lookup);
                    out.push_str("/\"><code>");
                    push_html_escaped(out, token);
                    out.push_str("</code></a>");
                } else {
                    out.push_str("<code>");
                    push_html_escaped(out, token);
                    out.push_str("</code>");
                }
                i = i + 1 + end_off + 1;
                continue;
            }
        } else if s[i..].starts_with("**") {
            if let Some(end_off) = s[i + 2..].find("**") {
                out.push_str("<b>");
                push_md_inline(out, &s[i + 2..i + 2 + end_off], allowed_files, allowed_dirs);
                out.push_str("</b>");
                i = i + 2 + end_off + 2;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        push_html_escaped_char(out, ch);
        i += ch.len_utf8();
    }
}

fn push_breadcrumbs(out: &mut String, dir_rel: &str, file_name: Option<&str>) {
    out.push_str("<p><a href=\"/\">bao</a> / ");
    if dir_rel.is_empty() && file_name.is_none() {
        out.push_str("<b>src</b> /");
    } else {
        out.push_str("<a href=\"/src/\">src</a> / ");
        if !dir_rel.is_empty() {
            let parts: Vec<&str> = dir_rel.split('/').collect();
            let mut accum = String::new();
            for (i, seg) in parts.iter().enumerate() {
                if !accum.is_empty() {
                    accum.push('/');
                }
                accum.push_str(seg);
                let is_last = i + 1 == parts.len() && file_name.is_none();
                if is_last {
                    out.push_str("<b>");
                    push_html_escaped(out, seg);
                    out.push_str("</b> /");
                } else {
                    out.push_str("<a href=\"/src/");
                    push_html_escaped(out, &accum);
                    out.push_str("/\">");
                    push_html_escaped(out, seg);
                    out.push_str("</a> / ");
                }
            }
        }
        if let Some(name) = file_name {
            out.push_str("<b>");
            push_html_escaped(out, name);
            out.push_str("</b>");
        }
    }
    out.push_str("</p>");
}

fn push_html_escaped_char(out: &mut String, ch: char) {
    match ch {
        '&' => out.push_str("&amp;"),
        '<' => out.push_str("&lt;"),
        '>' => out.push_str("&gt;"),
        '"' => out.push_str("&quot;"),
        '\'' => out.push_str("&#39;"),
        _ => out.push(ch),
    }
}

fn push_html_escaped(out: &mut String, s: &str) {
    for ch in s.chars() {
        push_html_escaped_char(out, ch);
    }
}

fn fmt_size_compact(bytes: usize) -> String {
    if bytes >= 1024 * 1024 {
        format!("{:.1} MiB", bytes as f64 / (1024.0 * 1024.0))
    } else if bytes >= 1024 {
        format!("{:.1} KiB", bytes as f64 / 1024.0)
    } else {
        format!("{bytes} B")
    }
}

fn bake_html_route_gz(path: String, html: &[u8]) -> BakedRoute {
    let gz = compress_gzip_l9(html);
    let etag = format!("\"{}-gz\"", short_sha256_hex(&gz));
    BakedRoute {
        path,
        etag,
        body: gz,
    }
}

/// Build a deterministic POSIX `ustar` archive (`mtime = 0`, `uid = 0`, `gid = 0`, sorted paths).
fn build_ustar_archive(files: &[SourceFile]) -> Vec<u8> {
    let est_size: usize = files
        .iter()
        .map(|f| 512 + ((f.bytes.len() + 511) & !511))
        .sum::<usize>()
        + 1024;
    let mut tar = Vec::with_capacity(est_size);

    for f in files {
        let mut hdr = [0u8; 512];
        write_ustar_path(&mut hdr, &f.rel);
        write_octal(&mut hdr[100..108], f.mode as u64, 7);
        write_octal(&mut hdr[108..116], 0, 7); // uid = 0
        write_octal(&mut hdr[116..124], 0, 7); // gid = 0
        write_octal(&mut hdr[124..136], f.bytes.len() as u64, 11);
        write_octal(&mut hdr[136..148], 0, 11); // mtime = 0
        hdr[148..156].fill(b' ');
        hdr[156] = b'0'; // regular file
        hdr[257..263].copy_from_slice(b"ustar\0");
        hdr[263..265].copy_from_slice(b"00");
        write_octal(&mut hdr[329..337], 0, 7);
        write_octal(&mut hdr[337..345], 0, 7);

        let cksum: u32 = hdr.iter().map(|&b| u32::from(b)).sum();
        write_octal(&mut hdr[148..155], u64::from(cksum), 6);
        hdr[155] = b' ';

        tar.extend_from_slice(&hdr);
        tar.extend_from_slice(&f.bytes);
        let rem = f.bytes.len() % 512;
        if rem != 0 {
            tar.resize(tar.len() + (512 - rem), 0);
        }
    }

    // Standard POSIX tar end-of-archive marker: two 512-byte zero blocks.
    tar.resize(tar.len() + 1024, 0);
    tar
}

fn write_ustar_path(hdr: &mut [u8; 512], rel: &str) {
    let bytes = rel.as_bytes();
    if bytes.len() <= 100 {
        hdr[..bytes.len()].copy_from_slice(bytes);
    } else {
        let split_at = bytes
            .iter()
            .enumerate()
            .filter(|&(i, &b)| b == b'/' && i <= 155 && bytes.len() - i - 1 <= 100)
            .map(|(i, _)| i)
            .next_back()
            .unwrap_or_else(|| panic!("path too long for ustar header: {rel}"));
        hdr[..bytes.len() - split_at - 1].copy_from_slice(&bytes[split_at + 1..]);
        hdr[345..345 + split_at].copy_from_slice(&bytes[..split_at]);
    }
}

fn write_octal(dst: &mut [u8], val: u64, digits: usize) {
    let s = format!("{val:0digits$o}");
    assert!(s.len() <= digits, "octal overflow for {val}");
    dst[..digits].copy_from_slice(s.as_bytes());
    dst[digits] = 0;
}

fn compress_gzip_l9(input: &[u8]) -> Vec<u8> {
    let mut encoder = GzBuilder::new()
        .mtime(0)
        .operating_system(3) // Unix, pinned for cross-platform determinism
        .write(Vec::with_capacity(input.len() / 2 + 64), Compression::best());
    encoder.write_all(input).expect("gzip write");
    encoder.finish().expect("gzip finish")
}

/// Pure-Rust SHA-256 (FIPS 180-4) for deterministic strong ETags and root-cert pinning.
fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];

    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }

        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

fn short_sha256_hex(data: &[u8]) -> String {
    let digest = sha256(data);
    let mut s = String::with_capacity(16);
    for b in &digest[..8] {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn full_sha256_hex(data: &[u8]) -> String {
    let digest = sha256(data);
    let mut s = String::with_capacity(64);
    for b in &digest {
        let _ = write!(s, "{b:02x}");
    }
    s
}

/// Token-aware Rust inline `#[cfg(test)] mod <name> { ... }` (and `#[cfg(all(test, ...))]`)
/// stripper for embedded XIP RRAM source trees (`QW-5`).
///
/// Properly lexes `//` line comments, nested `/* ... */` block comments, normal/byte/C strings
/// with escapes, raw strings (`r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`), and char/byte
/// literals (distinguished from `'a` lifetimes) so braces or attribute text inside literals or
/// comments are never misparsed. Non-`mod` `#[cfg(test)]` items, `#[cfg(not(test))]`,
/// `#[cfg(any(...))]`, and external `mod foo;` declarations are preserved verbatim.
fn strip_cfg_test_modules(src: &str) -> String {
    let b = src.as_bytes();
    let len = b.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut copy_from = 0usize;

    while i < len {
        // 0. Outer doc comments (`///`, `/** ... */`) or outer attributes (`#[...]`) may start
        //    an inline `#[cfg(test)] mod <name> { ... }` block.
        if is_outer_line_doc(b, i)
            || is_outer_block_doc(b, i)
            || (b[i] == b'#' && b.get(i + 1) == Some(&b'['))
        {
            if let Some(end) = try_match_cfg_test_mod(src, i) {
                out.push_str(&src[copy_from..i]);
                out.push_str("// [inline #[cfg(test)] module omitted]\n");
                i = end;
                copy_from = end;
                continue;
            }
        }
        // 1. Line comments.
        if b[i] == b'/' && b.get(i + 1) == Some(&b'/') {
            i = skip_line_comment(b, i);
            continue;
        }
        // 2. Nested block comments.
        if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
            i = skip_block_comment(b, i);
            continue;
        }
        // 3. Raw strings (`r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`).
        if let Some((after_quote, hashes)) = try_raw_string_start(b, i) {
            i = skip_raw_string(b, after_quote, hashes);
            continue;
        }
        // 4. Normal / byte / C string literals.
        if b[i] == b'"' {
            i = skip_quoted_string(b, i);
            continue;
        }
        if (b[i] == b'b' || b[i] == b'c')
            && b.get(i + 1) == Some(&b'"')
            && !is_ident_cont_before(b, i)
        {
            i = skip_quoted_string(b, i + 1);
            continue;
        }
        // 5. Char / byte literals (not `'a` lifetimes).
        if let Some(next) = try_skip_char_literal(src, i) {
            i = next;
            continue;
        }
        // 6. Non-test outer attribute `#[...]`: skip balanced brackets.
        if b[i] == b'#' && b.get(i + 1) == Some(&b'[') {
            if let Some(attr_end) = skip_bracket_group(src, i + 1) {
                i = attr_end;
                continue;
            }
        }
        i += 1;
    }

    if copy_from == 0 {
        return src.to_string();
    }
    out.push_str(&src[copy_from..]);
    out
}

fn is_ident_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

fn is_ident_cont(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_'
}

fn is_ident_cont_before(b: &[u8], i: usize) -> bool {
    i > 0 && is_ident_cont(b[i - 1])
}

fn is_outer_line_doc(b: &[u8], i: usize) -> bool {
    b.get(i..i + 3) == Some(b"///") && b.get(i + 3) != Some(&b'/')
}

fn is_outer_block_doc(b: &[u8], i: usize) -> bool {
    b.get(i..i + 3) == Some(b"/**") && !matches!(b.get(i + 3), Some(b'*') | Some(b'/'))
}

fn skip_line_comment(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && b[i] != b'\n' {
        i += 1;
    }
    i
}

fn skip_block_comment(b: &[u8], mut i: usize) -> usize {
    let mut depth = 1usize;
    i += 2;
    while i < b.len() && depth > 0 {
        if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
            depth += 1;
            i += 2;
        } else if b[i] == b'*' && b.get(i + 1) == Some(&b'/') {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn skip_quoted_string(b: &[u8], mut i: usize) -> usize {
    i += 1; // opening `"`
    while i < b.len() {
        if b[i] == b'\\' {
            i = (i + 2).min(b.len());
        } else if b[i] == b'"' {
            return i + 1;
        } else {
            i += 1;
        }
    }
    b.len()
}

fn try_raw_string_start(b: &[u8], i: usize) -> Option<(usize, usize)> {
    if is_ident_cont_before(b, i) {
        return None;
    }
    let mut j = i;
    if (b[j] == b'b' || b[j] == b'c') && b.get(j + 1) == Some(&b'r') {
        j += 2;
    } else if b[j] == b'r' {
        j += 1;
    } else {
        return None;
    }
    let mut hashes = 0usize;
    while b.get(j) == Some(&b'#') {
        hashes += 1;
        j += 1;
    }
    if b.get(j) == Some(&b'"') {
        Some((j + 1, hashes))
    } else {
        None
    }
}

fn skip_raw_string(b: &[u8], mut i: usize, hashes: usize) -> usize {
    while i < b.len() {
        if b[i] == b'"' {
            let mut k = 0usize;
            while k < hashes && b.get(i + 1 + k) == Some(&b'#') {
                k += 1;
            }
            if k == hashes {
                return i + 1 + hashes;
            }
        }
        i += 1;
    }
    b.len()
}

fn try_skip_char_literal(src: &str, i: usize) -> Option<usize> {
    let b = src.as_bytes();
    let quote_pos = if b[i] == b'\'' {
        i
    } else if b[i] == b'b' && b.get(i + 1) == Some(&b'\'') && !is_ident_cont_before(b, i) {
        i + 1
    } else {
        return None;
    };
    let next = *b.get(quote_pos + 1)?;
    if next == b'\\' {
        let mut j = quote_pos + 2;
        if j < b.len() {
            j += 1; // skip escaped char (e.g. `'` or `\`)
        }
        while j < b.len() && b[j] != b'\'' && b[j] != b'\n' {
            j += 1;
        }
        if b.get(j) == Some(&b'\'') {
            return Some(j + 1);
        }
        return None;
    }
    if next == b'\'' || next == b'\n' || next == b'\r' {
        return None;
    }
    let ch = src[quote_pos + 1..].chars().next()?;
    let close_pos = quote_pos + 1 + ch.len_utf8();
    if b.get(close_pos) == Some(&b'\'') {
        Some(close_pos + 1)
    } else {
        None
    }
}

fn skip_ws_and_comments(b: &[u8], mut i: usize, stop_at_doc: bool) -> usize {
    while i < b.len() {
        if b[i].is_ascii_whitespace() {
            i += 1;
        } else if b[i] == b'/'
            && b.get(i + 1) == Some(&b'/')
            && (!stop_at_doc || !is_outer_line_doc(b, i))
        {
            i = skip_line_comment(b, i);
        } else if b[i] == b'/'
            && b.get(i + 1) == Some(&b'*')
            && (!stop_at_doc || !is_outer_block_doc(b, i))
        {
            i = skip_block_comment(b, i);
        } else {
            break;
        }
    }
    i
}

fn skip_balanced_delim(src: &str, open_pos: usize, open: u8, close: u8) -> Option<usize> {
    let b = src.as_bytes();
    if b.get(open_pos) != Some(&open) {
        return None;
    }
    let mut i = open_pos + 1;
    let mut depth = 1usize;
    while i < b.len() && depth > 0 {
        if b[i] == b'/' && b.get(i + 1) == Some(&b'/') {
            i = skip_line_comment(b, i);
        } else if b[i] == b'/' && b.get(i + 1) == Some(&b'*') {
            i = skip_block_comment(b, i);
        } else if let Some((after_q, hashes)) = try_raw_string_start(b, i) {
            i = skip_raw_string(b, after_q, hashes);
        } else if b[i] == b'"' {
            i = skip_quoted_string(b, i);
        } else if (b[i] == b'b' || b[i] == b'c')
            && b.get(i + 1) == Some(&b'"')
            && !is_ident_cont_before(b, i)
        {
            i = skip_quoted_string(b, i + 1);
        } else if let Some(next) = try_skip_char_literal(src, i) {
            i = next;
        } else if b[i] == open {
            depth += 1;
            i += 1;
        } else if b[i] == close {
            depth -= 1;
            i += 1;
        } else {
            i += 1;
        }
    }
    if depth == 0 { Some(i) } else { None }
}

fn skip_bracket_group(src: &str, open_pos: usize) -> Option<usize> {
    skip_balanced_delim(src, open_pos, b'[', b']')
}

/// Returns `true` iff outer attribute interior `inner` is `cfg(test)` or `cfg(all(..., test, ...))`.
/// Strictly rejects `not(test)` and `any(test, ...)`.
fn is_test_only_cfg_attr(inner: &str) -> bool {
    let t = inner.trim();
    let Some(rest) = t.strip_prefix("cfg") else {
        return false;
    };
    let rest = rest.trim();
    let Some(arg) = rest.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return false;
    };
    let arg = arg.trim();
    if arg == "test" {
        return true;
    }
    if let Some(all_rest) = arg.strip_prefix("all") {
        let all_rest = all_rest.trim();
        if let Some(list) = all_rest.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
            // Split top-level comma-separated predicates inside `all(...)`.
            let mut depth = 0usize;
            let mut start = 0usize;
            let bytes = list.as_bytes();
            for (idx, &ch) in bytes.iter().enumerate() {
                match ch {
                    b'(' => depth += 1,
                    b')' => depth = depth.saturating_sub(1),
                    b',' if depth == 0 => {
                        if list[start..idx].trim() == "test" {
                            return true;
                        }
                        start = idx + 1;
                    }
                    _ => {}
                }
            }
            if list[start..].trim() == "test" {
                return true;
            }
        }
    }
    false
}

/// If `start` begins an outer-attribute/doc-comment group containing a test-only `#[cfg(...)]`
/// directly attached to an inline `mod <name> { ... }`, returns the byte index right after the
/// matching `}` (plus optional trailing horizontal whitespace and one newline).
fn try_match_cfg_test_mod(src: &str, start: usize) -> Option<usize> {
    let b = src.as_bytes();
    let mut i = start;
    let mut has_test_cfg = false;

    loop {
        i = skip_ws_and_comments(b, i, true);
        if i >= b.len() {
            return None;
        }
        if is_outer_line_doc(b, i) {
            i = skip_line_comment(b, i);
            continue;
        }
        if is_outer_block_doc(b, i) {
            i = skip_block_comment(b, i);
            continue;
        }
        if b[i] == b'#' && b.get(i + 1) == Some(&b'[') {
            let attr_end = skip_bracket_group(src, i + 1)?;
            let inner = &src[i + 2..attr_end - 1];
            if is_test_only_cfg_attr(inner) {
                has_test_cfg = true;
            }
            i = attr_end;
            continue;
        }
        break;
    }

    if !has_test_cfg {
        return None;
    }

    // Optional visibility (`pub` or `pub(...)`).
    if src[i..].starts_with("pub") && !b.get(i + 3).copied().is_some_and(is_ident_cont) {
        i += 3;
        i = skip_ws_and_comments(b, i, false);
        if b.get(i) == Some(&b'(') {
            i = skip_balanced_delim(src, i, b'(', b')')?;
            i = skip_ws_and_comments(b, i, false);
        }
    }

    // Require keyword `mod` followed by an identifier and `{ ... }` (never external `mod foo;`).
    if !src[i..].starts_with("mod") || b.get(i + 3).copied().is_some_and(is_ident_cont) {
        return None;
    }
    i += 3;
    i = skip_ws_and_comments(b, i, false);
    if i >= b.len() {
        return None;
    }
    if src[i..].starts_with("r#") {
        i += 2;
    }
    if !b.get(i).copied().is_some_and(is_ident_start) {
        return None;
    }
    while b.get(i).copied().is_some_and(is_ident_cont) {
        i += 1;
    }
    i = skip_ws_and_comments(b, i, false);
    if b.get(i) != Some(&b'{') {
        return None;
    }

    let mut end = skip_balanced_delim(src, i, b'{', b'}')?;
    while matches!(b.get(end), Some(b' ') | Some(b'\t')) {
        end += 1;
    }
    if b.get(end) == Some(&b'\r') {
        end += 1;
    }
    if b.get(end) == Some(&b'\n') {
        end += 1;
    }
    Some(end)
}
