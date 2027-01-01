use std::collections::BTreeMap;
use std::env;
use std::fmt::Write as FmtWrite;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

fn is_safe_flag_value(s: &str) -> bool {
    if s.is_empty() || s.contains('\n') || s.contains('\r') || s.contains('/') || s.contains('\\') {
        return false;
    }
    // Strict allow-list of reproducible codegen/linker flags (never passes host paths).
    const ALLOWED_PREFIXES: &[&str] = &[
        "target-feature=",
        "target-cpu=",
        "opt-level=",
        "lto=",
        "codegen-units=",
        "panic=",
        "code-model=",
        "relocation-model=",
        "inline-threshold=",
        "force-frame-pointers=",
        "link-arg=-T",
    ];
    ALLOWED_PREFIXES.iter().any(|p| s.starts_with(p))
}

fn collect_sanitized_rustflags(is_riscv32: bool) -> String {
    let mut out: Vec<String> = Vec::new();
    let encoded = env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    let parts: Vec<&str> = if encoded.is_empty() {
        Vec::new()
    } else {
        encoded.split('\x1f').collect()
    };

    let mut i = 0;
    while i < parts.len() {
        let p = parts[i];
        if p == "--remap-path-prefix" {
            i += 2;
            continue;
        }
        if p.starts_with("--remap-path-prefix=") {
            i += 1;
            continue;
        }
        if (p == "-C" || p == "-Z") && i + 1 < parts.len() {
            let val = parts[i + 1];
            if is_safe_flag_value(val) {
                out.push(format!("{p} {val}"));
            }
            i += 2;
            continue;
        }
        if (p.starts_with("-C") || p.starts_with("-Z")) && p.len() > 2 {
            let val = &p[2..];
            if is_safe_flag_value(val) {
                out.push(p.to_string());
            }
            i += 1;
            continue;
        }
        i += 1;
    }

    if is_riscv32 && !out.iter().any(|f| f.contains("-Tbao1x.x")) {
        out.push("-C link-arg=-Tbao1x.x".to_string());
    }
    out.join(" ")
}

fn parse_cargo_toml_profile(cargo_toml: &str, profile: &str) -> (String, String) {
    let base_header = format!("[profile.{profile}]");
    let pkg_prefix = format!("[profile.{profile}.package.");

    let mut section = String::new();
    let mut base_kv: BTreeMap<String, String> = BTreeMap::new();
    let mut crate_opts: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for raw in cargo_toml.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line.to_string();
            continue;
        }
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim().trim_matches('"');
        if section == base_header {
            base_kv.insert(key.to_string(), val.to_string());
        } else if section.starts_with(&pkg_prefix) && section.ends_with(']') && key == "opt-level" {
            let crate_name = &section[pkg_prefix.len()..section.len() - 1];
            crate_opts
                .entry(val.to_string())
                .or_default()
                .push(crate_name.to_string());
        }
    }

    let opt = env::var("OPT_LEVEL").unwrap_or_else(|_| {
        base_kv
            .get("opt-level")
            .cloned()
            .unwrap_or_else(|| "?".to_string())
    });
    let debug = env::var("DEBUG").unwrap_or_else(|_| {
        base_kv
            .get("debug")
            .cloned()
            .unwrap_or_else(|| "false".to_string())
    });
    let mut fields = vec![format!("opt={opt}")];
    if let Some(lto) = base_kv.get("lto") {
        fields.push(format!("lto={lto}"));
    }
    if let Some(cgu) = base_kv.get("codegen-units") {
        fields.push(format!("cgu={cgu}"));
    }
    if let Some(panic) = base_kv.get("panic") {
        fields.push(format!("panic={panic}"));
    }
    fields.push(format!("debug={debug}"));
    let profile_summary = format!("{profile} ({})", fields.join(", "));

    let mut opt_groups: Vec<String> = Vec::new();
    for (lvl, mut crates) in crate_opts {
        crates.sort();
        opt_groups.push(format!("O{lvl}: {}", crates.join(", ")));
    }
    (profile_summary, opt_groups.join("; "))
}

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let link_dir = manifest_dir
        .join("..")
        .join("..")
        .join("crates")
        .join("bao1x-boot-rt")
        .join("link");

    let src = link_dir.join("bao1x.x");
    println!("cargo:rerun-if-changed={}", src.display());
    fs::copy(&src, out_dir.join("bao1x.x"))
        .expect("failed to copy bao1x-boot-rt linker script to OUT_DIR");

    let cargo_toml_path = manifest_dir.join("Cargo.toml");
    println!("cargo:rerun-if-changed={}", cargo_toml_path.display());
    let cargo_toml = fs::read_to_string(&cargo_toml_path).unwrap_or_default();

    println!("cargo:rustc-link-search={}", out_dir.display());
    for var in [
        "CARGO_CFG_TARGET_ARCH",
        "CARGO_CFG_TARGET_FEATURE",
        "CARGO_ENCODED_RUSTFLAGS",
        "PROFILE",
        "OPT_LEVEL",
        "DEBUG",
    ] {
        println!("cargo:rerun-if-env-changed={var}");
    }

    let is_riscv32 = env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("riscv32");
    if is_riscv32 {
        println!("cargo:rustc-link-arg=-Tbao1x.x");
    }

    // Collect full, deterministic, path-sanitized build configuration for `/status*`.
    let pkg_ver = env::var("CARGO_PKG_VERSION").unwrap_or_else(|_| "0.0.0".to_string());
    let edition = cargo_toml
        .lines()
        .find_map(|l| {
            let l = l.trim();
            l.strip_prefix("edition")
                .and_then(|r| r.split_once('='))
                .map(|(_, v)| v.trim().trim_matches('"').to_string())
        })
        .unwrap_or_else(|| "2024".to_string());
    let version = format!("{pkg_ver} (ed{edition})");

    let rustc_bin = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let rustc = Command::new(rustc_bin)
        .arg("-V")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|| "rustc unknown".to_string());

    let target = env::var("TARGET").unwrap_or_else(|_| "unknown".to_string());
    let profile = env::var("PROFILE").unwrap_or_else(|_| "unknown".to_string());
    let (profile_summary, crate_opts) = parse_cargo_toml_profile(&cargo_toml, &profile);

    let mut features: Vec<String> = env::vars()
        .filter_map(|(k, _)| {
            k.strip_prefix("CARGO_FEATURE_")
                .map(|f| f.to_ascii_lowercase().replace('_', "-"))
        })
        .collect();
    features.sort();
    let features_str = if features.is_empty() {
        "none".to_string()
    } else {
        features.join(", ")
    };

    let target_features = env::var("CARGO_CFG_TARGET_FEATURE")
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "default".to_string());

    let codegen_flags = collect_sanitized_rustflags(is_riscv32);

    println!("cargo:rerun-if-env-changed=BAO_DOMAIN");
    println!("cargo:rustc-env=BAO_BUILD_VERSION={version}");
    println!("cargo:rustc-env=BAO_BUILD_RUSTC={rustc}");
    println!("cargo:rustc-env=BAO_BUILD_TARGET={target}");
    println!("cargo:rustc-env=BAO_BUILD_PROFILE={profile_summary}");
    println!("cargo:rustc-env=BAO_BUILD_FEATURES={features_str}");
    println!("cargo:rustc-env=BAO_BUILD_TARGET_FEATURES={target_features}");
    println!("cargo:rustc-env=BAO_BUILD_CODEGEN_FLAGS={codegen_flags}");
    println!("cargo:rustc-env=BAO_BUILD_CRATE_OPTS={crate_opts}");

    generate_ssh_authorized_keys(&manifest_dir, &out_dir);
}

fn b64_val(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

/// Pure-`std` RFC 4648 standard base64 decoder (zero external build-dep crates).
fn decode_base64_std(input: &str) -> Result<Vec<u8>, &'static str> {
    let bytes = input.as_bytes();
    if bytes.is_empty() {
        return Err("empty base64 payload");
    }

    let trimmed = if bytes.ends_with(b"==") {
        if bytes.len() % 4 != 0 {
            return Err("invalid base64 padding length");
        }
        &bytes[..bytes.len() - 2]
    } else if bytes.ends_with(b"=") {
        if bytes.len() % 4 != 0 {
            return Err("invalid base64 padding length");
        }
        &bytes[..bytes.len() - 1]
    } else {
        bytes
    };

    if trimmed.is_empty() || trimmed.len() % 4 == 1 {
        return Err("invalid base64 length");
    }

    let mut out = Vec::with_capacity((trimmed.len() / 4) * 3 + 2);
    let mut chunks = trimmed.chunks_exact(4);
    for chunk in &mut chunks {
        let v0 = b64_val(chunk[0]).ok_or("invalid base64 character")?;
        let v1 = b64_val(chunk[1]).ok_or("invalid base64 character")?;
        let v2 = b64_val(chunk[2]).ok_or("invalid base64 character")?;
        let v3 = b64_val(chunk[3]).ok_or("invalid base64 character")?;
        out.push((v0 << 2) | (v1 >> 4));
        out.push((v1 << 4) | (v2 >> 2));
        out.push((v2 << 6) | v3);
    }

    let rem = chunks.remainder();
    match rem.len() {
        0 => {}
        2 => {
            let v0 = b64_val(rem[0]).ok_or("invalid base64 character")?;
            let v1 = b64_val(rem[1]).ok_or("invalid base64 character")?;
            if (v1 & 0x0f) != 0 {
                return Err("non-canonical trailing base64 bits");
            }
            out.push((v0 << 2) | (v1 >> 4));
        }
        3 => {
            let v0 = b64_val(rem[0]).ok_or("invalid base64 character")?;
            let v1 = b64_val(rem[1]).ok_or("invalid base64 character")?;
            let v2 = b64_val(rem[2]).ok_or("invalid base64 character")?;
            if (v2 & 0x03) != 0 {
                return Err("non-canonical trailing base64 bits");
            }
            out.push((v0 << 2) | (v1 >> 4));
            out.push((v1 << 4) | (v2 >> 2));
        }
        _ => return Err("invalid base64 remainder"),
    }

    Ok(out)
}

fn read_ssh_string(buf: &[u8]) -> Option<(&[u8], &[u8])> {
    if buf.len() < 4 {
        return None;
    }
    let len = u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]) as usize;
    let rest = &buf[4..];
    if rest.len() < len {
        return None;
    }
    Some((&rest[..len], &rest[len..]))
}

/// Decode an OpenSSH `ssh-ed25519` wire blob (`string("ssh-ed25519") || string(pk[32])`).
fn parse_ssh_ed25519_pubkey(b64: &str) -> Result<[u8; 32], &'static str> {
    let blob = decode_base64_std(b64)?;
    let (alg, rest) = read_ssh_string(&blob).ok_or("truncated SSH algorithm string")?;
    if alg != b"ssh-ed25519" {
        return Err("SSH blob algorithm mismatch");
    }
    let (pk, trailing) = read_ssh_string(rest).ok_or("truncated Ed25519 public key")?;
    if !trailing.is_empty() {
        return Err("unexpected trailing bytes in SSH key blob");
    }
    let pk_arr: [u8; 32] = pk
        .try_into()
        .map_err(|_| "Ed25519 public key length must be exactly 32 bytes")?;
    Ok(pk_arr)
}

/// Decode an OpenSSH 10.6 `ssh-mldsa44-ed25519` wire blob:
/// `string("ssh-mldsa44-ed25519") || string(mldsa44_pk[1312] || ed25519_pk[32])` (exact `1,371 B`).
fn parse_ssh_mldsa44_ed25519_pubkey(b64: &str) -> Result<([u8; 1312], [u8; 32]), &'static str> {
    const EXPECTED_BLOB_LEN: usize = 4 + 19 + 4 + 1312 + 32; // 1_371
    let blob = decode_base64_std(b64)?;
    if blob.len() != EXPECTED_BLOB_LEN {
        return Err("`ssh-mldsa44-ed25519` blob length must be exactly 1371 bytes");
    }
    let (alg, rest) = read_ssh_string(&blob).ok_or("truncated SSH algorithm string")?;
    if alg != b"ssh-mldsa44-ed25519" {
        return Err("SSH blob algorithm mismatch");
    }
    let (combined, trailing) =
        read_ssh_string(rest).ok_or("truncated `ssh-mldsa44-ed25519` public key")?;
    if !trailing.is_empty() {
        return Err("unexpected trailing bytes in SSH key blob");
    }
    if combined.len() != 1312 + 32 {
        return Err("`ssh-mldsa44-ed25519` key payload must be 1344 bytes");
    }
    let mldsa44_pk: [u8; 1312] = combined[..1312]
        .try_into()
        .map_err(|_| "invalid ML-DSA-44 public key length")?;
    let ed25519_pk: [u8; 32] = combined[1312..]
        .try_into()
        .map_err(|_| "invalid Ed25519 public key length")?;
    Ok((mldsa44_pk, ed25519_pk))
}

fn generate_ssh_authorized_keys(manifest_dir: &Path, out_dir: &Path) {
    println!("cargo:rerun-if-env-changed=BAO_SSH_AUTHORIZED_KEYS_FILE");

    let key_path = env::var_os("BAO_SSH_AUTHORIZED_KEYS_FILE")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| manifest_dir.join("ssh_authorized_keys.pub"));
    println!("cargo:rerun-if-changed={}", key_path.display());

    let mut ed25519_keys: Vec<[u8; 32]> = Vec::new();
    let mut mldsa44_ed25519_keys: Vec<([u8; 1312], [u8; 32])> = Vec::new();

    match fs::read_to_string(&key_path) {
        Ok(contents) => {
            for (idx, raw_line) in contents.lines().enumerate() {
                let line_no = idx + 1;
                let line = raw_line.trim();
                if line.is_empty() || line.starts_with('#') {
                    continue;
                }
                let mut parts = line.split_ascii_whitespace();
                let Some(alg) = parts.next() else {
                    continue;
                };
                let Some(b64) = parts.next() else {
                    panic!(
                        "SSH authorized keys line {line_no}: missing base64 public key blob"
                    );
                };
                // Any trailing tokens (comments, usernames, hostnames) are intentionally ignored.
                match alg {
                    "ssh-ed25519" => {
                        let pk = parse_ssh_ed25519_pubkey(b64).unwrap_or_else(|e| {
                            panic!(
                                "SSH authorized keys line {line_no}: invalid `ssh-ed25519` key: {e}"
                            )
                        });
                        ed25519_keys.push(pk);
                    }
                    "ssh-mldsa44-ed25519" => {
                        let pair = parse_ssh_mldsa44_ed25519_pubkey(b64).unwrap_or_else(|e| {
                            panic!(
                                "SSH authorized keys line {line_no}: invalid `ssh-mldsa44-ed25519` key: {e}"
                            )
                        });
                        mldsa44_ed25519_keys.push(pair);
                    }
                    _ => {
                        panic!(
                            "SSH authorized keys line {line_no}: unsupported SSH key algorithm"
                        );
                    }
                }
            }
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            // Fail-closed: missing key file (e.g., offline quine rebuild from `/src.tar.gz`)
            // emits empty authorized key lists without failing the build.
        }
        Err(e) => {
            panic!("failed to read SSH authorized keys file: {e}");
        }
    }

    let mut generated = String::with_capacity(
        512 + ed25519_keys.len() * 240 + mldsa44_ed25519_keys.len() * 8_400,
    );
    generated.push_str("// Auto-generated by bins/bao1x-httpd/build.rs — DO NOT EDIT.\n");
    generated.push_str("#[allow(dead_code)]\npub const SSH_PENDING_MLDSA44_COUNT: usize = 0;\n");
    if ed25519_keys.is_empty() {
        generated.push_str(
            "#[allow(dead_code)]\npub static SSH_AUTHORIZED_ED25519_KEYS: &[[u8; 32]] = &[];\n",
        );
    } else {
        generated.push_str(
            "#[allow(dead_code)]\npub static SSH_AUTHORIZED_ED25519_KEYS: &[[u8; 32]] = &[\n",
        );
        for pk in &ed25519_keys {
            generated.push_str("    [\n");
            for row in pk.chunks(8) {
                generated.push_str("        ");
                for (i, b) in row.iter().enumerate() {
                    if i > 0 {
                        generated.push(' ');
                    }
                    let _ = write!(generated, "0x{b:02x},");
                }
                generated.push('\n');
            }
            generated.push_str("    ],\n");
        }
        generated.push_str("];\n");
    }

    if mldsa44_ed25519_keys.is_empty() {
        generated.push_str(
            "#[allow(dead_code)]\npub static SSH_AUTHORIZED_MLDSA44_ED25519_KEYS: &[([u8; 1312], [u8; 32])] = &[];\n",
        );
    } else {
        generated.push_str(
            "#[allow(dead_code)]\npub static SSH_AUTHORIZED_MLDSA44_ED25519_KEYS: &[([u8; 1312], [u8; 32])] = &[\n",
        );
        for (ml_pk, ed_pk) in &mldsa44_ed25519_keys {
            generated.push_str("    (\n        [\n");
            for row in ml_pk.chunks(16) {
                generated.push_str("            ");
                for (i, b) in row.iter().enumerate() {
                    if i > 0 {
                        generated.push(' ');
                    }
                    let _ = write!(generated, "0x{b:02x},");
                }
                generated.push('\n');
            }
            generated.push_str("        ],\n        [\n");
            for row in ed_pk.chunks(8) {
                generated.push_str("            ");
                for (i, b) in row.iter().enumerate() {
                    if i > 0 {
                        generated.push(' ');
                    }
                    let _ = write!(generated, "0x{b:02x},");
                }
                generated.push('\n');
            }
            generated.push_str("        ],\n    ),\n");
        }
        generated.push_str("];\n");
    }

    fs::write(out_dir.join("ssh_authorized_keys.rs"), generated)
        .expect("failed to write OUT_DIR/ssh_authorized_keys.rs");
}
