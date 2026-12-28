use std::process::{Command, Stdio};

use acme_min::crc32_ieee;
use bao_sftp::sftp::{
    SSH_FILEXFER_ATTR_ACMODTIME, SSH_FILEXFER_ATTR_PERMISSIONS, SSH_FILEXFER_ATTR_SIZE,
    SSH_FX_BAD_MESSAGE, SSH_FX_EOF, SSH_FX_FAILURE, SSH_FX_NO_SUCH_FILE, SSH_FX_OK,
    SSH_FX_OP_UNSUPPORTED, SSH_FX_PERMISSION_DENIED, SSH_FXF_CREAT, SSH_FXF_READ, SSH_FXF_TRUNC,
    SSH_FXF_WRITE, SSH_FXP_ATTRS, SSH_FXP_CLOSE, SSH_FXP_DATA, SSH_FXP_EXTENDED, SSH_FXP_FSETSTAT,
    SSH_FXP_FSTAT, SSH_FXP_HANDLE, SSH_FXP_INIT, SSH_FXP_LSTAT, SSH_FXP_MKDIR, SSH_FXP_NAME,
    SSH_FXP_OPEN, SSH_FXP_OPENDIR, SSH_FXP_READ, SSH_FXP_READDIR, SSH_FXP_REALPATH, SSH_FXP_REMOVE,
    SSH_FXP_RENAME, SSH_FXP_RMDIR, SSH_FXP_SETSTAT, SSH_FXP_STAT, SSH_FXP_STATUS, SSH_FXP_VERSION,
    SSH_FXP_WRITE,
};
use bao_sftp::{
    BaoRamFs, BaoRramFs, BaoVfs, FileKind, FsError, OpenFlags, RRAM_BLOCK_COUNT, RRAM_FS_BASE,
    RRAM_FS_LEN, SetAttr, SftpError, SftpSession, SliceTxSink, mime_type_for_path,
};
use bao1x_rram_vault::{KEYVAULT_BASE_ADDR, PART_ACME_AB_BASE, PART_ACME_AB_LEN, RramRegion, SimRram};

type SimFsRegion = RramRegion<RRAM_FS_BASE, RRAM_FS_LEN, SimRram>;

fn make_sim_fs() -> BaoRramFs<SimFsRegion> {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    BaoRramFs::mount(region).expect("mount blank BaoRramFs")
}

fn remount_sim_fs(sim: SimRram) -> BaoRramFs<SimFsRegion> {
    let region = SimFsRegion::new_user_data(sim);
    BaoRramFs::mount(region).expect("remount BaoRramFs")
}

fn pattern_bytes(len: usize, seed: u8) -> Vec<u8> {
    (0..len)
        .map(|i| seed.wrapping_add((i as u8).wrapping_mul(37)) ^ ((i >> 8) as u8))
        .collect()
}

// =============================================================================
// 1. Zero-wear boot & partition isolation tests
// =============================================================================

#[test]
fn zero_wear_boot_on_blank_rram() {
    let fs = make_sim_fs();
    assert_eq!(fs.seq(), 0);
    assert_eq!(fs.inode_count(), 0);
    assert_eq!(fs.free_blocks(), RRAM_BLOCK_COUNT);
    assert_eq!(fs.readdir("/").unwrap().len(), 0);
    assert_eq!(fs.storage().backend().total_word_commits, 0);
}

#[test]
fn rram_writes_never_touch_acme_or_keyvault_partitions() {
    let mut fs = make_sim_fs();
    let payload = pattern_bytes(12_345, 0x42);
    fs.mkdir("/assets", 0o755, 1_700_000_000).unwrap();
    fs.write_file_atomic("/assets/app.wasm", &payload, 0o644, 1_700_000_001)
        .unwrap();

    let sim = fs.storage().backend();
    assert!(sim.total_word_commits > 0);
    // ACME 16 KiB partition (0x603B_0000..0x603B_4000) untouched!
    assert_eq!(
        sim.wear_min_max(PART_ACME_AB_BASE, PART_ACME_AB_LEN),
        Some((0, 0))
    );
    // Key-Vault 4 KiB page (0x603D_9000..0x603D_A000) untouched!
    assert_eq!(sim.wear_min_max(KEYVAULT_BASE_ADDR, 4096), Some((0, 0)));
}

// =============================================================================
// 2. RRAM FS persistence, remount, random I/O, CoW, wear leveling
// =============================================================================

#[test]
fn rram_persistence_remount_and_arbitrary_filenames() {
    let mut fs = make_sim_fs();

    // Arbitrary filenames, extensions, dotfiles, spaces, no extension — NO allowlist!
    fs.mkdir("/www", 0o755, 100).unwrap();
    fs.mkdir("/www/sub dir", 0o750, 101).unwrap();

    let f1 = pattern_bytes(5_000, 1);
    let f2 = b"#!/bin/sh\necho hi\n".to_vec();
    let f3 = pattern_bytes(1_024, 99);
    let f4 = Vec::new(); // 0-byte empty file

    fs.write_file_atomic("/index.html", &f1, 0o644, 200)
        .unwrap();
    fs.write_file_atomic("/.htaccess", b"Deny from none", 0o600, 201)
        .unwrap();
    fs.write_file_atomic("/Makefile", b"all:\n\t@true\n", 0o644, 202)
        .unwrap();
    fs.write_file_atomic("/www/run.sh", &f2, 0o755, 203)
        .unwrap();
    fs.write_file_atomic("/www/sub dir/weird file.php.bak", &f3, 0o640, 204)
        .unwrap();
    fs.write_file_atomic("/empty", &f4, 0o644, 205).unwrap();

    let expected_seq = fs.seq();
    assert!(expected_seq >= 8);

    // Remount fresh from underlying SimRram!
    let sim = fs.into_storage().into_backend();
    let fs2 = remount_sim_fs(sim);
    assert_eq!(fs2.seq(), expected_seq);

    assert_eq!(fs2.read_file_to_vec("/index.html").unwrap(), f1);
    assert_eq!(fs2.stat("/index.html").unwrap().crc32, crc32_ieee(&f1));
    assert_eq!(
        fs2.read_file_to_vec("/.htaccess").unwrap(),
        b"Deny from none"
    );
    assert_eq!(fs2.stat("/.htaccess").unwrap().mode, 0o600);
    assert_eq!(fs2.read_file_to_vec("/Makefile").unwrap(), b"all:\n\t@true\n");
    assert_eq!(fs2.read_file_to_vec("/www/run.sh").unwrap(), f2);
    assert_eq!(
        fs2.read_file_to_vec("/www/sub dir/weird file.php.bak")
            .unwrap(),
        f3
    );
    assert_eq!(fs2.read_file_to_vec("/empty").unwrap(), f4);
    assert_eq!(fs2.stat("/empty").unwrap().size, 0);
}

#[test]
fn rram_random_offset_sparse_append_truncate_rename_and_wear_spread() {
    let mut fs = make_sim_fs();

    // Random offset + sparse gap + read-after-write on same handle
    let h = fs
        .open("/rand.bin", OpenFlags::read_write_create(), 0o644, 10)
        .unwrap();
    fs.write_handle(h, 0, b"HELLO", 11).unwrap();
    fs.write_handle(h, 600, b"WORLD", 12).unwrap();
    let mut tmp = [0u8; 605];
    assert_eq!(fs.read_handle(h, 0, &mut tmp).unwrap(), 605);
    assert_eq!(&tmp[..5], b"HELLO");
    assert!(tmp[5..600].iter().all(|&b| b == 0));
    assert_eq!(&tmp[600..605], b"WORLD");
    fs.close(h, 13).unwrap();

    // Partial CoW modify in the middle
    let h = fs
        .open(
            "/rand.bin",
            OpenFlags {
                read: true,
                write: true,
                ..OpenFlags::default()
            },
            0,
            20,
        )
        .unwrap();
    fs.write_handle(h, 510, b"XXXX", 21).unwrap(); // spans block 0..1 boundary!
    fs.close(h, 22).unwrap();

    let full = fs.read_file_to_vec("/rand.bin").unwrap();
    assert_eq!(full.len(), 605);
    assert_eq!(&full[..5], b"HELLO");
    assert_eq!(&full[510..514], b"XXXX");
    assert_eq!(&full[600..605], b"WORLD");

    // Append mode
    let h = fs
        .open(
            "/rand.bin",
            OpenFlags {
                write: true,
                append: true,
                ..OpenFlags::default()
            },
            0,
            30,
        )
        .unwrap();
    fs.write_handle(h, 0, b"!!!", 31).unwrap(); // offset ignored in append mode
    fs.close(h, 32).unwrap();
    let full = fs.read_file_to_vec("/rand.bin").unwrap();
    assert_eq!(full.len(), 608);
    assert_eq!(&full[605..608], b"!!!");

    // Truncate via setstat
    fs.setstat(
        "/rand.bin",
        SetAttr {
            size: Some(10),
            mode: Some(0o600),
            mtime: Some(999),
        },
    )
    .unwrap();
    let st = fs.stat("/rand.bin").unwrap();
    assert_eq!(st.size, 10);
    assert_eq!(st.mode, 0o600);
    assert_eq!(st.mtime, 999);
    assert_eq!(fs.read_file_to_vec("/rand.bin").unwrap(), b"HELLO\0\0\0\0\0");

    // Directory rename updates descendants atomically
    fs.mkdir("/dir_a", 0o755, 40).unwrap();
    fs.mkdir("/dir_a/nested", 0o755, 41).unwrap();
    fs.write_file_atomic("/dir_a/nested/leaf.txt", b"leaf", 0o644, 42)
        .unwrap();
    assert_eq!(fs.rmdir("/dir_a"), Err(FsError::NotEmpty));
    fs.rename("/dir_a", "/dir_b").unwrap();
    assert_eq!(fs.stat("/dir_a"), Err(FsError::NotFound));
    assert_eq!(
        fs.read_file_to_vec("/dir_b/nested/leaf.txt").unwrap(),
        b"leaf"
    );

    // Wear-leveling check: overwrite a 512 B file 20 times and ensure max block wear is tiny
    for i in 0..20u8 {
        let data = [i.wrapping_add(1); 512];
        fs.write_file_atomic("/wear.bin", &data, 0o644, 100 + i as u32)
            .unwrap();
    }
    let data_start = RRAM_FS_BASE + bao_sftp::RRAM_DATA_OFFSET as u32;
    let data_len = RRAM_BLOCK_COUNT * bao_sftp::RRAM_BLOCK_SIZE;
    let (_min_w, max_w) = fs
        .storage()
        .backend()
        .wear_min_max(data_start, data_len)
        .unwrap();
    assert!(
        max_w <= 2,
        "expected round-robin CoW allocation to keep max data word wear <= 2, got {}",
        max_w
    );
}

#[test]
fn rram_aborted_write_leaves_committed_state_untouched() {
    let mut fs = make_sim_fs();
    let orig = pattern_bytes(2_048, 7);
    fs.write_file_atomic("/index.html", &orig, 0o644, 100)
        .unwrap();
    let free_before = fs.free_blocks();
    let seq_before = fs.seq();

    // Open for overwrite, flush multiple 512 B blocks to RRAM, then abort without close!
    let h = fs
        .open("/index.html", OpenFlags::write_create_truncate(), 0o644, 200)
        .unwrap();
    let replacement = pattern_bytes(4_096, 88);
    fs.write_handle(h, 0, &replacement, 201).unwrap();
    // Even while open, committed reads see the original intact!
    assert_eq!(fs.read_file_to_vec("/index.html").unwrap(), orig);

    fs.abort(h);
    assert_eq!(fs.free_blocks(), free_before);
    assert_eq!(fs.seq(), seq_before);
    assert_eq!(fs.read_file_to_vec("/index.html").unwrap(), orig);

    // Remount also sees exact original and zero leaked blocks!
    let fs2 = remount_sim_fs(fs.into_storage().into_backend());
    assert_eq!(fs2.free_blocks(), free_before);
    assert_eq!(fs2.read_file_to_vec("/index.html").unwrap(), orig);
}

// =============================================================================
// 3. Exhaustive Power-Loss Fault Injection Tests (`SimRram::fail_after_bytes`)
// =============================================================================

#[derive(Clone, PartialEq, Eq, Debug)]
struct FsSnapshot {
    entries: Vec<(String, FileKind, u16, u32, Vec<u8>)>,
    free_blocks: usize,
}

fn capture_snapshot(fs: &BaoRramFs<SimFsRegion>) -> FsSnapshot {
    fn walk(
        fs: &BaoRramFs<SimFsRegion>,
        dir: &str,
        out: &mut Vec<(String, FileKind, u16, u32, Vec<u8>)>,
    ) {
        for e in fs.readdir(dir).unwrap() {
            let full = if dir == "/" {
                format!("/{}", e.name)
            } else {
                format!("{}/{}", dir, e.name)
            };
            let bytes = if e.stat.kind == FileKind::File {
                let data = fs.read_file_to_vec(&full).unwrap();
                assert_eq!(e.stat.crc32, crc32_ieee(&data));
                data
            } else {
                Vec::new()
            };
            out.push((full.clone(), e.stat.kind, e.stat.mode, e.stat.mtime, bytes));
            if e.stat.kind == FileKind::Directory {
                walk(fs, &full, out);
            }
        }
    }
    let mut entries = Vec::new();
    walk(fs, "/", &mut entries);
    FsSnapshot {
        entries,
        free_blocks: fs.free_blocks(),
    }
}

fn verify_power_loss_atomicity<F>(base_sim: &SimRram, op: F)
where
    F: Fn(&mut BaoRramFs<SimFsRegion>) -> Result<(), FsError>,
{
    // Compute exact "before" snapshot.
    let before_fs = remount_sim_fs(base_sim.clone());
    let before_snap = capture_snapshot(&before_fs);

    // Run operation cleanly once to learn total word commits and exact "after" snapshot.
    let mut clean_fs = remount_sim_fs(base_sim.clone());
    let commits_before = clean_fs.storage().backend().total_word_commits;
    op(&mut clean_fs).expect("clean op must succeed");
    let commits_after = clean_fs.storage().backend().total_word_commits;
    let delta_bytes = ((commits_after - commits_before) as usize) * 32;
    let after_snap = capture_snapshot(&clean_fs);
    assert_ne!(before_snap, after_snap, "test op must mutate state");

    // Inject power loss at EVERY 32-byte word boundary AND mid-word (16 B) boundaries!
    let mut saw_before = false;
    let mut saw_after = false;
    for cut in (0..=delta_bytes + 32).step_by(16) {
        let mut sim = base_sim.clone();
        sim.fail_after_bytes = Some(cut);
        let mut fs = remount_sim_fs(sim);
        let res = op(&mut fs);

        // Power lost! Clear fault injection and remount from raw RRAM bytes.
        let mut crashed_sim = fs.into_storage().into_backend();
        crashed_sim.fail_after_bytes = None;
        let recovered = remount_sim_fs(crashed_sim);
        let rec_snap = capture_snapshot(&recovered);

        if rec_snap == before_snap {
            saw_before = true;
            assert!(
                res.is_err(),
                "if op returned Ok(()), remount must see new state (cut={cut})"
            );
        } else if rec_snap == after_snap {
            saw_after = true;
        } else {
            panic!(
                "POWER-LOSS CORRUPTION at cut={cut} bytes!\nrecovered={rec_snap:?}\nbefore={before_snap:?}\nafter={after_snap:?}"
            );
        }
    }
    assert!(saw_before, "expected at least one pre-commit cut");
    assert!(saw_after, "expected at least one post-commit cut");
}

#[test]
fn power_loss_fault_injection_across_create_overwrite_rename_delete() {
    // Seed initial filesystem with a file + dir so both A and B slots get exercised.
    let mut seed = make_sim_fs();
    seed.mkdir("/web", 0o755, 10).unwrap();
    seed.write_file_atomic("/web/index.html", &pattern_bytes(1_500, 11), 0o644, 11)
        .unwrap();
    let sim_after_seed = seed.into_storage().into_backend();

    // 1. Power-loss during multi-block CREATE
    verify_power_loss_atomicity(&sim_after_seed, |fs| {
        fs.write_file_atomic("/web/style.css", &pattern_bytes(2_100, 22), 0o644, 12)
    });

    // 2. Power-loss during multi-block OVERWRITE (exercises CoW!)
    verify_power_loss_atomicity(&sim_after_seed, |fs| {
        fs.write_file_atomic("/web/index.html", &pattern_bytes(3_000, 33), 0o644, 13)
    });

    // 3. Power-loss during RENAME (directory with child)
    verify_power_loss_atomicity(&sim_after_seed, |fs| fs.rename("/web", "/site"));

    // 4. Power-loss during REMOVE
    verify_power_loss_atomicity(&sim_after_seed, |fs| fs.remove("/web/index.html"));
}

// =============================================================================
// 4. Ephemeral /tmp/ SRAM Filesystem (`BaoRamFs`) Tests
// =============================================================================

#[test]
fn ram_fs_strict_byte_cap_and_crud() {
    let mut ram = BaoRamFs::new(4_096);
    assert_eq!(ram.max_bytes(), 4_096);
    assert_eq!(ram.used_bytes(), 0);

    ram.mkdir("/sub", 0o755, 1).unwrap();
    ram.write_file("/sub/a.bin", &pattern_bytes(2_048, 5), 0o644, 2)
        .unwrap();
    assert_eq!(ram.used_bytes(), 2_048);

    ram.write_file("/b.bin", &pattern_bytes(2_048, 6), 0o644, 3)
        .unwrap();
    assert_eq!(ram.used_bytes(), 4_096);
    assert_eq!(ram.free_bytes(), 0);

    // Writing even 1 more byte MUST return NoSpace and NEVER panic!
    assert_eq!(ram.write_file("/c.bin", b"x", 0o644, 4), Err(FsError::NoSpace));
    assert_eq!(ram.used_bytes(), 4_096);

    // Overwriting existing file beyond cap also fails cleanly without losing old bytes
    let h = ram
        .open(
            "/b.bin",
            OpenFlags {
                read: true,
                write: true,
                ..OpenFlags::default()
            },
            0,
            5,
        )
        .unwrap();
    assert_eq!(ram.write_handle(h, 2_048, b"z", 5), Err(FsError::NoSpace));
    ram.close(h).unwrap();
    assert_eq!(ram.used_bytes(), 4_096);

    // Removing frees space immediately!
    ram.remove("/b.bin").unwrap();
    assert_eq!(ram.used_bytes(), 2_048);
    ram.write_file("/c.bin", &pattern_bytes(2_048, 7), 0o644, 6)
        .unwrap();
    assert_eq!(ram.used_bytes(), 4_096);
}

// =============================================================================
// 5. Unified BaoVfs & HTTP Serving Helpers
// =============================================================================

#[test]
fn vfs_mounts_traversal_rejection_and_http_helpers() {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    let mut vfs = BaoVfs::mount(region, 8_192).unwrap();

    // Virtual /tmp always exists in /
    let root_entries = vfs.readdir("/").unwrap();
    assert_eq!(root_entries.len(), 1);
    assert_eq!(root_entries[0].name, "tmp");
    assert_eq!(vfs.stat("/tmp").unwrap().kind, FileKind::Directory);
    assert_eq!(vfs.mkdir("/tmp", 0o755, 1), Err(FsError::AlreadyExists));
    assert_eq!(vfs.rmdir("/tmp"), Err(FsError::PermissionDenied));
    assert_eq!(vfs.remove("/tmp"), Err(FsError::PermissionDenied));

    // Writes to /tmp do ZERO RRAM writes!
    let h = vfs
        .open("/tmp/ephem.json", OpenFlags::write_create_truncate(), 0o644, 50)
        .unwrap();
    vfs.write_handle(h, 0, br#"{"ok":true}"#, 50).unwrap();
    vfs.close(h, 50).unwrap();
    assert_eq!(vfs.rram().storage().backend().total_word_commits, 0);

    // Writes to / persist in RRAM and are visible via HTTP only AFTER close!
    let h = vfs
        .open("/index.html", OpenFlags::write_create_truncate(), 0o644, 60)
        .unwrap();
    vfs.write_handle(h, 0, b"<h1>v1</h1>", 60).unwrap();
    assert!(vfs.http_stat("/index.html").is_none()); // Not committed yet!
    vfs.close(h, 60).unwrap();

    let meta = vfs.http_stat("/index.html").unwrap();
    assert_eq!(meta.size, 11);
    assert_eq!(meta.content_type, "text/html; charset=utf-8");
    assert_eq!(meta.etag_crc32, crc32_ieee(b"<h1>v1</h1>"));
    assert!(!meta.is_ram);

    let tmp_meta = vfs.http_lookup("/tmp/ephem.json").unwrap();
    assert!(tmp_meta.is_ram);
    assert_eq!(tmp_meta.content_type, "application/json; charset=utf-8");

    // Chunked HTTP read
    let mut buf = [0u8; 4];
    assert_eq!(vfs.http_read_chunk("/index.html", 0, &mut buf).unwrap(), 4);
    assert_eq!(&buf, b"<h1>");
    assert_eq!(vfs.http_read("/index.html", 4, &mut buf).unwrap(), 4);
    assert_eq!(&buf, b"v1</");
    assert_eq!(vfs.http_read("/index.html", 8, &mut buf).unwrap(), 3);
    assert_eq!(&buf[..3], b"h1>");
    assert_eq!(vfs.http_read("/index.html", 11, &mut buf).unwrap(), 0);

    // Cross-mount rename rejected cleanly with Unsupported (EXDEV)
    assert_eq!(
        vfs.rename("/index.html", "/tmp/index.html"),
        Err(FsError::Unsupported)
    );
    assert_eq!(
        vfs.rename("/tmp/ephem.json", "/ephem.json"),
        Err(FsError::Unsupported)
    );

    // Path traversal & invalid char rejection
    assert_eq!(vfs.stat("../../etc/passwd"), Err(FsError::InvalidPath));
    assert_eq!(vfs.stat("/.."), Err(FsError::InvalidPath));
    assert_eq!(vfs.stat("/a/../../b"), Err(FsError::InvalidPath));
    assert_eq!(vfs.stat("/bad\0name"), Err(FsError::InvalidPath));
    assert_eq!(vfs.stat("/bad\nname"), Err(FsError::InvalidPath));
    assert!(vfs.http_stat("../../etc/passwd").is_none());
    assert!(vfs.http_stat("/").is_none());
    assert!(vfs.http_stat("/tmp").is_none());

    // Internal .. canonicalizes safely without escaping root
    assert_eq!(
        vfs.canonicalize_abs("//foo/bar/../index.html").unwrap(),
        "/foo/index.html"
    );

    // MIME type detection
    assert_eq!(mime_type_for_path("/a/b/INDEX.HTML"), "text/html; charset=utf-8");
    assert_eq!(mime_type_for_path("style.css"), "text/css; charset=utf-8");
    assert_eq!(mime_type_for_path("app.mjs"), "application/javascript; charset=utf-8");
    assert_eq!(mime_type_for_path("pic.svg"), "image/svg+xml");
    assert_eq!(mime_type_for_path("pic.png"), "image/png");
    assert_eq!(mime_type_for_path("pic.webp"), "image/webp");
    assert_eq!(mime_type_for_path("mod.wasm"), "application/wasm");
    assert_eq!(mime_type_for_path(".gitignore"), "application/octet-stream");
    assert_eq!(mime_type_for_path("Makefile"), "application/octet-stream");
    assert_eq!(mime_type_for_path("weird.customext"), "application/octet-stream");
}

// =============================================================================
// 6. Streaming SFTP v3 Protocol Tests (32 KiB writes fragmented 137 B at a time!)
// =============================================================================

fn sftp_pkt(ty: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(5 + body.len());
    out.extend_from_slice(&((1 + body.len()) as u32).to_be_bytes());
    out.push(ty);
    out.extend_from_slice(body);
    out
}

fn push_str(buf: &mut Vec<u8>, s: &[u8]) {
    buf.extend_from_slice(&(s.len() as u32).to_be_bytes());
    buf.extend_from_slice(s);
}

fn parse_reply(buf: &[u8]) -> (u8, Vec<u8>, usize) {
    assert!(buf.len() >= 5, "reply too short");
    let len = u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]) as usize;
    assert!(buf.len() >= 4 + len, "incomplete reply packet");
    (buf[4], buf[5..4 + len].to_vec(), 4 + len)
}

fn read_u32_be(b: &[u8], off: usize) -> u32 {
    u32::from_be_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[test]
fn sftp_v3_full_streaming_lifecycle_32kib_fragmented_writes() {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    let mut vfs = BaoVfs::mount_default(region).unwrap();
    let mut sftp = SftpSession::new();
    let mut tx = Vec::new();

    // 1. INIT -> VERSION 3
    let init = sftp_pkt(SSH_FXP_INIT, &3u32.to_be_bytes());
    sftp.feed_bytes(&init, &mut vfs, 1_700_000_000, &mut tx)
        .unwrap();
    let (ty, body, used) = parse_reply(&tx);
    assert_eq!(used, tx.len());
    assert_eq!(ty, SSH_FXP_VERSION);
    assert_eq!(read_u32_be(&body, 0), 3);
    tx.clear();

    // 2. REALPATH "." -> "/"
    let mut b = 1u32.to_be_bytes().to_vec();
    push_str(&mut b, b".");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_REALPATH, &b), &mut vfs, 1_700_000_001, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_NAME);
    assert_eq!(read_u32_be(&body, 0), 1); // req_id
    assert_eq!(read_u32_be(&body, 4), 1); // count
    let flen = read_u32_be(&body, 8) as usize;
    assert_eq!(&body[12..12 + flen], b"/");
    tx.clear();

    // 3. MKDIR /uploads
    let mut b = 2u32.to_be_bytes().to_vec();
    push_str(&mut b, b"/uploads");
    b.extend_from_slice(&SSH_FILEXFER_ATTR_PERMISSIONS.to_be_bytes());
    b.extend_from_slice(&0o755u32.to_be_bytes());
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_MKDIR, &b), &mut vfs, 1_700_000_002, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    tx.clear();

    // 4. OPEN /uploads/big.bin (WRITE | CREAT | TRUNC)
    let mut b = 3u32.to_be_bytes().to_vec();
    push_str(&mut b, b"/uploads/big.bin");
    b.extend_from_slice(&(SSH_FXF_WRITE | SSH_FXF_CREAT | SSH_FXF_TRUNC).to_be_bytes());
    b.extend_from_slice(&0u32.to_be_bytes()); // empty attrs
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_OPEN, &b), &mut vfs, 1_700_000_003, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_HANDLE);
    let hlen = read_u32_be(&body, 4) as usize;
    let handle = body[8..8 + hlen].to_vec();
    tx.clear();

    // 5. STREAMING 32 KiB SSH_FXP_WRITE delivered 137 bytes at a time!
    let big_payload = pattern_bytes(32_768, 0xAB);
    let mut wbody = 4u32.to_be_bytes().to_vec();
    push_str(&mut wbody, &handle);
    wbody.extend_from_slice(&0u64.to_be_bytes()); // offset 0
    push_str(&mut wbody, &big_payload);
    let wpkt = sftp_pkt(SSH_FXP_WRITE, &wbody);

    for chunk in wpkt.chunks(137) {
        sftp.feed_bytes(chunk, &mut vfs, 1_700_000_004, &mut tx)
            .unwrap();
    }
    let (ty, body, used) = parse_reply(&tx);
    assert_eq!(used, tx.len());
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 0), 4);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    tx.clear();

    // FSTAT while still open shows staged 32,768 B size!
    let mut b = 5u32.to_be_bytes().to_vec();
    push_str(&mut b, &handle);
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_FSTAT, &b), &mut vfs, 1_700_000_005, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_ATTRS);
    let sz = u64::from_be_bytes(body[8..16].try_into().unwrap());
    assert_eq!(sz, 32_768);
    tx.clear();

    // FSETSTAT mode=0o600
    let mut b = 6u32.to_be_bytes().to_vec();
    push_str(&mut b, &handle);
    b.extend_from_slice(&(SSH_FILEXFER_ATTR_PERMISSIONS | SSH_FILEXFER_ATTR_ACMODTIME).to_be_bytes());
    b.extend_from_slice(&0o600u32.to_be_bytes());
    b.extend_from_slice(&1_700_000_006u32.to_be_bytes());
    b.extend_from_slice(&1_700_000_006u32.to_be_bytes());
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_FSETSTAT, &b), &mut vfs, 1_700_000_006, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    tx.clear();

    // 6. CLOSE -> commits atomically to RRAM!
    let mut b = 7u32.to_be_bytes().to_vec();
    push_str(&mut b, &handle);
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_CLOSE, &b), &mut vfs, 1_700_000_007, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    tx.clear();

    // 7. STAT & LSTAT
    for (req_id, pkt_ty) in [(8u32, SSH_FXP_STAT), (9u32, SSH_FXP_LSTAT)] {
        let mut b = req_id.to_be_bytes().to_vec();
        push_str(&mut b, b"/uploads/big.bin");
        sftp.feed_bytes(&sftp_pkt(pkt_ty, &b), &mut vfs, 1_700_000_008, &mut tx)
            .unwrap();
        let (ty, body, _) = parse_reply(&tx);
        assert_eq!(ty, SSH_FXP_ATTRS);
        let sz = u64::from_be_bytes(body[8..16].try_into().unwrap());
        let perms = read_u32_be(&body, 24);
        assert_eq!(sz, 32_768);
        assert_eq!(perms & 0o7777, 0o600);
        tx.clear();
    }

    // 8. OPEN for READ and short-read loop (requesting 32 KiB each time, server caps at 2 KiB!)
    let mut b = 10u32.to_be_bytes().to_vec();
    push_str(&mut b, b"/uploads/big.bin");
    b.extend_from_slice(&SSH_FXF_READ.to_be_bytes());
    b.extend_from_slice(&0u32.to_be_bytes());
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_OPEN, &b), &mut vfs, 1_700_000_010, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_HANDLE);
    let rhandle = body[8..8 + read_u32_be(&body, 4) as usize].to_vec();
    tx.clear();

    let mut downloaded = Vec::new();
    let mut req_id = 11u32;
    let mut chunks_seen = 0usize;
    loop {
        let mut b = req_id.to_be_bytes().to_vec();
        req_id += 1;
        push_str(&mut b, &rhandle);
        b.extend_from_slice(&(downloaded.len() as u64).to_be_bytes());
        b.extend_from_slice(&32_768u32.to_be_bytes());
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_READ, &b), &mut vfs, 1_700_000_011, &mut tx)
            .unwrap();
        let (ty, body, _) = parse_reply(&tx);
        tx.clear();
        if ty == SSH_FXP_DATA {
            let dlen = read_u32_be(&body, 4) as usize;
            assert!(dlen <= 2_048);
            downloaded.extend_from_slice(&body[8..8 + dlen]);
            chunks_seen += 1;
        } else if ty == SSH_FXP_STATUS {
            assert_eq!(read_u32_be(&body, 4), SSH_FX_EOF);
            break;
        } else {
            panic!("unexpected reply type {ty}");
        }
    }
    assert_eq!(chunks_seen, 16); // 32768 / 2048 = 16 bounded chunks
    assert_eq!(downloaded, big_payload);

    // Close read handle
    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, &rhandle);
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_CLOSE, &b), &mut vfs, 1_700_000_012, &mut tx)
        .unwrap();
    tx.clear();

    // 9. OPENDIR / + READDIR loop -> sees ".", "..", "tmp", "uploads"
    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, b"/");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_OPENDIR, &b), &mut vfs, 1_700_000_013, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_HANDLE);
    let dhandle = body[8..8 + read_u32_be(&body, 4) as usize].to_vec();
    tx.clear();

    let mut names = Vec::new();
    loop {
        let mut b = req_id.to_be_bytes().to_vec();
        req_id += 1;
        push_str(&mut b, &dhandle);
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_READDIR, &b), &mut vfs, 1_700_000_014, &mut tx)
            .unwrap();
        let (ty, body, _) = parse_reply(&tx);
        tx.clear();
        if ty == SSH_FXP_STATUS {
            assert_eq!(read_u32_be(&body, 4), SSH_FX_EOF);
            break;
        }
        assert_eq!(ty, SSH_FXP_NAME);
        let count = read_u32_be(&body, 4);
        let mut pos = 8;
        for _ in 0..count {
            let nlen = read_u32_be(&body, pos) as usize;
            pos += 4;
            names.push(String::from_utf8(body[pos..pos + nlen].to_vec()).unwrap());
            pos += nlen;
            let llen = read_u32_be(&body, pos) as usize;
            pos += 4 + llen + 32; // longname + FULL_ATTRS_LEN
        }
    }
    assert_eq!(names, vec![".", "..", "tmp", "uploads"]);

    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, &dhandle);
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_CLOSE, &b), &mut vfs, 1_700_000_015, &mut tx)
        .unwrap();
    tx.clear();

    // 10. RENAME, SETSTAT (truncate), REMOVE, RMDIR
    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, b"/uploads/big.bin");
    push_str(&mut b, b"/uploads/small.bin");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_RENAME, &b), &mut vfs, 1_700_000_016, &mut tx)
        .unwrap();
    let (_, body, _) = parse_reply(&tx);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    tx.clear();

    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, b"/uploads/small.bin");
    b.extend_from_slice(&SSH_FILEXFER_ATTR_SIZE.to_be_bytes());
    b.extend_from_slice(&128u64.to_be_bytes());
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_SETSTAT, &b), &mut vfs, 1_700_000_017, &mut tx)
        .unwrap();
    let (_, body, _) = parse_reply(&tx);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    assert_eq!(vfs.stat("/uploads/small.bin").unwrap().size, 128);
    tx.clear();

    // Write into /tmp/foo
    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, b"/tmp/foo");
    b.extend_from_slice(&(SSH_FXF_WRITE | SSH_FXF_CREAT | SSH_FXF_TRUNC).to_be_bytes());
    b.extend_from_slice(&0u32.to_be_bytes());
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_OPEN, &b), &mut vfs, 1_700_000_018, &mut tx)
        .unwrap();
    let (_, body, _) = parse_reply(&tx);
    let thandle = body[8..8 + read_u32_be(&body, 4) as usize].to_vec();
    tx.clear();

    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, &thandle);
    b.extend_from_slice(&0u64.to_be_bytes());
    push_str(&mut b, b"ephemeral-ram-data");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_WRITE, &b), &mut vfs, 1_700_000_019, &mut tx)
        .unwrap();
    tx.clear();

    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, &thandle);
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_CLOSE, &b), &mut vfs, 1_700_000_020, &mut tx)
        .unwrap();
    tx.clear();
    assert_eq!(vfs.http_stat("/tmp/foo").unwrap().size, 18);

    // EXTENDED -> OP_UNSUPPORTED
    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, b"posix-rename@openssh.com");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_EXTENDED, &b), &mut vfs, 1_700_000_021, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OP_UNSUPPORTED);
    tx.clear();

    // Path traversal via SFTP -> PERMISSION_DENIED
    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, b"../../etc/passwd");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_STAT, &b), &mut vfs, 1_700_000_022, &mut tx)
        .unwrap();
    let (ty, body, _) = parse_reply(&tx);
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_PERMISSION_DENIED);
    tx.clear();

    // REMOVE & RMDIR
    let mut b = req_id.to_be_bytes().to_vec();
    req_id += 1;
    push_str(&mut b, b"/uploads/small.bin");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_REMOVE, &b), &mut vfs, 1_700_000_023, &mut tx)
        .unwrap();
    let (_, body, _) = parse_reply(&tx);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    tx.clear();

    let mut b = req_id.to_be_bytes().to_vec();
    push_str(&mut b, b"/uploads");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_RMDIR, &b), &mut vfs, 1_700_000_024, &mut tx)
        .unwrap();
    let (_, body, _) = parse_reply(&tx);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    assert_eq!(vfs.stat("/uploads"), Err(FsError::NotFound));
}

#[test]
fn sftp_session_abort_mid_write_preserves_committed_rram_and_slice_sink_works() {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    let mut vfs = BaoVfs::mount_default(region).unwrap();

    vfs.rram_mut()
        .write_file_atomic("/keep.txt", b"original-v1", 0o644, 1)
        .unwrap();

    let mut sftp = SftpSession::new();
    let mut sink_buf = [0u8; 256];
    let mut sink = SliceTxSink::new(&mut sink_buf);

    sftp.feed_bytes(&sftp_pkt(SSH_FXP_INIT, &3u32.to_be_bytes()), &mut vfs, 2, &mut sink)
        .unwrap();
    assert_eq!(sink.len(), 9);
    sink.clear();

    // Open /keep.txt for truncate + write, stream some bytes, then disconnect (abort_all)!
    let mut b = 1u32.to_be_bytes().to_vec();
    push_str(&mut b, b"/keep.txt");
    b.extend_from_slice(&(SSH_FXF_WRITE | SSH_FXF_CREAT | SSH_FXF_TRUNC).to_be_bytes());
    b.extend_from_slice(&0u32.to_be_bytes());
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_OPEN, &b), &mut vfs, 3, &mut sink)
        .unwrap();
    let (_, body, _) = parse_reply(sink.written());
    let handle = body[8..8 + read_u32_be(&body, 4) as usize].to_vec();
    sink.clear();

    let mut w = 2u32.to_be_bytes().to_vec();
    push_str(&mut w, &handle);
    w.extend_from_slice(&0u64.to_be_bytes());
    push_str(&mut w, &pattern_bytes(4_096, 55));
    let wpkt = sftp_pkt(SSH_FXP_WRITE, &w);
    // Feed ONLY half of the write packet before client drops connection!
    sftp.feed_bytes(&wpkt[..2_000], &mut vfs, 4, &mut sink)
        .unwrap();

    // Client disconnected -> abort_all!
    sftp.abort_all(&mut vfs);
    assert_eq!(sftp.open_handle_count(), 0);
    assert_eq!(vfs.rram().open_handle_count(), 0);
    assert_eq!(
        vfs.rram().read_file_to_vec("/keep.txt").unwrap(),
        b"original-v1"
    );

    // Invalid handle write drains cleanly without breaking session framing
    let mut bad_w = 3u32.to_be_bytes().to_vec();
    push_str(&mut bad_w, b"BAD!");
    bad_w.extend_from_slice(&0u64.to_be_bytes());
    push_str(&mut bad_w, &[0xCC; 1_000]);
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_WRITE, &bad_w), &mut vfs, 5, &mut sink)
        .unwrap();
    let (ty, body, _) = parse_reply(sink.written());
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 0), 3);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_FAILURE);
    sink.clear();

    // Session is still 100% in sync!
    let mut st = 4u32.to_be_bytes().to_vec();
    push_str(&mut st, b"/missing");
    sftp.feed_bytes(&sftp_pkt(SSH_FXP_STAT, &st), &mut vfs, 6, &mut sink)
        .unwrap();
    let (ty, body, _) = parse_reply(sink.written());
    assert_eq!(ty, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body, 0), 4);
    assert_eq!(read_u32_be(&body, 4), SSH_FX_NO_SUCH_FILE);
}

// =============================================================================
// 7. Real OpenSSH `/usr/bin/sftp -D` Interoperability Test
// =============================================================================

#[test]
fn real_openssh_sftp_client_interop() {
    if !std::path::Path::new("/usr/bin/sftp").exists() {
        return;
    }

    // Locate compiled `sftp_stdio` example binary built alongside tests.
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let build_status = Command::new(env!("CARGO"))
        .args(["build", "--offline", "--example", "sftp_stdio"])
        .current_dir(&manifest_dir)
        .status()
        .expect("build sftp_stdio example");
    assert!(build_status.success(), "building sftp_stdio example failed");

    let server_bin = manifest_dir.join("target/debug/examples/sftp_stdio");
    assert!(server_bin.exists(), "sftp_stdio binary missing");

    let work_dir = std::env::temp_dir().join(format!("bao-sftp-interop-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work_dir);
    std::fs::create_dir_all(&work_dir).unwrap();

    let rram_img = work_dir.join("rram.img");
    let src_big = work_dir.join("src_big.bin");
    let dst_big = work_dir.join("dst_big.bin");
    let src_tmp = work_dir.join("src_tmp.dat");
    let dst_tmp = work_dir.join("dst_tmp.dat");
    let dst_persisted = work_dir.join("dst_persisted.bin");

    // 40 KiB file -> forces multiple default 32 KiB OpenSSH SSH_FXP_WRITE packets (NO -B flag)!
    let big_data = pattern_bytes(40_960, 0x73);
    let tmp_data = pattern_bytes(10_000, 0x29);
    std::fs::write(&src_big, &big_data).unwrap();
    std::fs::write(&src_tmp, &tmp_data).unwrap();

    // Session 1: upload to RRAM + /tmp, rename, chmod, ls -la, download back
    let batch1 = format!(
        "pwd\nls -la\nmkdir /web\nput {} /web/big.bin\nls -la /web\nget /web/big.bin {}\nrename /web/big.bin /web/renamed.bin\nchmod 600 /web/renamed.bin\ncd /tmp\nput {} /tmp/scratch.dat\nget /tmp/scratch.dat {}\nrm /tmp/scratch.dat\nquit\n",
        src_big.display(),
        dst_big.display(),
        src_tmp.display(),
        dst_tmp.display(),
    );

    let mut child = Command::new("/usr/bin/sftp")
        .args(["-b", "-", "-D", server_bin.to_str().unwrap()])
        .env("BAO_SFTP_RRAM_IMAGE", &rram_img)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn /usr/bin/sftp");
    {
        use std::io::Write;
        child
            .stdin
            .as_mut()
            .unwrap()
            .write_all(batch1.as_bytes())
            .unwrap();
    }
    let out1 = child.wait_with_output().unwrap();
    assert!(
        out1.status.success(),
        "OpenSSH sftp session 1 failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out1.stdout),
        String::from_utf8_lossy(&out1.stderr)
    );
    assert_eq!(std::fs::read(&dst_big).unwrap(), big_data);
    assert_eq!(std::fs::read(&dst_tmp).unwrap(), tmp_data);

    // Session 2: reboot simulated Baochip (remount persisted RRAM image; /tmp is freshly empty!)
    let batch2 = format!(
        "ls -la /web\nget /web/renamed.bin {}\nls -la /tmp\nquit\n",
        dst_persisted.display(),
    );
    let mut child2 = Command::new("/usr/bin/sftp")
        .args(["-b", "-", "-D", server_bin.to_str().unwrap()])
        .env("BAO_SFTP_RRAM_IMAGE", &rram_img)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn /usr/bin/sftp session 2");
    {
        use std::io::Write;
        child2
            .stdin
            .as_mut()
            .unwrap()
            .write_all(batch2.as_bytes())
            .unwrap();
    }
    let out2 = child2.wait_with_output().unwrap();
    assert!(
        out2.status.success(),
        "OpenSSH sftp session 2 failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out2.stdout),
        String::from_utf8_lossy(&out2.stderr)
    );
    assert_eq!(std::fs::read(&dst_persisted).unwrap(), big_data);

    let _ = std::fs::remove_dir_all(&work_dir);
}

// =============================================================================
// 8. Corruption Fallback, Capacity Limits, Concurrent Writers & SFTP Torture
// =============================================================================

#[test]
fn rram_corrupt_slot_falls_back_to_prior_valid_slot() {
    let mut fs = make_sim_fs();
    // seq 1 -> Slot A
    fs.write_file_atomic("/a.txt", b"slot-a-data", 0o644, 1)
        .unwrap();
    // seq 2 -> Slot B
    fs.write_file_atomic("/b.txt", b"slot-b-data", 0o644, 2)
        .unwrap();

    let mut sim = fs.into_storage().into_backend();
    // Corrupt 1 bit inside Slot B body!
    let slot_b_abs = (RRAM_FS_BASE - sim.base_addr()) as usize + bao_sftp::RRAM_SLOT_B_OFFSET;
    sim.as_mut_slice()[slot_b_abs + 100] ^= 0x80;

    let recovered = remount_sim_fs(sim.clone());
    assert_eq!(recovered.seq(), 1);
    assert_eq!(
        recovered.read_file_to_vec("/a.txt").unwrap(),
        b"slot-a-data"
    );
    assert_eq!(recovered.stat("/b.txt"), Err(FsError::NotFound));

    // Corrupt Slot A too -> remounts cleanly as blank FS (no panic!)
    let slot_a_abs = (RRAM_FS_BASE - sim.base_addr()) as usize + bao_sftp::RRAM_SLOT_A_OFFSET;
    sim.as_mut_slice()[slot_a_abs + 16] ^= 0x01; // flip CRC bit
    let blank = remount_sim_fs(sim);
    assert_eq!(blank.seq(), 0);
    assert_eq!(blank.inode_count(), 0);
}

#[test]
fn rram_max_136kib_file_64_inodes_and_concurrent_writers() {
    // 1. Single max-size 136 KiB file
    let mut fs = make_sim_fs();
    let max_data = pattern_bytes(bao_sftp::RRAM_MAX_FILE_SIZE, 0x5A);
    fs.write_file_atomic("/full.bin", &max_data, 0o644, 1)
        .unwrap();
    assert_eq!(fs.free_blocks(), 0);
    assert_eq!(fs.read_file_to_vec("/full.bin").unwrap(), max_data);

    // Writing 1 more byte fails cleanly with NoSpace while /full.bin stays intact
    assert_eq!(
        fs.write_file_atomic("/extra.bin", b"x", 0o644, 2),
        Err(FsError::NoSpace)
    );
    assert_eq!(fs.read_file_to_vec("/full.bin").unwrap(), max_data);

    // Remove frees all 272 blocks!
    fs.remove("/full.bin").unwrap();
    assert_eq!(fs.free_blocks(), RRAM_BLOCK_COUNT);

    // 2. Concurrent writes to two different files never collide on blocks
    let h1 = fs
        .open("/c1.bin", OpenFlags::write_create_truncate(), 0o644, 10)
        .unwrap();
    let h2 = fs
        .open("/c2.bin", OpenFlags::write_create_truncate(), 0o644, 10)
        .unwrap();
    let d1 = pattern_bytes(3_000, 0x11);
    let d2 = pattern_bytes(3_000, 0x22);
    for off in (0..3_000).step_by(300) {
        fs.write_handle(h1, off as u64, &d1[off..off + 300], 11)
            .unwrap();
        fs.write_handle(h2, off as u64, &d2[off..off + 300], 11)
            .unwrap();
    }
    fs.close(h1, 12).unwrap();
    fs.close(h2, 12).unwrap();
    assert_eq!(fs.read_file_to_vec("/c1.bin").unwrap(), d1);
    assert_eq!(fs.read_file_to_vec("/c2.bin").unwrap(), d2);

    // 3. 64-inode limit
    let mut fs64 = make_sim_fs();
    for i in 0..bao_sftp::RRAM_MAX_INODES {
        fs64.write_file_atomic(&format!("/f{i:02}"), b"", 0o644, i as u32)
            .unwrap();
    }
    assert_eq!(fs64.inode_count(), bao_sftp::RRAM_MAX_INODES);
    assert_eq!(
        fs64.write_file_atomic("/overflow", b"", 0o644, 99),
        Err(FsError::TooManyInodes)
    );
    assert_eq!(
        fs64.mkdir("/overflow_dir", 0o755, 99),
        Err(FsError::TooManyInodes)
    );
}

#[test]
fn sftp_one_byte_torture_nospace_drain_and_readdir_pagination() {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    let mut vfs = BaoVfs::mount(region, 4_096).unwrap(); // 4 KiB /tmp cap
    let mut sftp = SftpSession::new();
    let mut tx = Vec::new();

    // Seed 20 files in /tmp to test READDIR pagination (> READDIR_BATCH_SIZE=8)
    for i in 0..20 {
        vfs.ram_mut()
            .write_file(&format!("/item_{i:02}.txt"), b"hi", 0o644, 1)
            .unwrap();
    }

    // Coalesce INIT + OPEN(/tmp/oversize.bin) + 12 KiB WRITE (exceeds 4 KiB /tmp cap!) + CLOSE + OPENDIR(/tmp)
    // and feed 1 BYTE AT A TIME!
    let mut stream = Vec::new();
    stream.extend_from_slice(&sftp_pkt(SSH_FXP_INIT, &3u32.to_be_bytes()));

    let mut b = 1u32.to_be_bytes().to_vec();
    push_str(&mut b, b"/tmp/oversize.bin");
    b.extend_from_slice(&(SSH_FXF_WRITE | SSH_FXF_CREAT | SSH_FXF_TRUNC).to_be_bytes());
    b.extend_from_slice(&0u32.to_be_bytes());
    stream.extend_from_slice(&sftp_pkt(SSH_FXP_OPEN, &b));

    for byte in &stream {
        sftp.feed_bytes(&[*byte], &mut vfs, 10, &mut tx).unwrap();
    }
    let (ty0, _, u0) = parse_reply(&tx);
    assert_eq!(ty0, SSH_FXP_VERSION);
    let (ty1, body1, u1) = parse_reply(&tx[u0..]);
    assert_eq!(ty1, SSH_FXP_HANDLE);
    assert_eq!(u0 + u1, tx.len());
    let h = body1[8..8 + read_u32_be(&body1, 4) as usize].to_vec();
    tx.clear();

    // Send 12 KiB WRITE into 4 KiB-capped /tmp -> must fail cleanly AND stay synchronized!
    let mut w = 2u32.to_be_bytes().to_vec();
    push_str(&mut w, &h);
    w.extend_from_slice(&0u64.to_be_bytes());
    push_str(&mut w, &vec![0xAA; 12_288]);
    let mut burst = sftp_pkt(SSH_FXP_WRITE, &w);

    let mut c = 3u32.to_be_bytes().to_vec();
    push_str(&mut c, &h);
    burst.extend_from_slice(&sftp_pkt(SSH_FXP_CLOSE, &c));

    let mut od = 4u32.to_be_bytes().to_vec();
    push_str(&mut od, b"/tmp");
    burst.extend_from_slice(&sftp_pkt(SSH_FXP_OPENDIR, &od));

    // Feed 1 byte at a time!
    for byte in &burst {
        sftp.feed_bytes(&[*byte], &mut vfs, 11, &mut tx).unwrap();
    }
    let (ty_w, body_w, uw) = parse_reply(&tx);
    assert_eq!(ty_w, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body_w, 0), 2);
    assert_eq!(read_u32_be(&body_w, 4), SSH_FX_FAILURE); // NoSpace!

    let (ty_c, body_c, uc) = parse_reply(&tx[uw..]);
    assert_eq!(ty_c, SSH_FXP_STATUS);
    assert_eq!(read_u32_be(&body_c, 0), 3);
    assert_eq!(read_u32_be(&body_c, 4), SSH_FX_OK);

    let (ty_od, body_od, uod) = parse_reply(&tx[uw + uc..]);
    assert_eq!(ty_od, SSH_FXP_HANDLE);
    assert_eq!(uw + uc + uod, tx.len());
    let dh = body_od[8..8 + read_u32_be(&body_od, 4) as usize].to_vec();
    tx.clear();

    // Paginate READDIR on /tmp (20 items + oversize.bin + "." + ".." = 23 entries -> 3 batches + EOF)
    let mut total_entries = 0usize;
    let mut batches = 0usize;
    let mut req_id = 5u32;
    loop {
        let mut rd = req_id.to_be_bytes().to_vec();
        req_id += 1;
        push_str(&mut rd, &dh);
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_READDIR, &rd), &mut vfs, 12, &mut tx)
            .unwrap();
        let (ty, body, _) = parse_reply(&tx);
        tx.clear();
        if ty == SSH_FXP_STATUS {
            assert_eq!(read_u32_be(&body, 4), SSH_FX_EOF);
            break;
        }
        assert_eq!(ty, SSH_FXP_NAME);
        total_entries += read_u32_be(&body, 4) as usize;
        batches += 1;
    }
    assert_eq!(batches, 3); // ceil(23 / 8) = 3
    assert_eq!(total_entries, 23);
    assert!(vfs.ram().used_bytes() <= 4_096);
}

#[test]
fn report_footprint_sizes() {
    // Sanity bounds on struct sizes so stack footprint stays tiny on RV32!
    let sftp_sz = core::mem::size_of::<SftpSession>();
    let ram_sz = core::mem::size_of::<BaoRamFs>();
    let rram_sz = core::mem::size_of::<BaoRramFs<SimFsRegion>>();
    assert!(sftp_sz <= 2_048, "SftpSession stack size too big: {sftp_sz}");
    assert!(ram_sz <= 512, "BaoRamFs stack size too big: {ram_sz}");
    assert!(rram_sz <= 1_024, "BaoRramFs stack size too big: {rram_sz}");
}

// =============================================================================
// 9. Helium #124 Regression Suite (CRIT-1, HIGH-1..3, MED-1..4, LOW-1..5)
// =============================================================================

#[test]
fn crit1_sparse_extend_nospace_and_io_rollback_zero_corruption() {
    // Part A: NoSpace during sparse extend (including inherited partial-tail CoW block!)
    let mut fs = make_sim_fs();
    // 270 blocks for filler + 1 block (100 B) for target = 271 blocks used -> 1 free block left.
    let filler = pattern_bytes(270 * bao_sftp::RRAM_BLOCK_SIZE, 0x31);
    let target_orig = pattern_bytes(100, 0x77);
    fs.write_file_atomic("/filler.bin", &filler, 0o644, 1)
        .unwrap();
    fs.write_file_atomic("/target.bin", &target_orig, 0o644, 2)
        .unwrap();
    assert_eq!(fs.free_blocks(), 1);

    let h = fs
        .open(
            "/target.bin",
            OpenFlags {
                read: true,
                write: true,
                ..OpenFlags::default()
            },
            0,
            3,
        )
        .unwrap();

    // Extending 100 -> 1024 requires CoW of inherited tail block (1) + 1 new block (1) = 2 > 1 free!
    assert_eq!(
        fs.fsetstat(
            h,
            SetAttr {
                size: Some(1_024),
                ..SetAttr::default()
            }
        ),
        Err(FsError::NoSpace)
    );
    assert_eq!(fs.free_blocks(), 1);
    assert_eq!(fs.fstat(h).unwrap().size, 100);

    // Sparse write_handle also hits NoSpace cleanly without corrupting staged_blocks.
    assert_eq!(fs.write_handle(h, 1_500, b"Z", 4), Err(FsError::NoSpace));
    assert_eq!(fs.free_blocks(), 1);
    assert_eq!(fs.fstat(h).unwrap().size, 100);

    // Close + another mutation + remount must succeed with 0 corruption and 100% prior data!
    fs.close(h, 5).unwrap();
    fs.write_file_atomic("/last.bin", &[0x55; 512], 0o644, 6)
        .unwrap();
    assert_eq!(fs.free_blocks(), 0);

    let fs_remount = remount_sim_fs(fs.into_storage().into_backend());
    assert_eq!(fs_remount.free_blocks(), 0);
    assert_eq!(fs_remount.read_file_to_vec("/filler.bin").unwrap(), filler);
    assert_eq!(
        fs_remount.read_file_to_vec("/target.bin").unwrap(),
        target_orig
    );
    assert_eq!(
        fs_remount.read_file_to_vec("/last.bin").unwrap(),
        vec![0x55; 512]
    );

    // Part B: Mid-extend Io fault rolls back staged blocks & reservations cleanly!
    // Pre-fill data blocks with 0xAA (simulating previously used blocks) so zero-fill writes
    // actually commit physical RRAM words and trigger `fail_after_bytes`.
    let mut dirty_sim = SimRram::new_bao1x_vault();
    let data_start = (RRAM_FS_BASE - dirty_sim.base_addr()) as usize + bao_sftp::RRAM_DATA_OFFSET;
    let data_len = RRAM_BLOCK_COUNT * bao_sftp::RRAM_BLOCK_SIZE;
    dirty_sim.as_mut_slice()[data_start..data_start + data_len].fill(0xAA);
    let mut fs2 = remount_sim_fs(dirty_sim);
    fs2.write_file_atomic("/target.bin", &target_orig, 0o644, 10)
        .unwrap();
    let free_before = fs2.free_blocks();

    let h2 = fs2
        .open(
            "/target.bin",
            OpenFlags {
                read: true,
                write: true,
                ..OpenFlags::default()
            },
            0,
            11,
        )
        .unwrap();

    // Fail after 768 bytes written: block 0 CoW (512 B) succeeds, block 1 (512 B) fails with Io!
    fs2.storage_mut().backend_mut().fail_after_bytes = Some(768);
    assert_eq!(
        fs2.fsetstat(
            h2,
            SetAttr {
                size: Some(2_500),
                ..SetAttr::default()
            }
        ),
        Err(FsError::Io)
    );
    // Clear fault injection and verify complete rollback!
    fs2.storage_mut().backend_mut().fail_after_bytes = None;
    assert_eq!(fs2.free_blocks(), free_before);
    assert_eq!(fs2.fstat(h2).unwrap().size, 100);

    // Also test sparse write_handle hitting Io mid-extend!
    fs2.storage_mut().backend_mut().fail_after_bytes = Some(128);
    assert_eq!(
        fs2.write_handle(h2, 2_000, b"boom", 12),
        Err(FsError::Io)
    );
    fs2.storage_mut().backend_mut().fail_after_bytes = None;
    assert_eq!(fs2.free_blocks(), free_before);
    assert_eq!(fs2.fstat(h2).unwrap().size, 100);

    // Close + another mutation + remount -> ZERO corruption and 100% prior data survival!
    fs2.close(h2, 13).unwrap();
    fs2.write_file_atomic("/healthy.txt", b"still-valid", 0o644, 14)
        .unwrap();

    let fs2_remount = remount_sim_fs(fs2.into_storage().into_backend());
    assert_eq!(
        fs2_remount.read_file_to_vec("/target.bin").unwrap(),
        target_orig
    );
    assert_eq!(
        fs2_remount.read_file_to_vec("/healthy.txt").unwrap(),
        b"still-valid"
    );
    assert_eq!(fs2_remount.free_blocks(), free_before - 1);
}

#[test]
fn high1_zero_alloc_sort_and_fallible_handles() {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    let mut vfs = BaoVfs::mount_default(region).unwrap();

    // Create entries in reverse order on both RRAM and RAM to exercise insertion sort.
    let names = ["z.txt", "a.txt", "m.txt", "b.txt", "y.txt", "c.txt"];
    for (i, n) in names.iter().enumerate() {
        let p = format!("/{n}");
        let h = vfs
            .open(&p, OpenFlags::write_create_truncate(), 0o644, i as u32 + 1)
            .unwrap();
        vfs.write_handle(h, 0, n.as_bytes(), i as u32 + 1).unwrap();
        vfs.close(h, i as u32 + 1).unwrap();

        let tp = format!("/tmp/{n}");
        let th = vfs
            .open(&tp, OpenFlags::write_create_truncate(), 0o644, i as u32 + 1)
            .unwrap();
        vfs.write_handle(th, 0, n.as_bytes(), i as u32 + 1).unwrap();
        vfs.fsetstat(
            th,
            SetAttr {
                mode: Some(0o640),
                ..SetAttr::default()
            },
        )
        .unwrap();
        vfs.close(th, i as u32 + 1).unwrap();
    }

    let root_names: Vec<String> = vfs
        .readdir("/")
        .unwrap()
        .into_iter()
        .map(|e| e.name)
        .collect();
    assert_eq!(
        root_names,
        vec!["a.txt", "b.txt", "c.txt", "m.txt", "tmp", "y.txt", "z.txt"]
    );

    let tmp_names: Vec<String> = vfs
        .readdir("/tmp")
        .unwrap()
        .into_iter()
        .map(|e| e.name)
        .collect();
    assert_eq!(
        tmp_names,
        vec!["a.txt", "b.txt", "c.txt", "m.txt", "y.txt", "z.txt"]
    );
}

#[test]
fn high2_pipelined_64x_read_backpressure_and_readdir_txfull() {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    let mut vfs = BaoVfs::mount_default(region).unwrap();

    // 128 KiB file in RRAM -> 64 × 2,048 B full SSH_FXP_DATA replies!
    let payload = pattern_bytes(64 * 2_048, 0xA5);
    vfs.rram_mut()
        .write_file_atomic("/stream128k.bin", &payload, 0o644, 1)
        .unwrap();

    let mut sftp = SftpSession::new();
    let mut sink_buf = [0u8; 2_100]; // Fits ONE 2,061 B SSH_FXP_DATA reply, never two!
    let mut sink = SliceTxSink::new(&mut sink_buf);

    // INIT
    let used = sftp
        .feed_bytes(&sftp_pkt(SSH_FXP_INIT, &3u32.to_be_bytes()), &mut vfs, 2, &mut sink)
        .unwrap();
    assert_eq!(used, 9);
    sink.clear();

    // OPEN /stream128k.bin
    let mut ob = 1u32.to_be_bytes().to_vec();
    push_str(&mut ob, b"/stream128k.bin");
    ob.extend_from_slice(&SSH_FXF_READ.to_be_bytes());
    ob.extend_from_slice(&0u32.to_be_bytes());
    let opkt = sftp_pkt(SSH_FXP_OPEN, &ob);
    assert_eq!(sftp.feed_bytes(&opkt, &mut vfs, 3, &mut sink).unwrap(), opkt.len());
    let (ty, body, rlen) = parse_reply(sink.written());
    assert_eq!(ty, SSH_FXP_HANDLE);
    assert_eq!(rlen, sink.len());
    let handle = body[8..8 + read_u32_be(&body, 4) as usize].to_vec();
    sink.clear();

    // Build 64× pipelined SSH_FXP_READ packets in one contiguous burst!
    let mut burst = Vec::new();
    let mut pkt_size = 0usize;
    for i in 0..64u32 {
        let mut rb = (100 + i).to_be_bytes().to_vec();
        push_str(&mut rb, &handle);
        rb.extend_from_slice(&((i as u64) * 2_048).to_be_bytes());
        rb.extend_from_slice(&2_048u32.to_be_bytes());
        let pkt = sftp_pkt(SSH_FXP_READ, &rb);
        pkt_size = pkt.len();
        burst.extend_from_slice(&pkt);
    }

    // Drain iteratively through the 2,100 B SliceTxSink!
    let mut offset = 0usize;
    let mut collected = Vec::with_capacity(payload.len());
    let mut iterations = 0usize;
    while offset < burst.len() {
        let consumed = sftp
            .feed_bytes(&burst[offset..], &mut vfs, 4, &mut sink)
            .unwrap();
        assert_eq!(
            consumed, pkt_size,
            "must consume exactly 1 READ packet per 2,100 B sink fill"
        );
        // Calling again WITHOUT draining sink must return Err(TxFull) with 0 torn bytes!
        let written_before = sink.len();
        if offset + consumed < burst.len() {
            assert_eq!(
                sftp.feed_bytes(&burst[offset + consumed..], &mut vfs, 4, &mut sink),
                Err(SftpError::TxFull)
            );
            assert_eq!(sink.len(), written_before, "zero torn bytes on TxFull");
        }

        let (ty, body, used_reply) = parse_reply(sink.written());
        assert_eq!(used_reply, sink.len(), "exact packet boundary, zero torn bytes");
        assert_eq!(ty, SSH_FXP_DATA);
        assert_eq!(read_u32_be(&body, 0), 100 + iterations as u32);
        let dlen = read_u32_be(&body, 4) as usize;
        assert_eq!(dlen, 2_048);
        collected.extend_from_slice(&body[8..8 + dlen]);
        sink.clear();

        offset += consumed;
        iterations += 1;
    }
    assert_eq!(iterations, 64);
    assert_eq!(collected, payload);

    // Close read handle
    let mut cb = 200u32.to_be_bytes().to_vec();
    push_str(&mut cb, &handle);
    let cpkt = sftp_pkt(SSH_FXP_CLOSE, &cb);
    assert_eq!(sftp.feed_bytes(&cpkt, &mut vfs, 5, &mut sink).unwrap(), cpkt.len());
    sink.clear();

    // Verify READDIR does NOT advance cursor on TxFull and emits 0 torn bytes!
    for i in 0..10 {
        vfs.ram_mut()
            .write_file(&format!("/f{i:02}.txt"), b"x", 0o644, 5)
            .unwrap();
    }
    let mut od = 201u32.to_be_bytes().to_vec();
    push_str(&mut od, b"/tmp");
    let odpkt = sftp_pkt(SSH_FXP_OPENDIR, &od);
    assert_eq!(sftp.feed_bytes(&odpkt, &mut vfs, 6, &mut sink).unwrap(), odpkt.len());
    let (_, body, _) = parse_reply(sink.written());
    let dhandle = body[8..8 + read_u32_be(&body, 4) as usize].to_vec();
    sink.clear();

    let mut rd = 202u32.to_be_bytes().to_vec();
    push_str(&mut rd, &dhandle);
    let rdpkt = sftp_pkt(SSH_FXP_READDIR, &rd);

    // Tiny 32 B sink -> cannot hold 8-entry SSH_FXP_NAME batch!
    let mut tiny_buf = [0u8; 32];
    let mut tiny_sink = SliceTxSink::new(&mut tiny_buf);
    assert_eq!(
        sftp.feed_bytes(&rdpkt, &mut vfs, 7, &mut tiny_sink),
        Err(SftpError::TxFull)
    );
    assert_eq!(tiny_sink.len(), 0, "zero torn bytes on READDIR TxFull");

    // Retry with 2,100 B sink -> ALL 12 entries (., .., f00..f09) must be delivered (0 dropped)!
    let mut all_names = Vec::new();
    let mut req_id = 203u32;
    loop {
        let mut rdb = req_id.to_be_bytes().to_vec();
        req_id += 1;
        push_str(&mut rdb, &dhandle);
        let p = sftp_pkt(SSH_FXP_READDIR, &rdb);
        assert_eq!(sftp.feed_bytes(&p, &mut vfs, 8, &mut sink).unwrap(), p.len());
        let (ty, body, used_reply) = parse_reply(sink.written());
        assert_eq!(used_reply, sink.len());
        sink.clear();
        if ty == SSH_FXP_STATUS {
            assert_eq!(read_u32_be(&body, 4), SSH_FX_EOF);
            break;
        }
        assert_eq!(ty, SSH_FXP_NAME);
        let count = read_u32_be(&body, 4);
        let mut pos = 8;
        for _ in 0..count {
            let nlen = read_u32_be(&body, pos) as usize;
            pos += 4;
            all_names.push(String::from_utf8(body[pos..pos + nlen].to_vec()).unwrap());
            pos += nlen;
            let llen = read_u32_be(&body, pos) as usize;
            pos += 4 + llen + 32;
        }
    }
    assert_eq!(all_names.len(), 12);
    assert_eq!(all_names[0], ".");
    assert_eq!(all_names[1], "..");
    assert_eq!(all_names[2], "f00.txt");
    assert_eq!(all_names[11], "f09.txt");
}

#[test]
fn high3_ram_fs_64kib_one_byte_chunks_linear_crc32() {
    let mut ram = BaoRamFs::new_default();
    let payload = pattern_bytes(64 * 1024, 0x42);

    let start = std::time::Instant::now();
    let h = ram
        .open("/onebyte.bin", OpenFlags::write_create_truncate(), 0o644, 1)
        .unwrap();
    for (i, byte) in payload.iter().enumerate() {
        ram.write_handle(h, i as u64, &[*byte], 1).unwrap();
    }
    ram.close(h).unwrap();
    let elapsed = start.elapsed();

    assert!(
        elapsed.as_millis() < 2_000,
        "64 KiB 1-byte upload took {:?}, expected O(N) linear time",
        elapsed
    );
    let st = ram.stat("/onebyte.bin").unwrap();
    assert_eq!(st.size, 65_536);
    assert_eq!(st.crc32, crc32_ieee(&payload));

    // Random-offset overwrite sets crc_dirty and lazily recomputes exact CRC on stat().
    let h2 = ram
        .open(
            "/onebyte.bin",
            OpenFlags {
                read: true,
                write: true,
                ..OpenFlags::default()
            },
            0,
            2,
        )
        .unwrap();
    ram.write_handle(h2, 100, b"PATCHED!", 2).unwrap();
    ram.close(h2).unwrap();

    let mut expected = payload;
    expected[100..108].copy_from_slice(b"PATCHED!");
    assert_eq!(ram.stat("/onebyte.bin").unwrap().crc32, crc32_ieee(&expected));
}

#[test]
fn med1_ram_fs_capacity_enforced_with_64_one_byte_files() {
    let mut ram = BaoRamFs::new(1_024);
    for i in 0..64u8 {
        ram.write_file(&format!("/f{i:02}"), &[i], 0o644, i as u32)
            .unwrap();
        assert!(
            ram.used_capacity() <= 1_024,
            "capacity {} exceeded max_bytes 1024 at file {}",
            ram.used_capacity(),
            i
        );
    }
    assert_eq!(ram.inode_count(), 64);
    assert_eq!(ram.used_bytes(), 64);
    assert!(ram.used_capacity() <= 1_024);

    // Also test 4 concurrently open handles writing 1 byte each in a 1024 B cap!
    let mut ram2 = BaoRamFs::new(1_024);
    let mut handles = Vec::new();
    for i in 0..4u8 {
        let h = ram2
            .open(
                &format!("/c{i}"),
                OpenFlags::write_create_truncate(),
                0o644,
                1,
            )
            .unwrap();
        ram2.write_handle(h, 0, &[i], 1).unwrap();
        assert!(
            ram2.used_capacity() <= 1_024,
            "concurrent open capacity {} exceeded 1024",
            ram2.used_capacity()
        );
        handles.push(h);
    }
    for h in handles {
        ram2.close(h).unwrap();
    }
    assert_eq!(ram2.used_bytes(), 4);
    assert!(ram2.used_capacity() <= 1_024);
}

#[test]
fn med2_rram_corrupt_orphan_parent_dir_rejected_on_mount() {
    // Seed valid Slot A (seq 1) with "/good.txt".
    let mut fs = make_sim_fs();
    fs.write_file_atomic("/good.txt", b"valid-slot-a", 0o644, 1)
        .unwrap();
    assert_eq!(fs.seq(), 1);
    let base_sim = fs.into_storage().into_backend();

    let build_slot = |seq: u64, inodes: &[(&str, u8)]| -> Vec<u8> {
        let mut slot = vec![0u8; bao_sftp::RRAM_META_SLOT_SIZE];
        slot[0..4].copy_from_slice(&bao_sftp::RRAM_FS_MAGIC);
        slot[4..6].copy_from_slice(&bao_sftp::RRAM_FS_VERSION.to_le_bytes());
        slot[8..16].copy_from_slice(&seq.to_le_bytes());
        slot[20..22].copy_from_slice(&(RRAM_BLOCK_COUNT as u16).to_le_bytes());
        slot[22..24].copy_from_slice(&(bao_sftp::RRAM_MAX_INODES as u16).to_le_bytes());
        // Fill FAT with FAT_FREE
        for b in 0..RRAM_BLOCK_COUNT {
            let off = 32 + b * 2;
            slot[off..off + 2].copy_from_slice(&bao_sftp::FAT_FREE.to_le_bytes());
        }
        // Write inodes (offset = 32 + 272*2 = 576, stride = 84)
        let inode_base = 32 + RRAM_BLOCK_COUNT * 2;
        for (i, &(path, kind)) in inodes.iter().enumerate() {
            let off = inode_base + i * 84;
            slot[off..off + path.len()].copy_from_slice(path.as_bytes());
            slot[off + 64] = path.len() as u8;
            slot[off + 65] = kind;
            slot[off + 66..off + 68].copy_from_slice(&0o644u16.to_le_bytes());
            // size = 0, mtime = 0, first_block = FAT_EOF, data_crc32 = 0
            slot[off + 76..off + 78].copy_from_slice(&bao_sftp::FAT_EOF.to_le_bytes());
        }
        let crc = crc32_ieee(&slot);
        slot[16..20].copy_from_slice(&crc.to_le_bytes());
        slot
    };

    // Case 1: Slot B (seq 2) has an orphan file whose parent dir does NOT exist.
    let mut sim1 = base_sim.clone();
    let slot_b_abs = (RRAM_FS_BASE - sim1.base_addr()) as usize + bao_sftp::RRAM_SLOT_B_OFFSET;
    let bad_orphan = build_slot(2, &[("no_such_dir/orphan.txt", 1)]);
    sim1.as_mut_slice()[slot_b_abs..slot_b_abs + bao_sftp::RRAM_META_SLOT_SIZE]
        .copy_from_slice(&bad_orphan);
    let rec1 = remount_sim_fs(sim1);
    assert_eq!(rec1.seq(), 1, "orphan-parent Slot B must be rejected");
    assert_eq!(rec1.read_file_to_vec("/good.txt").unwrap(), b"valid-slot-a");

    // Case 2: Slot B (seq 2) has a child whose parent is KIND_FILE (not KIND_DIR).
    let mut sim2 = base_sim;
    let bad_file_parent = build_slot(2, &[("notadir", 1), ("notadir/child.txt", 1)]);
    sim2.as_mut_slice()[slot_b_abs..slot_b_abs + bao_sftp::RRAM_META_SLOT_SIZE]
        .copy_from_slice(&bad_file_parent);
    let rec2 = remount_sim_fs(sim2);
    assert_eq!(rec2.seq(), 1, "file-parent Slot B must be rejected");
    assert_eq!(rec2.read_file_to_vec("/good.txt").unwrap(), b"valid-slot-a");
}

#[test]
fn med3_sftp_session_poisoned_after_protocol_error() {
    let sim = SimRram::new_bao1x_vault();
    let region = SimFsRegion::new_user_data(sim);
    let mut vfs = BaoVfs::mount_default(region).unwrap();
    let mut sftp = SftpSession::new();
    let mut tx = Vec::new();

    // Feed a zero-length packet -> fatal Protocol error!
    assert_eq!(
        sftp.feed_bytes(&[0, 0, 0, 0, SSH_FXP_INIT], &mut vfs, 1, &mut tx),
        Err(SftpError::Protocol)
    );
    assert!(sftp.is_poisoned());
    assert!(tx.is_empty());

    // Subsequent valid SSH_FXP_INIT MUST still fail with Err(Protocol) and emit 0 bytes!
    assert_eq!(
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_INIT, &3u32.to_be_bytes()), &mut vfs, 2, &mut tx),
        Err(SftpError::Protocol)
    );
    assert!(!sftp.is_initialized());
    assert!(tx.is_empty());
}

#[test]
fn med4_and_low1_to_low5_regression_suite() {
    // --- LOW-1: No-op write open does ZERO RRAM writes on close() & sparse partial block skip ---
    {
        let mut fs = make_sim_fs();
        fs.write_file_atomic("/noop.bin", b"keep-me", 0o644, 10)
            .unwrap();
        let commits_before = fs.storage().backend().total_word_commits;
        let seq_before = fs.seq();

        let h = fs
            .open(
                "/noop.bin",
                OpenFlags {
                    read: true,
                    write: true,
                    ..OpenFlags::default()
                },
                0,
                11,
            )
            .unwrap();
        fs.close(h, 12).unwrap();
        assert_eq!(
            fs.storage().backend().total_word_commits,
            commits_before,
            "no-op write open must do zero RRAM writes on close()"
        );
        assert_eq!(fs.seq(), seq_before);

        // Sparse write at offset 600 on new file (with dirty 0xAA data blocks so zero-fill
        // actually commits RRAM words): block 1 is partial during extend and MUST NOT be flushed
        // twice (once for zeros, once for data).
        let mut dirty_sim = SimRram::new_bao1x_vault();
        let data_start =
            (RRAM_FS_BASE - dirty_sim.base_addr()) as usize + bao_sftp::RRAM_DATA_OFFSET;
        let data_len = RRAM_BLOCK_COUNT * bao_sftp::RRAM_BLOCK_SIZE;
        dirty_sim.as_mut_slice()[data_start..data_start + data_len].fill(0xAA);
        let mut fs_sparse = remount_sim_fs(dirty_sim);

        let h2 = fs_sparse
            .open("/sparse.bin", OpenFlags::write_create_truncate(), 0o644, 20)
            .unwrap();
        let commits_before_sparse = fs_sparse.storage().backend().total_word_commits;
        fs_sparse.write_handle(h2, 600, b"ABC", 21).unwrap();
        let commits_after_write = fs_sparse.storage().backend().total_word_commits;
        // Only block 0 (512 B = 16 × 32 B words) should have been flushed so far; block 1 stays cached!
        assert_eq!(commits_after_write - commits_before_sparse, 16);
        fs_sparse.close(h2, 22).unwrap();
        let data = fs_sparse.read_file_to_vec("/sparse.bin").unwrap();
        assert_eq!(data.len(), 603);
        assert!(data[..600].iter().all(|&b| b == 0));
        assert_eq!(&data[600..603], b"ABC");
    }

    // --- LOW-2: mkdir_rel checks has_open_write_for ---
    {
        let mut fs = make_sim_fs();
        let h = fs
            .open("/racy", OpenFlags::write_create_truncate(), 0o644, 1)
            .unwrap();
        assert_eq!(fs.mkdir("/racy", 0o755, 2), Err(FsError::PermissionDenied));
        fs.abort(h);
        fs.mkdir("/racy", 0o755, 3).unwrap();
    }

    // --- LOW-3: pre-INIT short SSH_FXP_WRITE -> Protocol; trailing != 0 -> SSH_FX_BAD_MESSAGE ---
    {
        let sim = SimRram::new_bao1x_vault();
        let region = SimFsRegion::new_user_data(sim);
        let mut vfs = BaoVfs::mount_default(region).unwrap();
        let mut tx = Vec::new();

        // Pre-INIT short WRITE (payload_len = 10 < 20) must immediately return Protocol!
        let mut sftp_uninit = SftpSession::new();
        let short_w = sftp_pkt(SSH_FXP_WRITE, &[0u8; 10]);
        assert_eq!(
            sftp_uninit.feed_bytes(&short_w, &mut vfs, 1, &mut tx),
            Err(SftpError::Protocol)
        );
        assert!(sftp_uninit.is_poisoned());

        // Post-INIT WRITE with trailing bytes must be rejected with SSH_FX_BAD_MESSAGE!
        let mut sftp = SftpSession::new();
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_INIT, &3u32.to_be_bytes()), &mut vfs, 1, &mut tx)
            .unwrap();
        tx.clear();

        let mut ob = 1u32.to_be_bytes().to_vec();
        push_str(&mut ob, b"/tmp/trail.bin");
        ob.extend_from_slice(&(SSH_FXF_WRITE | SSH_FXF_CREAT | SSH_FXF_TRUNC).to_be_bytes());
        ob.extend_from_slice(&0u32.to_be_bytes());
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_OPEN, &ob), &mut vfs, 2, &mut tx)
            .unwrap();
        let (_, body, _) = parse_reply(&tx);
        let handle = body[8..8 + read_u32_be(&body, 4) as usize].to_vec();
        tx.clear();

        let mut wb = 2u32.to_be_bytes().to_vec();
        push_str(&mut wb, &handle);
        wb.extend_from_slice(&0u64.to_be_bytes());
        push_str(&mut wb, b"ABCD");
        wb.extend_from_slice(b"EXTRA"); // 5 illegal trailing bytes!
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_WRITE, &wb), &mut vfs, 3, &mut tx)
            .unwrap();
        let (ty, body, _) = parse_reply(&tx);
        assert_eq!(ty, SSH_FXP_STATUS);
        assert_eq!(read_u32_be(&body, 0), 2);
        assert_eq!(read_u32_be(&body, 4), SSH_FX_BAD_MESSAGE);
        tx.clear();
        // Nothing written!
        assert_eq!(vfs.stat("/tmp/trail.bin").unwrap().size, 0);

        // Session still synchronized for next command!
        let mut cb = 3u32.to_be_bytes().to_vec();
        push_str(&mut cb, &handle);
        sftp.feed_bytes(&sftp_pkt(SSH_FXP_CLOSE, &cb), &mut vfs, 4, &mut tx)
            .unwrap();
        let (ty, body, _) = parse_reply(&tx);
        assert_eq!(ty, SSH_FXP_STATUS);
        assert_eq!(read_u32_be(&body, 4), SSH_FX_OK);
    }

    // --- MED-4 & LOW-4: BaoRamFs POSIX parity (0-len write, open-handle remove/rename, truncate requires write) ---
    {
        let mut ram = BaoRamFs::new(4_096);
        ram.write_file("/a.txt", b"hello", 0o644, 1).unwrap();

        // truncate without write -> PermissionDenied and data preserved (MED-4 + LOW-4)
        assert_eq!(
            ram.open(
                "/a.txt",
                OpenFlags {
                    read: true,
                    truncate: true,
                    ..OpenFlags::default()
                },
                0,
                2,
            ),
            Err(FsError::PermissionDenied)
        );
        assert_eq!(ram.stat("/a.txt").unwrap().size, 5);

        // 0-byte write at offset > len must NOT zero-extend!
        let h = ram
            .open(
                "/a.txt",
                OpenFlags {
                    read: true,
                    write: true,
                    ..OpenFlags::default()
                },
                0,
                3,
            )
            .unwrap();
        ram.write_handle(h, 100, &[], 4).unwrap();
        assert_eq!(ram.stat("/a.txt").unwrap().size, 5);

        // remove & rename blocked while handle is open!
        assert_eq!(ram.remove("/a.txt"), Err(FsError::PermissionDenied));
        assert_eq!(
            ram.rename("/a.txt", "/b.txt"),
            Err(FsError::PermissionDenied)
        );

        ram.close(h).unwrap();
        ram.rename("/a.txt", "/b.txt").unwrap();
        ram.remove("/b.txt").unwrap();
        assert_eq!(ram.used_bytes(), 0);
        assert_eq!(ram.used_capacity(), 0);
    }

    // --- LOW-5: BaoVfs::readdir("/") replaces any RRAM "tmp" entry with tmp_root_stat() ---
    {
        let mut rram = make_sim_fs();
        // Directly write a regular file named "/tmp" in RRAM!
        rram.write_file_atomic("/tmp", b"shadowed-rram-file", 0o600, 99)
            .unwrap();
        rram.write_file_atomic("/index.html", b"hi", 0o644, 100)
            .unwrap();
        let vfs = BaoVfs::new(rram, BaoRamFs::new_default());
        let entries = vfs.readdir("/").unwrap();
        assert_eq!(entries.len(), 2);
        assert_eq!(entries[0].name, "index.html");
        assert_eq!(entries[1].name, "tmp");
        assert_eq!(entries[1].stat.kind, FileKind::Directory);
        assert_eq!(entries[1].stat.size, 0);
        assert_eq!(entries[1].stat.mode, 0o755);
    }
}

#[test]
fn rram_noop_setstat_skips_rram_wear() {
    let mut fs = make_sim_fs();
    fs.write_file_atomic("/noop.txt", b"hello world", 0o644, 1_700_000_100)
        .unwrap();
    let seq_before = fs.seq();
    let commits_before = fs.storage().backend().total_word_commits;

    // 1. Empty SetAttr -> 0 RRAM commits
    fs.setstat("/noop.txt", SetAttr::default()).unwrap();
    assert_eq!(fs.seq(), seq_before);
    assert_eq!(fs.storage().backend().total_word_commits, commits_before);

    // 2. Identical mode, mtime, and size -> 0 RRAM commits
    fs.setstat(
        "/noop.txt",
        SetAttr {
            size: Some(11),
            mode: Some(0o644),
            mtime: Some(1_700_000_100),
        },
    )
    .unwrap();
    assert_eq!(fs.seq(), seq_before);
    assert_eq!(fs.storage().backend().total_word_commits, commits_before);

    // 3. Same mode with high file-type bits set (masked to POSIX_PERM_MASK) -> 0 RRAM commits
    fs.setstat(
        "/noop.txt",
        SetAttr {
            size: None,
            mode: Some(0o100644u32 as u16),
            mtime: Some(1_700_000_100),
        },
    )
    .unwrap();
    assert_eq!(fs.seq(), seq_before);
    assert_eq!(fs.storage().backend().total_word_commits, commits_before);

    // 4. Actual mode change DOES commit to RRAM
    fs.setstat(
        "/noop.txt",
        SetAttr {
            size: None,
            mode: Some(0o600),
            mtime: None,
        },
    )
    .unwrap();
    assert_eq!(fs.seq(), seq_before + 1);
    assert!(fs.storage().backend().total_word_commits > commits_before);
    assert_eq!(fs.stat("/noop.txt").unwrap().mode, 0o600);
}
