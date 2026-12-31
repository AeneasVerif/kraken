//! Host-only stdio SFTP v3 server harness for testing real OpenSSH `/usr/bin/sftp -D`
//! interoperability against `bao_sftp::SftpSession` + `BaoVfs<RramRegion<..., SimRram>>`.
//!
//! Usage:
//!   `sftp -D target/debug/examples/sftp_stdio`
//!   (Optional env `BAO_SFTP_RRAM_IMAGE=/path/to/file` persists the 148 KiB RRAM image across runs.)

use std::io::{Read, Write};
use std::time::{SystemTime, UNIX_EPOCH};

use bao_sftp::{BaoVfs, RRAM_FS_BASE, RRAM_FS_LEN, SftpSession};
use bao1x_rram_vault::{RramRegion, SimRram};

fn main() {
    let mut sim = SimRram::new_bao1x_vault();
    let img_path = std::env::var("BAO_SFTP_RRAM_IMAGE").ok();

    if let Some(ref p) = img_path
        && let Ok(bytes) = std::fs::read(p)
        && bytes.len() == RRAM_FS_LEN
    {
        let start = (RRAM_FS_BASE - sim.base_addr()) as usize;
        sim.as_mut_slice()[start..start + RRAM_FS_LEN].copy_from_slice(&bytes);
    }

    let region = RramRegion::<RRAM_FS_BASE, RRAM_FS_LEN, SimRram>::new_user_data(sim);
    let mut vfs = BaoVfs::mount_default(region).expect("mount BaoVfs");
    let mut session = SftpSession::new();

    let mut stdin = std::io::stdin().lock();
    let mut stdout = std::io::stdout().lock();
    let mut rx = [0u8; 512]; // Intentionally small read chunks to exercise streaming!
    let mut tx = Vec::with_capacity(4096);

    loop {
        match stdin.read(&mut rx) {
            Ok(0) => break,
            Ok(n) => {
                let now = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .map(|d| d.as_secs() as u32)
                    .unwrap_or(1_700_000_000);
                let mut off = 0usize;
                let mut fatal = false;
                while off < n {
                    tx.clear();
                    match session.feed_bytes(&rx[off..n], &mut vfs, now, &mut tx) {
                        Ok(used) => {
                            if !tx.is_empty() && stdout.write_all(&tx).is_err() {
                                fatal = true;
                                break;
                            }
                            let _ = stdout.flush();
                            if used == 0 {
                                fatal = true;
                                break;
                            }
                            off += used;
                        }
                        Err(_) => {
                            fatal = true;
                            break;
                        }
                    }
                }
                if fatal {
                    break;
                }
            }
            Err(_) => break,
        }
    }

    session.abort_all(&mut vfs);

    if let Some(ref p) = img_path {
        let sim = vfs.into_rram().into_storage().into_backend();
        let start = (RRAM_FS_BASE - sim.base_addr()) as usize;
        let _ = std::fs::write(p, &sim.as_slice()[start..start + RRAM_FS_LEN]);
    }
}
