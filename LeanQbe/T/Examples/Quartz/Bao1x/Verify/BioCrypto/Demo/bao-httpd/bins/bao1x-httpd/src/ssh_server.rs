#![forbid(unsafe_code)]
//! Routable bare-metal TCP Port-22 SSH-2 server (`BaoSshServer`) built on
//! [`bao_tcp_fast::FastTcpPool`] and [`ssh_slim::SshSession`].
//!
//! Co-resident with Port-443 HTTPS on `bao0` via `DemuxSshPort` (`demux.ssh_net()`):
//! - Fixed `SSH_MAX_CONNS = 4` TCP slots (`4 × 2,048 B` RX + `4 × 4,096 B` TX = `24 KiB` slabs).
//! - Lazily allocates each [`SshSession`] via fallible `Vec::try_reserve_exact(1)` on TCP
//!   `Established` (**0 bytes session heap when 0 SSH clients are connected**; cleanly RSTs
//!   the slot on OOM without panicking) and immediately drops + zeroizes it on close/timeout.
//! - Enforces Slowloris-proof `10 s` wall-clock pre-auth deadline and `15 s` post-auth idle /
//!   close-drain timeout, cancelling any in-flight `AsyncX25519` / `AsyncP256Sign` jobs on reset.

use alloc::vec::Vec;
use core::ops::{Deref, DerefMut};

use acme_min::FlashStorage;
use bao_sftp::{BaoVfs, SftpError, SftpSession, SliceTxSink};
use bao_tcp_fast::{
    BufferingHandler, ConfigError, FastTcpConfig, FastTcpCounters, FastTcpPool, FrameTx,
    HygieneConfig, MAX_FRAME_LEN, TcpState,
};
use bao_traits::{
    AsyncP256Sign, AsyncX25519, Mlkem768Encaps, NetDevice, NoMlkem768, NvError, SymCrypto,
};
use ssh_slim::{
    AuthorizedKey, SshCommandHandler, SshExecResult, SshPollStatus, SshSession,
};
use status_page::CachedStatusSnapshots;

use crate::{DEVICE_IP, DEVICE_MAC, DEVICE_PREFIX_LEN};

/// Default TCP listening port for SSH-2 (`22`).
pub const SSH_PORT: u16 = 22;
/// Maximum concurrent TCP Port-22 SSH connections (`4` slots).
pub const SSH_MAX_CONNS: usize = 4;
/// Per-slot TCP RX ring buffer size (`2,048 B`; `4 × 2,048 = 8 KiB` RX slab).
pub const SSH_TCP_RX_BUF: usize = 2_048;
/// Per-slot TCP TX ring buffer size (`4,096 B`; `4 × 4,096 = 16 KiB` TX slab).
pub const SSH_TCP_TX_BUF: usize = 4_096;
/// Hard wall-clock deadline (ms) before authentication completes (Slowloris defense).
pub const SSH_PRE_AUTH_TIMEOUT_MS: u64 = 10_000;
/// Post-authentication idle / close-drain timeout (ms).
pub const SSH_IDLE_TIMEOUT_MS: u64 = 15_000;
/// Maximum incoming L2 Ethernet frames drained per [`BaoSshServer::poll_step`].
pub const SSH_RX_FRAMES_PER_TICK: usize = 16;
/// Maximum outgoing L2 Ethernet frames flushed per [`BaoSshServer::poll_step`].
pub const SSH_TX_FRAMES_PER_TICK: usize = 16;

/// Bounded RX/poll/TX pump iterations per active SSH slot per tick (protects Port-443 latency).
const MAX_SLOT_PUMP_ITERS: usize = 4;
/// Small stack staging buffer for draining `SshSession::take_tx` into `FastTcpPool::send_slot`.
const TX_DRAIN_CHUNK: usize = 512;

const ETH_TYPE_ARP: u16 = 0x0806;
const ARP_OPCODE_REPLY: u16 = 2;

const HELP_TEXT: &[u8] = b"Baochip-1x read-only instrumentation commands:\n\
  status  - live hardware, crypto, TLS 1.3 & server status\n\
  stats   - live JSON telemetry snapshot\n\
  log     - retained 2 KiB boot/runtime/crash log (alias: dmesg)\n\
  df      - persistent RRAM (/) & SRAM (/tmp) filesystem usage\n\
  help    - show this help message\n";

const UNKNOWN_CMD_TEXT: &[u8] = b"unknown command; try: status, stats, log, df, help\n";

/// Configuration for [`BaoSshServer`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BaoSshConfig {
    /// Local TCP listening port (default: [`SSH_PORT`] = `22`).
    pub listen_port: u16,
    /// Local IPv4 address (default: `DEVICE_IP`).
    pub local_ip: [u8; 4],
    /// IPv4 CIDR prefix length (default: `DEVICE_PREFIX_LEN`).
    pub prefix_len: u8,
    /// Local Ethernet MAC address (default: `DEVICE_MAC`).
    pub mac_addr: [u8; 6],
    /// Per-boot 64-bit TRNG seed (must be non-zero; fails closed with `ConfigError::ZeroRandomSeed`).
    pub random_seed: u64,
    /// Wall-clock pre-authentication deadline in milliseconds (default: `10_000 ms`).
    pub pre_auth_timeout_ms: u64,
    /// Post-authentication idle / close-drain timeout in milliseconds (default: `15_000 ms`).
    pub idle_timeout_ms: u64,
    /// Suppress outgoing ARP replies when co-resident on a `SharedNetDemux` where the HTTPS pool
    /// already replies to ARP requests (default: `false` so standalone & demuxed use reply).
    pub suppress_arp_reply: bool,
}

impl Default for BaoSshConfig {
    fn default() -> Self {
        Self::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, 0)
    }
}

impl BaoSshConfig {
    /// Create an SSH server configuration with Baochip-1x defaults (`port = 22`,
    /// `10 s` pre-auth timeout, `15 s` idle/drain timeout).
    pub const fn new(
        local_ip: [u8; 4],
        prefix_len: u8,
        mac_addr: [u8; 6],
        random_seed: u64,
    ) -> Self {
        Self {
            listen_port: SSH_PORT,
            local_ip,
            prefix_len,
            mac_addr,
            random_seed,
            pre_auth_timeout_ms: SSH_PRE_AUTH_TIMEOUT_MS,
            idle_timeout_ms: SSH_IDLE_TIMEOUT_MS,
            suppress_arp_reply: false,
        }
    }
}

/// Cumulative SSH server lifecycle counters (zero heap, `Copy`).
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct BaoSshStats {
    pub connections_accepted: u64,
    pub connections_authenticated: u64,
    pub connections_closed_clean: u64,
    pub connections_protocol_error: u64,
    pub connections_timed_out_pre_auth: u64,
    pub connections_timed_out_idle: u64,
    pub connections_oom_rejected: u64,
}

/// Per-tick progress summary returned by [`BaoSshServer::poll_step`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct SshStepSummary {
    pub rx_frames: usize,
    pub tx_frames: usize,
    pub active_sessions: usize,
    pub pending_crypto: bool,
}

/// Lightweight `Copy` snapshot of persistent RRAM (`/`) and ephemeral SRAM (`/tmp`) usage
/// for the SSH `df` instrumentation command.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct VfsDfSnapshot {
    pub rram_used_bytes: usize,
    pub rram_total_bytes: usize,
    pub rram_inodes: usize,
    pub ram_used_bytes: usize,
    pub ram_cap_bytes: usize,
    pub ram_inodes: usize,
}

/// Built-in read-only SSH `exec` command handler backed by live 1 Hz snapshots.
///
/// Supported commands (after trimming leading/trailing ASCII whitespace):
/// - `"status"` -> copies live `status_txt` into `out` (`exit 0`)
/// - `"stats"` -> copies live `stats_json` + `"\n"` into `out` (`exit 0`)
/// - `"log"` / `"dmesg"` -> retained 2 KiB boot/runtime/crash log (`exit 0`)
/// - `"df"` -> persistent RRAM (`/`) and ephemeral SRAM (`/tmp`) usage (`exit 0`)
/// - `"help"` -> concise list of supported read-only commands (`exit 0`)
/// - `""` -> help text (`exit 2`)
/// - any other command -> `"unknown command; try: status, stats, log, df, help\n"` (`exit 127`)
#[derive(Debug, Clone, Copy)]
pub struct BaoSshCommandHandler<'a> {
    status_txt: &'a [u8],
    stats_json: &'a [u8],
    vfs_df: Option<VfsDfSnapshot>,
}

impl<'a> BaoSshCommandHandler<'a> {
    /// Construct a handler borrowing pre-rendered plain-text status and JSON stats slices.
    #[inline]
    pub const fn new(status_txt: &'a [u8], stats_json: &'a [u8]) -> Self {
        Self {
            status_txt,
            stats_json,
            vfs_df: None,
        }
    }

    /// Construct a handler directly from the 1 Hz [`CachedStatusSnapshots`] cache
    /// (`text_body()` for `"status"` and `json_body()` for `"stats"`).
    #[inline]
    pub fn from_snapshots(snapshots: &'a CachedStatusSnapshots) -> Self {
        Self::new(snapshots.text_body(), snapshots.json_body())
    }

    /// Attach a [`VfsDfSnapshot`] for the `"df"` command.
    #[inline]
    pub const fn with_df(mut self, df: VfsDfSnapshot) -> Self {
        self.vfs_df = Some(df);
        self
    }
}

struct SliceFmtWriter<'a> {
    buf: &'a mut [u8],
    len: usize,
}

impl core::fmt::Write for SliceFmtWriter<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let avail = self.buf.len().saturating_sub(self.len);
        let n = s.len().min(avail);
        self.buf[self.len..self.len + n].copy_from_slice(&s.as_bytes()[..n]);
        self.len += n;
        Ok(())
    }
}

#[cold]
#[inline(never)]
fn format_df(df: Option<VfsDfSnapshot>, out: &mut [u8]) -> usize {
    use core::fmt::Write;
    let mut w = SliceFmtWriter { buf: out, len: 0 };
    match df {
        Some(d) => {
            let rram_free = d.rram_total_bytes.saturating_sub(d.rram_used_bytes);
            let ram_free = d.ram_cap_bytes.saturating_sub(d.ram_used_bytes);
            let _ = writeln!(
                w,
                "Mount   Backing   Used      Free      Total     Inodes"
            );
            let _ = writeln!(
                w,
                "/       RRAM      {:>7} B {:>7} B {:>7} B {}/64",
                d.rram_used_bytes, rram_free, d.rram_total_bytes, d.rram_inodes
            );
            let _ = writeln!(
                w,
                "/tmp    SRAM      {:>7} B {:>7} B {:>7} B {}/64",
                d.ram_used_bytes, ram_free, d.ram_cap_bytes, d.ram_inodes
            );
        }
        None => {
            let _ = writeln!(w, "VFS not mounted");
        }
    }
    w.len
}

#[inline]
fn copy_into(dst: &mut [u8], src: &[u8]) -> usize {
    let n = src.len().min(dst.len());
    if n > 0 {
        dst[..n].copy_from_slice(&src[..n]);
    }
    n
}

impl SshCommandHandler for BaoSshCommandHandler<'_> {
    fn exec_command(&mut self, _username: &str, command: &str, out: &mut [u8]) -> SshExecResult {
        let cmd = command.trim_ascii();
        match cmd {
            "" => SshExecResult::Inline {
                len: copy_into(out, HELP_TEXT),
                exit_code: 2,
            },
            "status" => SshExecResult::Inline {
                len: copy_into(out, self.status_txt),
                exit_code: 0,
            },
            "stats" => {
                let n = copy_into(out, self.stats_json);
                let len = if !self.stats_json.ends_with(b"\n") && n < out.len() {
                    out[n] = b'\n';
                    n + 1
                } else {
                    n
                };
                SshExecResult::Inline { len, exit_code: 0 }
            }
            "log" | "dmesg" => {
                let n = bao1x_boot_rt::boot_log_snapshot(out);
                let len = if n > 0 && out[n - 1] != b'\n' && n < out.len() {
                    out[n] = b'\n';
                    n + 1
                } else {
                    n
                };
                SshExecResult::Inline { len, exit_code: 0 }
            }
            "df" => SshExecResult::Inline {
                len: format_df(self.vfs_df, out),
                exit_code: 0,
            },
            "help" => SshExecResult::Inline {
                len: copy_into(out, HELP_TEXT),
                exit_code: 0,
            },
            _ => SshExecResult::Inline {
                len: copy_into(out, UNKNOWN_CMD_TEXT),
                exit_code: 127,
            },
        }
    }
}

/// Safe, fallible single-element heap box backed by `Vec::try_reserve_exact(1)`.
///
/// Guarantees zero `unsafe`, zero `handle_alloc_error` panics under `CappedSlabArena` OOM,
/// 0 bytes allocated when absent, and immediate `Drop` (zeroizing `SshSession`) on release.
struct FallibleBox<T>(Vec<T>);

impl<T> FallibleBox<T> {
    #[inline(never)]
    fn try_new_with(f: impl FnOnce() -> T) -> Option<Self> {
        let mut v = Vec::new();
        v.try_reserve_exact(1).ok()?;
        v.push(f());
        Some(Self(v))
    }
}

impl<T> Deref for FallibleBox<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.0[0]
    }
}

impl<T> DerefMut for FallibleBox<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0[0]
    }
}

/// Dummy zero-sized [`FlashStorage`] used when [`BaoSshServer::poll_step`] / [`BaoSshServer::shutdown`]
/// is invoked without a mounted [`BaoVfs`].
struct NoFlash;

impl FlashStorage for NoFlash {
    fn total_len(&self) -> usize {
        0
    }

    fn read(&self, _offset: usize, _out: &mut [u8]) -> Result<(), NvError> {
        Err(NvError::WriteFailed)
    }

    fn write(&mut self, _offset: usize, _data: &[u8]) -> Result<(), NvError> {
        Err(NvError::WriteFailed)
    }
}

/// Per-slot `SshCommandHandler` adapter combining `exec` command dispatch with lazy SFTP v3.
struct SlotSshHandler<'a, H: SshCommandHandler + ?Sized, F: FlashStorage> {
    inner: &'a mut H,
    sftp: &'a mut Option<FallibleBox<SftpSession>>,
    vfs: Option<&'a mut BaoVfs<F>>,
    now_unix_s: u32,
}

impl<H: SshCommandHandler + ?Sized, F: FlashStorage> SshCommandHandler
    for SlotSshHandler<'_, H, F>
{
    #[inline]
    fn exec_command(&mut self, username: &str, command: &str, out: &mut [u8]) -> SshExecResult {
        self.inner.exec_command(username, command, out)
    }

    fn open_subsystem(&mut self, _username: &str, subsystem: &str) -> bool {
        if subsystem != "sftp" || self.vfs.is_none() {
            return false;
        }
        if self.sftp.is_none() {
            let Some(sess) = FallibleBox::try_new_with(|| SftpSession::with_max_read_chunk(1_024))
            else {
                return false;
            };
            *self.sftp = Some(sess);
        }
        true
    }

    fn on_subsystem_data(&mut self, data: &[u8], out: &mut [u8]) -> Result<(usize, usize), ()> {
        let (Some(sftp), Some(vfs)) = (self.sftp.as_deref_mut(), self.vfs.as_deref_mut()) else {
            return Err(());
        };
        let mut sink = SliceTxSink::new(out);
        match sftp.feed_bytes(data, vfs, self.now_unix_s, &mut sink) {
            Ok(consumed) => Ok((consumed, sink.written().len())),
            Err(SftpError::TxFull) => Ok((0, sink.written().len())),
            Err(SftpError::Protocol) => Err(()),
        }
    }

    #[inline]
    fn poll_subsystem_tx(&mut self, _out: &mut [u8]) -> Result<usize, ()> {
        Ok(0)
    }

    fn close_subsystem(&mut self) {
        if let Some(mut sftp) = self.sftp.take()
            && let Some(vfs) = self.vfs.as_deref_mut()
        {
            sftp.abort_all(vfs);
        }
    }
}

/// Minimal `SshCommandHandler` used solely to fire `SshSession::close_active_subsystem`
/// on abrupt TCP close/RST/timeout so uncommitted RRAM writes are always rolled back.
struct CloseSubsystemGuard<'a, F: FlashStorage> {
    sftp: &'a mut Option<FallibleBox<SftpSession>>,
    vfs: Option<&'a mut BaoVfs<F>>,
}

impl<F: FlashStorage> SshCommandHandler for CloseSubsystemGuard<'_, F> {
    fn exec_command(&mut self, _username: &str, _command: &str, _out: &mut [u8]) -> SshExecResult {
        SshExecResult::Inline {
            len: 0,
            exit_code: 1,
        }
    }

    fn close_subsystem(&mut self) {
        if let Some(mut sftp) = self.sftp.take()
            && let Some(vfs) = self.vfs.as_deref_mut()
        {
            sftp.abort_all(vfs);
        }
    }
}

/// Per-connection SSH slot paired 1:1 with `FastTcpPool` slot `0..SSH_MAX_CONNS`.
struct SshConnSlot {
    session: Option<FallibleBox<SshSession>>,
    sftp: Option<FallibleBox<SftpSession>>,
    conn_gen: Option<u32>,
    connected_at_ms: u64,
    last_activity_ms: u64,
    authenticated: bool,
}

impl SshConnSlot {
    const fn empty() -> Self {
        Self {
            session: None,
            sftp: None,
            conn_gen: None,
            connected_at_ms: 0,
            last_activity_ms: 0,
            authenticated: false,
        }
    }

    /// Cancel any in-flight hardware crypto jobs, abort any uncommitted SFTP writes,
    /// and immediately drop + zeroize `session` and `sftp`.
    #[inline]
    fn drop_session<X, P, F>(
        &mut self,
        x25519: &mut X,
        host_signer: &mut P,
        mut vfs: Option<&mut BaoVfs<F>>,
    ) where
        X: AsyncX25519 + ?Sized,
        P: AsyncP256Sign + ?Sized,
        F: FlashStorage,
    {
        if let Some(mut sess) = self.session.take() {
            sess.cancel_pending(x25519, host_signer);
            let mut guard = CloseSubsystemGuard {
                sftp: &mut self.sftp,
                vfs: vfs.as_deref_mut(),
            };
            sess.close_active_subsystem(&mut guard);
        }
        if let (Some(mut sftp), Some(vfs)) = (self.sftp.take(), vfs) {
            sftp.abort_all(vfs);
        }
        self.authenticated = false;
    }

    /// Fully reset slot state once the underlying TCP slot has returned to `Closed`/`SynRcvd`.
    #[inline]
    fn clear_full<X, P, F>(
        &mut self,
        x25519: &mut X,
        host_signer: &mut P,
        vfs: Option<&mut BaoVfs<F>>,
    ) where
        X: AsyncX25519 + ?Sized,
        P: AsyncP256Sign + ?Sized,
        F: FlashStorage,
    {
        self.drop_session(x25519, host_signer, vfs);
        self.conn_gen = None;
        self.connected_at_ms = 0;
        self.last_activity_ms = 0;
    }
}

#[inline]
fn is_arp_reply(frame: &[u8]) -> bool {
    if frame.len() < 22 {
        return false;
    }
    let ethertype = u16::from_be_bytes([frame[12], frame[13]]);
    if ethertype != ETH_TYPE_ARP {
        return false;
    }
    u16::from_be_bytes([frame[20], frame[21]]) == ARP_OPCODE_REPLY
}

/// Zero-copy [`FrameTx`] adapter feeding [`NetDevice`] (including direct-to-DMA TCP TX).
struct SshFrameTx<'a, N: NetDevice + ?Sized> {
    net: &'a mut N,
    suppress_arp_reply: bool,
}

impl<N: NetDevice + ?Sized> FrameTx for SshFrameTx<'_, N> {
    #[inline]
    fn send_frame(&mut self, frame: &[u8]) -> Result<(), ()> {
        if self.suppress_arp_reply && is_arp_reply(frame) {
            return Ok(());
        }
        self.net.send_frame(frame).map_err(|_| ())
    }

    #[inline]
    fn send_tcp_frame_direct(
        &mut self,
        frame_len: usize,
        hdr_words: &[u32],
        tcp_partial_sum: u32,
        p1: &[u8],
        p2: &[u8],
    ) -> Result<bool, ()> {
        self.net
            .send_tcp_frame_direct(frame_len, hdr_words, tcp_partial_sum, p1, p2)
            .map_err(|_| ())
    }
}

/// Non-blocking bare-metal TCP Port-22 SSH-2 server backed by [`FastTcpPool`] + [`SshSession`].
pub struct BaoSshServer {
    config: BaoSshConfig,
    tcp: FastTcpPool,
    authorized_keys: Vec<AuthorizedKey>,
    slots: [SshConnSlot; SSH_MAX_CONNS],
    last_hygiene_ms: Option<u64>,
    stats: BaoSshStats,
}

impl BaoSshServer {
    /// Construct a new Port-22 SSH server with pre-allocated `24 KiB` TCP slabs
    /// (`4 × 2,048 B` RX + `4 × 4,096 B` TX) and **0 bytes** of session heap until a client
    /// completes the TCP 3-way handshake.
    ///
    /// Fails closed with [`ConfigError::ZeroRandomSeed`] if `config.random_seed == 0`.
    pub fn new(
        config: BaoSshConfig,
        authorized_keys: &[AuthorizedKey],
    ) -> Result<Self, ConfigError> {
        let pre_auth = if config.pre_auth_timeout_ms == 0 {
            SSH_PRE_AUTH_TIMEOUT_MS
        } else {
            config.pre_auth_timeout_ms
        };
        let idle = if config.idle_timeout_ms == 0 {
            SSH_IDLE_TIMEOUT_MS
        } else {
            config.idle_timeout_ms
        };
        let effective_config = BaoSshConfig {
            pre_auth_timeout_ms: pre_auth,
            idle_timeout_ms: idle,
            ..config
        };

        let hygiene = HygieneConfig {
            handshake_timeout_ms: pre_auth,
            pre_clienthello_timeout_ms: pre_auth,
            pre_clienthello_timeout_high_ms: pre_auth,
            max_pre_ch_slots: SSH_MAX_CONNS,
            syn_rcvd_timeout_ms: 1_500,
            syn_rcvd_timeout_high_ms: 500,
            max_syn_received: SSH_MAX_CONNS,
            keepalive_idle_low_ms: idle,
            keepalive_idle_high_ms: idle,
            tighten_start_pct: 75,
            tighten_full_pct: 100,
            lru_evict_pct: 100,
            closing_timeout_ms: 2_000,
            closing_timeout_high_ms: 1_000,
            active_stall_timeout_ms: idle,
            max_active_request_ms: 0,
        };

        let tcp_cfg = FastTcpConfig {
            num_sockets: SSH_MAX_CONNS,
            rx_buf_size: SSH_TCP_RX_BUF,
            tx_buf_size: SSH_TCP_TX_BUF,
            tx_buf_fast_size: 0,
            fast_tx_slots: 0,
            listen_port: effective_config.listen_port,
            local_ip: effective_config.local_ip,
            prefix_len: effective_config.prefix_len,
            mac_addr: effective_config.mac_addr,
            random_seed: effective_config.random_seed,
            isn_fn: None,
            enable_icmp_echo: false,
            initial_rto_ms: 200,
            max_retransmits: 5,
            persist_probe_ms: 200,
            hygiene,
        };

        let tcp = FastTcpPool::new(tcp_cfg)?;

        let mut keys = Vec::new();
        if !authorized_keys.is_empty() && keys.try_reserve_exact(authorized_keys.len()).is_ok() {
            keys.extend_from_slice(authorized_keys);
        }

        Ok(Self {
            config: effective_config,
            tcp,
            authorized_keys: keys,
            slots: [
                SshConnSlot::empty(),
                SshConnSlot::empty(),
                SshConnSlot::empty(),
                SshConnSlot::empty(),
            ],
            last_hygiene_ms: None,
            stats: BaoSshStats::default(),
        })
    }

    /// Drive one non-blocking tick of the Port-22 SSH server (classic KEX, no SFTP VFS).
    ///
    /// Backward-compatible wrapper around [`Self::poll_step_full`].
    #[allow(clippy::too_many_arguments)]
    pub fn poll_step<N, X, P, S, H>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        host_signer: &mut P,
        sym: &mut S,
        now_ms: u64,
        banner: &[u8],
        handler: &mut H,
    ) -> SshStepSummary
    where
        N: NetDevice + ?Sized,
        X: AsyncX25519 + ?Sized,
        P: AsyncP256Sign + ?Sized,
        S: SymCrypto + ?Sized,
        H: SshCommandHandler + ?Sized,
    {
        self.poll_step_full(
            net,
            x25519,
            host_signer,
            sym,
            None::<&mut NoMlkem768>,
            false,
            None::<&mut BaoVfs<NoFlash>>,
            now_ms,
            0,
            banner,
            handler,
        )
    }

    /// Drive one non-blocking tick of the Port-22 SSH server with optional hybrid post-quantum
    /// `mlkem768x25519-sha256` KEX (`mlkem`, deferred when `mlkem_busy == true` per `Helium #127 HIGH-2`)
    /// and SFTP v3 subsystem (`vfs`):
    /// 1. Drain up to `16` incoming L2 frames from `net` into `FastTcpPool` (handling ARP + TCP 22).
    /// 2. Run `FastTcpPool::poll_hygiene_cold` once per millisecond tick.
    /// 3. Reconcile closed/new slots, pump RX -> `SshSession::poll_with_banner_and_mlkem` -> TX,
    ///    close finished sessions, abort uncommitted SFTP writes on disconnect, and enforce
    ///    pre-auth (`10 s`) & post-auth idle (`15 s`) timeouts.
    /// 4. Flush up to `16` outgoing L2 frames via `FastTcpPool::poll_tx_cold`.
    #[allow(clippy::too_many_arguments)]
    pub fn poll_step_full<N, X, P, S, M, F, H>(
        &mut self,
        net: &mut N,
        x25519: &mut X,
        host_signer: &mut P,
        sym: &mut S,
        mut mlkem: Option<&mut M>,
        mlkem_busy: bool,
        mut vfs: Option<&mut BaoVfs<F>>,
        now_ms: u64,
        now_unix_s: u32,
        banner: &[u8],
        handler: &mut H,
    ) -> SshStepSummary
    where
        N: NetDevice + ?Sized,
        X: AsyncX25519 + ?Sized,
        P: AsyncP256Sign + ?Sized,
        S: SymCrypto + ?Sized,
        M: Mlkem768Encaps + ?Sized,
        F: FlashStorage,
        H: SshCommandHandler + ?Sized,
    {
        let mut summary = SshStepSummary::default();

        // 1. Drain incoming L2 frames (ARP + TCP Port 22) up to 16 frames/tick.
        summary.rx_frames = self.drain_rx_frames(net, now_ms);

        // 2. Run TCP hygiene sweep once per millisecond tick.
        if self.last_hygiene_ms != Some(now_ms) {
            self.last_hygiene_ms = Some(now_ms);
            let mut tx = SshFrameTx {
                net,
                suppress_arp_reply: self.config.suppress_arp_reply,
            };
            let _ = self
                .tcp
                .poll_hygiene_cold(now_ms, &mut tx, &mut BufferingHandler);
        }

        // 3. Drive all 4 SSH connection slots.
        let userauth_banner = (!banner.is_empty()).then_some(banner);
        for idx in 0..SSH_MAX_CONNS {
            let pending = self.poll_one_slot(
                idx,
                net,
                x25519,
                host_signer,
                sym,
                mlkem.as_deref_mut(),
                mlkem_busy,
                vfs.as_deref_mut(),
                now_ms,
                now_unix_s,
                userauth_banner,
                handler,
            );
            summary.pending_crypto |= pending;
            if self.slots[idx].session.is_some() {
                summary.active_sessions += 1;
            }
        }

        // 4. Flush outgoing TCP segments (SYN-ACK, ACKs, SSH wire data, FIN, RST).
        let mut tx = SshFrameTx {
            net,
            suppress_arp_reply: self.config.suppress_arp_reply,
        };
        summary.tx_frames = self.tcp.poll_tx_cold(
            now_ms,
            &mut tx,
            &mut BufferingHandler,
            SSH_TX_FRAMES_PER_TICK,
        );

        summary
    }

    /// Cancel all in-flight crypto jobs, abort any active SFTP handles against `vfs`, and drop +
    /// zeroize every active [`SshSession`] (`Helium #127 LOW-3`).
    pub fn shutdown_with_vfs<X, P, F>(
        &mut self,
        x25519: &mut X,
        host_signer: &mut P,
        mut vfs: Option<&mut BaoVfs<F>>,
    ) where
        X: AsyncX25519 + ?Sized,
        P: AsyncP256Sign + ?Sized,
        F: FlashStorage,
    {
        for idx in 0..SSH_MAX_CONNS {
            self.slots[idx].clear_full(x25519, host_signer, vfs.as_deref_mut());
            self.tcp.abort_slot(idx, 0, &mut BufferingHandler);
        }
    }

    /// Cancel all in-flight crypto jobs and drop + zeroize every active [`SshSession`].
    pub fn shutdown<X, P>(&mut self, x25519: &mut X, host_signer: &mut P)
    where
        X: AsyncX25519 + ?Sized,
        P: AsyncP256Sign + ?Sized,
    {
        self.shutdown_with_vfs::<X, P, NoFlash>(x25519, host_signer, None);
    }

    /// Number of currently allocated active SSH sessions (`0..=SSH_MAX_CONNS`).
    #[inline]
    pub fn active_sessions(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| slot.session.is_some())
            .count()
    }

    /// Number of active TCP slots (including `SynRcvd` and `Closing`).
    #[inline]
    pub fn active_tcp_conns(&self) -> u16 {
        self.tcp.active_conns()
    }

    /// Returns `true` when any SSH session, active TCP slot (including `SynRcvd`/`Closing`), or
    /// pending TX frame needs polling.
    #[inline]
    pub fn has_pending_work(&self) -> bool {
        self.tcp.has_tx_ready() || self.tcp.active_conns() > 0 || self.active_sessions() > 0
    }

    /// Returns `true` when any SSH session is waiting for BIO Cores `0..2` to run
    /// `mlkem768x25519-sha256` encapsulation (used for fair BIO turn-taking under HTTPS bursts).
    #[inline]
    pub fn has_waiting_mlkem(&self) -> bool {
        self.slots.iter().any(|slot| {
            slot.session
                .as_ref()
                .is_some_and(|s| s.is_waiting_mlkem())
        })
    }

    #[inline]
    pub const fn stats(&self) -> BaoSshStats {
        self.stats
    }

    #[inline]
    pub fn tcp_counters(&self) -> FastTcpCounters {
        self.tcp.counters()
    }

    #[inline]
    pub fn authorized_keys(&self) -> &[AuthorizedKey] {
        &self.authorized_keys
    }

    #[inline]
    pub const fn config(&self) -> &BaoSshConfig {
        &self.config
    }

    /// Drain up to `SSH_RX_FRAMES_PER_TICK` L2 frames using a transient stack frame buffer
    /// (kept out-of-line so the 1.5 KiB buffer is popped before SSH crypto runs).
    #[inline(never)]
    fn drain_rx_frames<N: NetDevice + ?Sized>(&mut self, net: &mut N, now_ms: u64) -> usize {
        let mut frame_buf = [0u8; MAX_FRAME_LEN];
        let mut rx_count = 0usize;
        while rx_count < SSH_RX_FRAMES_PER_TICK {
            let Some(len) = net.recv_frame(&mut frame_buf) else {
                break;
            };
            if len == 0 || len > MAX_FRAME_LEN {
                continue;
            }
            let mut tx = SshFrameTx {
                net,
                suppress_arp_reply: self.config.suppress_arp_reply,
            };
            let _ = self
                .tcp
                .on_rx_frame_cold(&frame_buf[..len], now_ms, &mut tx, &mut BufferingHandler);
            rx_count += 1;
        }
        rx_count
    }

    /// Reconcile and pump a single SSH connection slot `idx`. Returns `true` if waiting on crypto.
    #[allow(clippy::too_many_arguments)]
    fn poll_one_slot<N, X, P, S, M, F, H>(
        &mut self,
        idx: usize,
        net: &mut N,
        x25519: &mut X,
        host_signer: &mut P,
        sym: &mut S,
        mut mlkem: Option<&mut M>,
        mlkem_busy: bool,
        mut vfs: Option<&mut BaoVfs<F>>,
        now_ms: u64,
        now_unix_s: u32,
        userauth_banner: Option<&[u8]>,
        handler: &mut H,
    ) -> bool
    where
        N: NetDevice + ?Sized,
        X: AsyncX25519 + ?Sized,
        P: AsyncP256Sign + ?Sized,
        S: SymCrypto + ?Sized,
        M: Mlkem768Encaps + ?Sized,
        F: FlashStorage,
        H: SshCommandHandler + ?Sized,
    {
        let Some(tcp_slot) = self.tcp.slot(idx) else {
            return false;
        };
        let tcp_state = tcp_slot.state();
        let tcp_gen = tcp_slot.generation();
        let rst_pending = tcp_slot.is_rst_pending();

        // Reconcile closed, half-open, or RST-doomed TCP slots immediately.
        if tcp_state == TcpState::Closed || tcp_state == TcpState::SynRcvd || rst_pending {
            self.slots[idx].clear_full(x25519, host_signer, vfs);
            return false;
        }

        // Local TCP FIN already queued (`FinWait1`/`FinWait2`/`Closing`/`LastAck`): release session.
        if !matches!(tcp_state, TcpState::Established | TcpState::CloseWait) {
            self.slots[idx].drop_session(x25519, host_signer, vfs);
            return false;
        }

        // Detect a newly established connection (or slot reuse within the same RX burst).
        if self.slots[idx].conn_gen != Some(tcp_gen) {
            self.slots[idx].clear_full(x25519, host_signer, vfs.as_deref_mut());
            self.slots[idx].conn_gen = Some(tcp_gen);
            match FallibleBox::try_new_with(SshSession::new) {
                Some(session) => {
                    self.slots[idx].session = Some(session);
                    self.slots[idx].connected_at_ms = now_ms;
                    self.slots[idx].last_activity_ms = now_ms;
                    self.slots[idx].authenticated = false;
                    self.stats.connections_accepted =
                        self.stats.connections_accepted.wrapping_add(1);
                }
                None => {
                    // Heap full under load: cleanly RST the SSH slot without panicking.
                    self.stats.connections_oom_rejected =
                        self.stats.connections_oom_rejected.wrapping_add(1);
                    let mut tx = SshFrameTx {
                        net,
                        suppress_arp_reply: self.config.suppress_arp_reply,
                    };
                    let _ = self.tcp.abort_for_rst_or_defer_cold(
                        idx,
                        now_ms,
                        &mut tx,
                        &mut BufferingHandler,
                    );
                    return false;
                }
            }
        }

        if self.slots[idx].session.is_none() {
            return false;
        }

        // Pump RX -> SshSession -> TX up to `MAX_SLOT_PUMP_ITERS` iterations.
        let mut pending_crypto = false;
        let mut protocol_error = false;
        let mut last_status = SshPollStatus::Idle;

        for _ in 0..MAX_SLOT_PUMP_ITERS {
            let fed = self.feed_slot_rx(idx, now_ms);
            if fed > 0 {
                self.tcp.mark_handshake_started(idx);
                self.slots[idx].last_activity_ms = now_ms;
            }

            let poll_res = {
                let SshConnSlot { session, sftp, .. } = &mut self.slots[idx];
                let Some(sess) = session.as_mut() else {
                    break;
                };
                let mut slot_handler = SlotSshHandler {
                    inner: handler,
                    sftp,
                    vfs: vfs.as_deref_mut(),
                    now_unix_s,
                };
                sess.poll_with_banner_and_mlkem(
                    x25519,
                    host_signer,
                    sym,
                    mlkem.as_deref_mut(),
                    mlkem_busy,
                    &self.authorized_keys,
                    userauth_banner,
                    &mut slot_handler,
                )
            };

            let drained = self.drain_slot_tx(idx, now_ms);
            if drained > 0 {
                self.slots[idx].last_activity_ms = now_ms;
            }

            match poll_res {
                Ok(status) => {
                    last_status = status;
                    if status == SshPollStatus::Progress {
                        self.slots[idx].last_activity_ms = now_ms;
                    }
                    if !self.slots[idx].authenticated
                        && self.slots[idx]
                            .session
                            .as_ref()
                            .is_some_and(|s| s.is_authenticated())
                    {
                        self.slots[idx].authenticated = true;
                        self.slots[idx].last_activity_ms = now_ms;
                        self.stats.connections_authenticated =
                            self.stats.connections_authenticated.wrapping_add(1);
                        self.tcp.mark_handshake_done(idx, false, now_ms);
                    }
                    match status {
                        SshPollStatus::PendingCrypto => {
                            pending_crypto = true;
                            break;
                        }
                        SshPollStatus::Closed => break,
                        SshPollStatus::Progress => {}
                        SshPollStatus::Idle => {
                            if fed == 0 && drained == 0 {
                                break;
                            }
                        }
                    }
                }
                Err(_) => {
                    protocol_error = true;
                    self.stats.connections_protocol_error =
                        self.stats.connections_protocol_error.wrapping_add(1);
                    if let Some(sess) = self.slots[idx].session.as_mut() {
                        sess.cancel_pending(x25519, host_signer);
                    }
                    break;
                }
            }
        }

        // Check clean closure (`session.is_closed()` implies `tx_pending == 0`) or peer FIN stall.
        let (is_closed, tx_pending) = self.slots[idx]
            .session
            .as_ref()
            .map_or((true, 0), |s| (s.is_closed(), s.tx_pending()));

        if is_closed {
            if !protocol_error {
                self.stats.connections_closed_clean =
                    self.stats.connections_closed_clean.wrapping_add(1);
            }
            self.slots[idx].drop_session(x25519, host_signer, vfs);
            self.tcp.close_slot_at(idx, now_ms);
            return false;
        }

        // If peer already sent FIN (`CloseWait`), no RX remains, nothing is pending TX, and the
        // session is idle (waiting for client bytes that can never arrive), close cleanly now.
        if tcp_state == TcpState::CloseWait
            && self.tcp.rx_available(idx) == 0
            && tx_pending == 0
            && !pending_crypto
            && last_status == SshPollStatus::Idle
        {
            self.slots[idx].drop_session(x25519, host_signer, vfs);
            self.tcp.close_slot_at(idx, now_ms);
            return false;
        }

        // Enforce pre-auth wall-clock timeout (Slowloris-proof) and post-auth idle/drain timeout.
        let timed_out_pre_auth = !self.slots[idx].authenticated
            && now_ms.saturating_sub(self.slots[idx].connected_at_ms)
                >= self.config.pre_auth_timeout_ms;
        let timed_out_idle = self.slots[idx].authenticated
            && now_ms.saturating_sub(self.slots[idx].last_activity_ms)
                >= self.config.idle_timeout_ms;

        if timed_out_pre_auth || timed_out_idle {
            if timed_out_pre_auth {
                self.stats.connections_timed_out_pre_auth =
                    self.stats.connections_timed_out_pre_auth.wrapping_add(1);
            } else {
                self.stats.connections_timed_out_idle =
                    self.stats.connections_timed_out_idle.wrapping_add(1);
            }
            self.slots[idx].drop_session(x25519, host_signer, vfs);
            let mut tx = SshFrameTx {
                net,
                suppress_arp_reply: self.config.suppress_arp_reply,
            };
            let _ = self
                .tcp
                .abort_for_rst_or_defer_cold(idx, now_ms, &mut tx, &mut BufferingHandler);
            return false;
        }

        pending_crypto
    }

    /// Pull buffered TCP RX bytes from `FastTcpPool` into `slots[idx].session` without extra copies.
    fn feed_slot_rx(&mut self, idx: usize, now_ms: u64) -> usize {
        let Some(sess) = self.slots[idx].session.as_mut() else {
            return 0;
        };
        if sess.rx_free() == 0 {
            return 0;
        }
        let (s1, s2) = self.tcp.peek_rx_slot(idx);
        let mut total = 0usize;
        if !s1.is_empty() {
            let n1 = sess.feed_rx(s1);
            total += n1;
            if n1 == s1.len() && !s2.is_empty() {
                total += sess.feed_rx(s2);
            }
        }
        if total > 0 {
            self.tcp.consume_rx_slot(idx, total, now_ms);
        }
        total
    }

    /// Drain queued SSH wire TX bytes from `slots[idx].session` into `FastTcpPool`'s TX ring.
    #[inline(never)]
    fn drain_slot_tx(&mut self, idx: usize, now_ms: u64) -> usize {
        let mut chunk = [0u8; TX_DRAIN_CHUNK];
        let mut total = 0usize;
        loop {
            let pending = match self.slots[idx].session.as_ref() {
                Some(s) => s.tx_pending(),
                None => break,
            };
            if pending == 0 {
                break;
            }
            let tcp_free = self.tcp.tx_free(idx);
            if tcp_free == 0 {
                break;
            }
            let want = pending.min(tcp_free).min(chunk.len());
            let taken = match self.slots[idx].session.as_mut() {
                Some(s) => s.take_tx(&mut chunk[..want]),
                None => break,
            };
            if taken == 0 {
                break;
            }
            let sent = self.tcp.send_slot(idx, &chunk[..taken], now_ms);
            debug_assert_eq!(sent, taken);
            total += sent;
            if sent < taken {
                break;
            }
        }
        total
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use alloc::collections::VecDeque;
    use alloc::vec;
    use bao_tcp_fast::default_rfc1071_sum;
    use bao_tcp_fast::wire::{
        AlignedTxBuf, ETH_HDR_LEN, ETH_TYPE_ARP, ETH_TYPE_IPV4, IP_PROTO_TCP, IPV4_MIN_HDR_LEN,
        TCP_ACK, TCP_FIN, TCP_MIN_HDR_LEN, TCP_PSH, TCP_RST, TCP_SYN, TcpTxHeader,
        build_tcp_frame_parts, ipv4_to_u32,
    };
    use bao_traits::{CryptoError, CryptoPoll, JobId, NetError, ServerMetrics};
    use bao1x_rram_vault::SwP256Signer;
    use bao1x_zkne_sym::{Aes128CtrDrbg, ZkneSymCrypto};
    use ssh_slim::kex::{
        MAX_SERVER_KEXINIT_LEN, SERVER_VERSION, derive_ciphers, hash_ssh_mpint, hash_ssh_string,
    };
    use ssh_slim::sha512::sha512_slices;
    use ssh_slim::wire::{
        AesGcmCipher, Reader, SSH_MSG_CHANNEL_CLOSE, SSH_MSG_CHANNEL_DATA, SSH_MSG_CHANNEL_EOF,
        SSH_MSG_CHANNEL_OPEN, SSH_MSG_CHANNEL_OPEN_CONFIRMATION, SSH_MSG_CHANNEL_REQUEST,
        SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_KEX_ECDH_INIT, SSH_MSG_KEX_ECDH_REPLY, SSH_MSG_KEXINIT,
        SSH_MSG_NEWKEYS, SSH_MSG_SERVICE_ACCEPT, SSH_MSG_SERVICE_REQUEST,
        SSH_MSG_USERAUTH_BANNER, SSH_MSG_USERAUTH_FAILURE, SSH_MSG_USERAUTH_PK_OK,
        SSH_MSG_USERAUTH_REQUEST, SSH_MSG_USERAUTH_SUCCESS, Writer, decode_packet_in_place,
        encode_packet,
    };
    use status_page::{HwStatusInput, render_ssh_userauth_banner};
    use x25519_dalek::{PublicKey, StaticSecret};

    const CLIENT_MAC: [u8; 6] = [0x02, 0x00, 0x00, 0x00, 0x00, 0x01];
    const CLIENT_IP: [u8; 4] = [10, 77, 0, 1];

    /// Compressed RFC 8032 Ed25519 basepoint `B` (used with test-only scalar `a = 1`).
    const TEST_ED25519_PK_BASEPOINT: [u8; 32] = [
        0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
        0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
        0x66, 0x66,
    ];

    /// Ed25519 prime subgroup order `L` in little-endian bytes.
    const ED25519_L_LE: [u8; 32] = [
        0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde,
        0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00, 0x10,
    ];

    fn le256_ge(a: &[u8; 32], b: &[u8; 32]) -> bool {
        for i in (0..32).rev() {
            if a[i] != b[i] {
                return a[i] > b[i];
            }
        }
        true
    }

    fn le256_sub_assign(a: &mut [u8; 32], b: &[u8; 32]) {
        let mut borrow = 0u16;
        for i in 0..32 {
            let ai = a[i] as u16;
            let bi = b[i] as u16 + borrow;
            if ai >= bi {
                a[i] = (ai - bi) as u8;
                borrow = 0;
            } else {
                a[i] = (ai + 256 - bi) as u8;
                borrow = 1;
            }
        }
    }

    /// Reduce a 512-bit little-endian integer modulo Ed25519 group order `L`.
    fn reduce_512_mod_l(h: &[u8; 64]) -> [u8; 32] {
        let mut rem = [0u8; 32];
        for bit in (0..512).rev() {
            let mut carry = (h[bit / 8] >> (bit % 8)) & 1;
            for byte in &mut rem {
                let next = ((*byte as u16) << 1) | (carry as u16);
                *byte = (next & 0xff) as u8;
                carry = (next >> 8) as u8;
            }
            if carry != 0 || le256_ge(&rem, &ED25519_L_LE) {
                le256_sub_assign(&mut rem, &ED25519_L_LE);
            }
        }
        rem
    }

    /// Test-only RFC 8032 Ed25519 signature for public key `A = 1 * B` with nonce `r = 1`:
    /// `R = B`, `k = SHA-512(R || A || msg) mod L`, `s = (1 + k) mod L`, so `s * B == R + k * A`.
    fn test_sign_ed25519_basepoint(msg_parts: &[&[u8]]) -> [u8; 64] {
        let mut all_parts = Vec::with_capacity(msg_parts.len() + 2);
        all_parts.push(&TEST_ED25519_PK_BASEPOINT[..]); // R = B
        all_parts.push(&TEST_ED25519_PK_BASEPOINT[..]); // A = B
        all_parts.extend_from_slice(msg_parts);
        let h = sha512_slices(&all_parts);
        let mut s = reduce_512_mod_l(&h);
        // s = (k + 1) mod L
        let mut carry = 1u16;
        for byte in &mut s {
            let sum = *byte as u16 + carry;
            *byte = (sum & 0xff) as u8;
            carry = sum >> 8;
        }
        if carry != 0 || le256_ge(&s, &ED25519_L_LE) {
            le256_sub_assign(&mut s, &ED25519_L_LE);
        }
        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(&TEST_ED25519_PK_BASEPOINT);
        sig[32..64].copy_from_slice(&s);
        sig
    }

    struct MockNet {
        rx: VecDeque<Vec<u8>>,
        tx: VecDeque<Vec<u8>>,
    }

    impl MockNet {
        fn new() -> Self {
            Self {
                rx: VecDeque::new(),
                tx: VecDeque::new(),
            }
        }
    }

    impl NetDevice for MockNet {
        fn mac_addr(&self) -> [u8; 6] {
            DEVICE_MAC
        }

        fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
            let f = self.rx.pop_front()?;
            let n = f.len().min(buf.len());
            buf[..n].copy_from_slice(&f[..n]);
            Some(n)
        }

        fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
            self.tx.push_back(frame.to_vec());
            Ok(())
        }
    }

    struct MockX25519 {
        rng: Aes128CtrDrbg,
        next_id: u32,
        pending: Option<(JobId, [u8; 32])>,
        hold_pending: bool,
        canceled: usize,
    }

    impl MockX25519 {
        fn new(seed: u8) -> Self {
            Self {
                rng: Aes128CtrDrbg::from_seed_512(&[seed; 64]),
                next_id: 1,
                pending: None,
                hold_pending: false,
                canceled: 0,
            }
        }
    }

    impl AsyncX25519 for MockX25519 {
        fn generate_ephemeral(&mut self) -> Result<([u8; 32], [u8; 32]), CryptoError> {
            let mut sk = [0u8; 32];
            self.rng.fill_random(&mut sk);
            let secret = StaticSecret::from(sk);
            let pk = PublicKey::from(&secret);
            Ok((sk, pk.to_bytes()))
        }

        fn submit_x25519(
            &mut self,
            sk: &[u8; 32],
            peer_pk: &[u8; 32],
        ) -> Result<JobId, CryptoError> {
            if self.pending.is_some() {
                return Err(CryptoError::QueueFull);
            }
            let shared = StaticSecret::from(*sk)
                .diffie_hellman(&PublicKey::from(*peer_pk))
                .to_bytes();
            let id = JobId(self.next_id);
            self.next_id = self.next_id.wrapping_add(1);
            self.pending = Some((id, shared));
            Ok(id)
        }

        fn poll_x25519(&mut self, id: JobId) -> CryptoPoll<[u8; 32]> {
            if self.hold_pending {
                return CryptoPoll::Pending;
            }
            match self.pending {
                Some((pid, shared)) if pid == id => {
                    self.pending = None;
                    CryptoPoll::Ready(Ok(shared))
                }
                _ => CryptoPoll::Ready(Err(CryptoError::UnknownJob)),
            }
        }

        fn cancel_x25519(&mut self, id: JobId) {
            if let Some((pid, _)) = self.pending
                && pid == id
            {
                self.pending = None;
                self.canceled += 1;
            }
        }

        fn queue_depth(&self) -> usize {
            usize::from(self.pending.is_some())
        }

        fn queue_capacity(&self) -> usize {
            1
        }
    }

    fn build_client_tcp_frame(
        src_port: u16,
        dst_port: u16,
        seq: u32,
        ack: u32,
        flags: u8,
        payload: &[u8],
    ) -> Vec<u8> {
        let mut scratch = AlignedTxBuf::new();
        let hdr = TcpTxHeader {
            dst_mac: DEVICE_MAC,
            dst_ip: ipv4_to_u32(DEVICE_IP),
            dst_port,
            seq,
            ack,
            flags,
            window: 32_768,
            mss_opt: ((flags & TCP_SYN) != 0).then_some(1460),
            ip_id: 1,
        };
        let len = build_tcp_frame_parts(
            &mut scratch,
            CLIENT_MAC,
            ipv4_to_u32(CLIENT_IP),
            src_port,
            &hdr,
            payload,
            &[],
            default_rfc1071_sum,
        );
        scratch.frame(len).to_vec()
    }

    struct ParsedServerTcp {
        src_port: u16,
        dst_port: u16,
        seq: u32,
        flags: u8,
        payload: Vec<u8>,
    }

    fn parse_server_tcp_frame(frame: &[u8]) -> Option<ParsedServerTcp> {
        if frame.len() < ETH_HDR_LEN + IPV4_MIN_HDR_LEN + TCP_MIN_HDR_LEN {
            return None;
        }
        if u16::from_be_bytes([frame[12], frame[13]]) != ETH_TYPE_IPV4 {
            return None;
        }
        let ihl = ((frame[14] & 0x0f) as usize) * 4;
        if frame[23] != IP_PROTO_TCP {
            return None;
        }
        let total_len = u16::from_be_bytes([frame[16], frame[17]]) as usize;
        let tcp = frame.get(ETH_HDR_LEN + ihl..ETH_HDR_LEN + total_len)?;
        let data_off = ((tcp[12] >> 4) as usize) * 4;
        Some(ParsedServerTcp {
            src_port: u16::from_be_bytes([tcp[0], tcp[1]]),
            dst_port: u16::from_be_bytes([tcp[2], tcp[3]]),
            seq: u32::from_be_bytes([tcp[4], tcp[5], tcp[6], tcp[7]]),
            flags: tcp[13],
            payload: tcp.get(data_off..)?.to_vec(),
        })
    }

    fn build_arp_request(src_mac: [u8; 6], src_ip: [u8; 4], target_ip: [u8; 4]) -> Vec<u8> {
        let mut f = vec![0u8; 42];
        f[0..6].copy_from_slice(&[0xff; 6]);
        f[6..12].copy_from_slice(&src_mac);
        f[12..14].copy_from_slice(&ETH_TYPE_ARP.to_be_bytes());
        f[14..16].copy_from_slice(&1u16.to_be_bytes()); // HTYPE Ethernet
        f[16..18].copy_from_slice(&0x0800u16.to_be_bytes()); // PTYPE IPv4
        f[18] = 6;
        f[19] = 4;
        f[20..22].copy_from_slice(&1u16.to_be_bytes()); // REQUEST
        f[22..28].copy_from_slice(&src_mac);
        f[28..32].copy_from_slice(&src_ip);
        f[32..38].copy_from_slice(&[0u8; 6]);
        f[38..42].copy_from_slice(&target_ip);
        f
    }

    /// Minimal client-side TCP endpoint for driving `BaoSshServer` over raw L2 frames.
    struct MockTcpClient {
        port: u16,
        seq: u32,
        srv_nxt: u32,
        rx_stream: Vec<u8>,
        saw_fin: bool,
        saw_rst: bool,
    }

    impl MockTcpClient {
        fn new(port: u16, isn: u32) -> Self {
            Self {
                port,
                seq: isn,
                srv_nxt: 0,
                rx_stream: Vec::new(),
                saw_fin: false,
                saw_rst: false,
            }
        }

        fn send_syn(&mut self, net: &mut MockNet) {
            net.rx.push_back(build_client_tcp_frame(
                self.port, SSH_PORT, self.seq, 0, TCP_SYN, &[],
            ));
            self.seq = self.seq.wrapping_add(1);
        }

        fn send_ack(&self, net: &mut MockNet) {
            net.rx.push_back(build_client_tcp_frame(
                self.port,
                SSH_PORT,
                self.seq,
                self.srv_nxt,
                TCP_ACK,
                &[],
            ));
        }

        fn send_data(&mut self, net: &mut MockNet, data: &[u8]) {
            for chunk in data.chunks(1024) {
                net.rx.push_back(build_client_tcp_frame(
                    self.port,
                    SSH_PORT,
                    self.seq,
                    self.srv_nxt,
                    TCP_ACK | TCP_PSH,
                    chunk,
                ));
                self.seq = self.seq.wrapping_add(chunk.len() as u32);
            }
        }

        fn send_rst(&self, net: &mut MockNet) {
            net.rx.push_back(build_client_tcp_frame(
                self.port,
                SSH_PORT,
                self.seq,
                self.srv_nxt,
                TCP_RST | TCP_ACK,
                &[],
            ));
        }

        fn send_fin(&mut self, net: &mut MockNet) {
            net.rx.push_back(build_client_tcp_frame(
                self.port,
                SSH_PORT,
                self.seq,
                self.srv_nxt,
                TCP_FIN | TCP_ACK,
                &[],
            ));
            self.seq = self.seq.wrapping_add(1);
        }

        fn absorb_server_tx(&mut self, net: &mut MockNet) -> bool {
            let mut need_ack = false;
            let mut other = VecDeque::new();
            while let Some(frame) = net.tx.pop_front() {
                if let Some(seg) = parse_server_tcp_frame(&frame)
                    && seg.src_port == SSH_PORT
                    && seg.dst_port == self.port
                {
                    if (seg.flags & TCP_RST) != 0 {
                        self.saw_rst = true;
                        continue;
                    }
                    if (seg.flags & TCP_SYN) != 0 {
                        self.srv_nxt = seg.seq.wrapping_add(1);
                        need_ack = true;
                    } else if seg.seq == self.srv_nxt {
                        if !seg.payload.is_empty() {
                            self.rx_stream.extend_from_slice(&seg.payload);
                            self.srv_nxt = self.srv_nxt.wrapping_add(seg.payload.len() as u32);
                            need_ack = true;
                        }
                        if (seg.flags & TCP_FIN) != 0 {
                            self.srv_nxt = self.srv_nxt.wrapping_add(1);
                            self.saw_fin = true;
                            need_ack = true;
                        }
                    }
                } else {
                    other.push_back(frame);
                }
            }
            net.tx = other;
            need_ack
        }
    }

    fn make_test_crypto() -> (MockX25519, SwP256Signer<4>, ZkneSymCrypto<Aes128CtrDrbg>) {
        let x25519 = MockX25519::new(0x11);
        let mut p256_sk = [0u8; 32];
        p256_sk[31] = 0x29;
        let signer = SwP256Signer::from_secret_bytes(&p256_sk).expect("valid p256 key");
        let sym = ZkneSymCrypto::new(Aes128CtrDrbg::from_seed_512(&[0x33; 64]));
        (x25519, signer, sym)
    }

    fn build_client_kexinit(cookie: &[u8; 16]) -> Vec<u8> {
        let mut buf = [0u8; MAX_SERVER_KEXINIT_LEN + 64];
        let mut w = Writer::new(&mut buf);
        w.write_u8(SSH_MSG_KEXINIT).unwrap();
        w.write_raw(cookie).unwrap();
        w.write_string(b"curve25519-sha256,kex-strict-c-v00@openssh.com")
            .unwrap();
        w.write_string(b"ecdsa-sha2-nistp256").unwrap();
        w.write_string(b"aes128-gcm@openssh.com").unwrap();
        w.write_string(b"aes128-gcm@openssh.com").unwrap();
        w.write_string(b"none").unwrap();
        w.write_string(b"none").unwrap();
        w.write_string(b"none").unwrap();
        w.write_string(b"none").unwrap();
        w.write_string(b"").unwrap();
        w.write_string(b"").unwrap();
        w.write_bool(false).unwrap();
        w.write_u32(0).unwrap();
        let len = w.len();
        buf[..len].to_vec()
    }

    fn encode_client_pkt(
        payload: &[u8],
        cipher: Option<&mut AesGcmCipher>,
        sym: &mut ZkneSymCrypto<Aes128CtrDrbg>,
    ) -> Vec<u8> {
        let mut out = vec![0u8; payload.len() + 128];
        let n = encode_packet(payload, cipher, sym, &mut out).unwrap();
        out.truncate(n);
        out
    }

    fn decode_next_server_pkt(
        rx: &mut Vec<u8>,
        cipher: Option<&mut AesGcmCipher>,
        sym: &ZkneSymCrypto<Aes128CtrDrbg>,
    ) -> Option<Vec<u8>> {
        let rx_len = rx.len();
        let decoded = decode_packet_in_place(rx, rx_len, cipher, sym).unwrap()?;
        let payload = rx[decoded.payload_start..decoded.payload_end].to_vec();
        rx.drain(..decoded.consumed);
        Some(payload)
    }

    fn build_ed25519_pubkey_blob(pk: &[u8; 32]) -> Vec<u8> {
        let mut buf = [0u8; 64];
        let mut w = Writer::new(&mut buf);
        w.write_string(b"ssh-ed25519").unwrap();
        w.write_string(pk).unwrap();
        let len = w.len();
        buf[..len].to_vec()
    }

    #[test]
    fn command_handler_dispatches_status_stats_help_empty_and_unknown() {
        let mut snapshots = CachedStatusSnapshots::new();
        let metrics = ServerMetrics {
            uptime_ms: 42_000,
            active_conns: 3,
            max_conns: 128,
            ..ServerMetrics::default()
        };
        let hw = HwStatusInput::const_default();
        snapshots.force_refresh(42_000, &metrics, &hw);

        let mut handler = BaoSshCommandHandler::from_snapshots(&snapshots);
        let mut out = [0u8; 4096];

        // 1. "status" with surrounding ASCII whitespace.
        let SshExecResult::Inline { len, exit_code } =
            handler.exec_command("ops", "  status \r\n", &mut out);
        assert_eq!(exit_code, 0);
        assert_eq!(&out[..len], snapshots.text_body());

        // 2. "stats" appends trailing '\n'.
        let SshExecResult::Inline { len, exit_code } =
            handler.exec_command("ops", "\tstats ", &mut out);
        assert_eq!(exit_code, 0);
        assert!(out[..len].ends_with(b"\n"));
        assert_eq!(&out[..len - 1], snapshots.json_body());

        // 3. "stats" does not double trailing '\n' when already newline-terminated.
        let mut nl_handler = BaoSshCommandHandler::new(b"ok\n", b"{\"ok\":true}\n");
        let SshExecResult::Inline { len, exit_code } =
            nl_handler.exec_command("ops", "stats", &mut out);
        assert_eq!(exit_code, 0);
        assert_eq!(&out[..len], b"{\"ok\":true}\n");

        // 4. "help" returns exit 0.
        let SshExecResult::Inline { len, exit_code } =
            handler.exec_command("ops", "help", &mut out);
        assert_eq!(exit_code, 0);
        let help_str = core::str::from_utf8(&out[..len]).unwrap();
        assert!(help_str.contains("status"));
        assert!(help_str.contains("stats"));
        assert!(help_str.contains("help"));

        // 5. Empty/whitespace command returns help with exit 2.
        let SshExecResult::Inline { len, exit_code } =
            handler.exec_command("ops", "  \t\r\n ", &mut out);
        assert_eq!(exit_code, 2);
        assert_eq!(&out[..len], HELP_TEXT);

        // 6. Unknown command returns exit 127.
        let SshExecResult::Inline { len, exit_code } =
            handler.exec_command("ops", "reboot", &mut out);
        assert_eq!(exit_code, 127);
        assert_eq!(&out[..len], UNKNOWN_CMD_TEXT);

        // 7. Tiny output buffer truncates cleanly without panicking.
        let mut tiny = [0u8; 8];
        let SshExecResult::Inline { len, exit_code } =
            handler.exec_command("ops", "status", &mut tiny);
        assert_eq!(exit_code, 0);
        assert_eq!(len, 8);
        assert_eq!(&tiny[..len], &snapshots.text_body()[..8]);
    }

    #[test]
    fn rejects_zero_seed_and_replies_to_arp() {
        let bad_cfg = BaoSshConfig::default();
        assert!(matches!(
            BaoSshServer::new(bad_cfg, &[]),
            Err(ConfigError::ZeroRandomSeed)
        ));

        let cfg = BaoSshConfig::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, 0xCAFE_BABE_0001);
        let mut srv = BaoSshServer::new(cfg, &[]).expect("valid ssh server");
        assert_eq!(srv.active_sessions(), 0);
        assert!(!srv.has_pending_work());

        let (mut x25519, mut signer, mut sym) = make_test_crypto();
        let mut handler = BaoSshCommandHandler::new(b"status\n", b"{}");
        let mut net = MockNet::new();

        // Feed ARP request for DEVICE_IP -> expect ARP reply from FastTcpPool.
        net.rx
            .push_back(build_arp_request(CLIENT_MAC, CLIENT_IP, DEVICE_IP));
        let step = srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 10, b"", &mut handler);
        assert_eq!(step.rx_frames, 1);
        assert_eq!(srv.tcp_counters().rx_arp_replies, 1);
        assert_eq!(net.tx.len(), 1);
        assert!(is_arp_reply(&net.tx[0]));

        // With `suppress_arp_reply = true`, duplicate ARP replies are suppressed on TX.
        let mut sup_cfg = cfg;
        sup_cfg.suppress_arp_reply = true;
        let mut sup_srv = BaoSshServer::new(sup_cfg, &[]).expect("valid ssh server");
        let mut net2 = MockNet::new();
        net2.rx
            .push_back(build_arp_request(CLIENT_MAC, CLIENT_IP, DEVICE_IP));
        let _ = sup_srv.poll_step(
            &mut net2,
            &mut x25519,
            &mut signer,
            &mut sym,
            20,
            b"",
            &mut handler,
        );
        assert!(net2.tx.is_empty());
    }

    #[test]
    fn full_end_to_end_ssh2_kex_banner_ed25519_auth_and_exec_over_fast_tcp() {
        let mut snapshots = CachedStatusSnapshots::new();
        let metrics = ServerMetrics {
            uptime_ms: 123_456,
            active_conns: 7,
            max_conns: 128,
            requests_total: 999,
            ..ServerMetrics::default()
        };
        let hw = HwStatusInput::const_default();
        snapshots.force_refresh(123_456, &metrics, &hw);

        let mut banner_buf = [0u8; 768];
        let banner_len =
            render_ssh_userauth_banner("bao.local", snapshots.text_body(), &mut banner_buf)
                .expect("banner fits");
        let live_banner = &banner_buf[..banner_len];

        let auth_keys = [AuthorizedKey::Ed25519(TEST_ED25519_PK_BASEPOINT)];
        let cfg = BaoSshConfig::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, 0x1234_5678_9ABC);
        let mut srv = BaoSshServer::new(cfg, &auth_keys).expect("ssh server init");
        let (mut x25519, mut signer, mut sym) = make_test_crypto();
        let mut handler = BaoSshCommandHandler::from_snapshots(&snapshots);
        let mut net = MockNet::new();
        let mut now_ms = 100u64;

        let mut run_cmd = |src_port: u16, cmd: &str| -> (Vec<u8>, u32, Vec<u8>) {
            let mut client = MockTcpClient::new(src_port, 0x1000_0000 + u32::from(src_port));

            // 1. TCP 3-way handshake.
            client.send_syn(&mut net);
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
            assert!(client.absorb_server_tx(&mut net));
            client.send_ack(&mut net);
            now_ms += 5;
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
            assert_eq!(srv.active_sessions(), 1);

            // 2. Parse server version banner + KEXINIT.
            let nl = client.rx_stream.iter().position(|&b| b == b'\n').expect("server banner");
            let v_s = client.rx_stream[..nl].strip_suffix(b"\r").unwrap().to_vec();
            assert_eq!(v_s.as_slice(), SERVER_VERSION);
            client.rx_stream.drain(..=nl);
            let i_s = decode_next_server_pkt(&mut client.rx_stream, None, &sym)
                .expect("server KEXINIT");
            assert_eq!(i_s[0], SSH_MSG_KEXINIT);

            // 3. Send client version banner + KEXINIT + KEX_ECDH_INIT.
            let v_c = b"SSH-2.0-BaoTestClient_1.0";
            let c_cookie = [0x42u8; 16];
            let i_c = build_client_kexinit(&c_cookie);
            let c_sk = StaticSecret::from([0x55u8; 32]);
            let q_c = PublicKey::from(&c_sk).to_bytes();
            let mut ecdh_init = [0u8; 64];
            let ecdh_len = {
                let mut w = Writer::new(&mut ecdh_init);
                w.write_u8(SSH_MSG_KEX_ECDH_INIT).unwrap();
                w.write_string(&q_c).unwrap();
                w.len()
            };
            let mut flight1 = Vec::new();
            flight1.extend_from_slice(v_c);
            flight1.extend_from_slice(b"\r\n");
            flight1.extend_from_slice(&encode_client_pkt(&i_c, None, &mut sym));
            flight1.extend_from_slice(&encode_client_pkt(&ecdh_init[..ecdh_len], None, &mut sym));
            client.send_data(&mut net, &flight1);

            now_ms += 5;
            for _ in 0..4 {
                srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
                if client.absorb_server_tx(&mut net) {
                    client.send_ack(&mut net);
                }
            }

            // 4. Parse KEX_ECDH_REPLY + server NEWKEYS, compute exchange hash H & session keys.
            let reply = decode_next_server_pkt(&mut client.rx_stream, None, &sym)
                .expect("KEX_ECDH_REPLY");
            assert_eq!(reply[0], SSH_MSG_KEX_ECDH_REPLY);
            let mut r = Reader::new(&reply[1..]);
            let k_s = r.read_string().unwrap();
            let q_s = r.read_string().unwrap();
            let _sig = r.read_string().unwrap();
            assert_eq!(q_s.len(), 32);

            let srv_newkeys = decode_next_server_pkt(&mut client.rx_stream, None, &sym)
                .expect("server NEWKEYS");
            assert_eq!(srv_newkeys, vec![SSH_MSG_NEWKEYS]);

            let mut q_s_arr = [0u8; 32];
            q_s_arr.copy_from_slice(q_s);
            let shared_k = c_sk.diffie_hellman(&PublicKey::from(q_s_arr)).to_bytes();

            let mut hasher = bao_traits::sha256::Sha256::new();
            hash_ssh_string(&mut hasher, v_c);
            hash_ssh_string(&mut hasher, SERVER_VERSION);
            hash_ssh_string(&mut hasher, &i_c);
            hash_ssh_string(&mut hasher, &i_s);
            hash_ssh_string(&mut hasher, k_s);
            hash_ssh_string(&mut hasher, &q_c);
            hash_ssh_string(&mut hasher, &q_s_arr);
            hash_ssh_mpint(&mut hasher, &shared_k);
            let session_id = hasher.finalize_clone();

            // Note: server `tx` is client `rx`, server `rx` is client `tx`!
            let derived = derive_ciphers(&shared_k, &session_id, &session_id, &sym);
            let mut c_tx = derived.rx;
            let mut c_rx = derived.tx;

            // 5. Send client NEWKEYS (cleartext) + encrypted SERVICE_REQUEST("ssh-userauth").
            let mut svc_req = [0u8; 32];
            let svc_len = {
                let mut w = Writer::new(&mut svc_req);
                w.write_u8(SSH_MSG_SERVICE_REQUEST).unwrap();
                w.write_string(b"ssh-userauth").unwrap();
                w.len()
            };
            let mut flight2 = encode_client_pkt(&[SSH_MSG_NEWKEYS], None, &mut sym);
            flight2.extend_from_slice(&encode_client_pkt(&svc_req[..svc_len], Some(&mut c_tx), &mut sym));
            client.send_data(&mut net, &flight2);

            now_ms += 5;
            for _ in 0..3 {
                srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
                if client.absorb_server_tx(&mut net) {
                    client.send_ack(&mut net);
                }
            }

            let svc_acc = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym)
                .expect("SERVICE_ACCEPT");
            assert_eq!(svc_acc[0], SSH_MSG_SERVICE_ACCEPT);

            // Expect live RFC 4252 §5.4 SSH_MSG_USERAUTH_BANNER right after SERVICE_ACCEPT!
            let banner_pkt = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym)
                .expect("USERAUTH_BANNER");
            assert_eq!(banner_pkt[0], SSH_MSG_USERAUTH_BANNER);
            let mut br = Reader::new(&banner_pkt[1..]);
            let got_banner = br.read_string().unwrap().to_vec();

            // 6. Probe unauthorized key -> USERAUTH_FAILURE, then authorized key -> USERAUTH_PK_OK.
            let bad_blob = build_ed25519_pubkey_blob(&[0x01; 32]);
            let good_blob = build_ed25519_pubkey_blob(&TEST_ED25519_PK_BASEPOINT);
            let mut probe_bad = [0u8; 128];
            let pb_len = {
                let mut w = Writer::new(&mut probe_bad);
                w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
                w.write_string(b"admin").unwrap();
                w.write_string(b"ssh-connection").unwrap();
                w.write_string(b"publickey").unwrap();
                w.write_bool(false).unwrap();
                w.write_string(b"ssh-ed25519").unwrap();
                w.write_string(&bad_blob).unwrap();
                w.len()
            };
            let mut probe_good = [0u8; 128];
            let pg_len = {
                let mut w = Writer::new(&mut probe_good);
                w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
                w.write_string(b"admin").unwrap();
                w.write_string(b"ssh-connection").unwrap();
                w.write_string(b"publickey").unwrap();
                w.write_bool(false).unwrap();
                w.write_string(b"ssh-ed25519").unwrap();
                w.write_string(&good_blob).unwrap();
                w.len()
            };
            let mut flight3 = encode_client_pkt(&probe_bad[..pb_len], Some(&mut c_tx), &mut sym);
            flight3.extend_from_slice(&encode_client_pkt(
                &probe_good[..pg_len],
                Some(&mut c_tx),
                &mut sym,
            ));
            client.send_data(&mut net, &flight3);
            now_ms += 5;
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
            let fail_pkt = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym)
                .expect("USERAUTH_FAILURE");
            assert_eq!(fail_pkt[0], SSH_MSG_USERAUTH_FAILURE);
            let pk_ok = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym)
                .expect("USERAUTH_PK_OK");
            assert_eq!(pk_ok[0], SSH_MSG_USERAUTH_PK_OK);

            // 7. Signed Ed25519 USERAUTH_REQUEST -> USERAUTH_SUCCESS!
            let sid_len = 32u32.to_be_bytes();
            let msg_byte = [SSH_MSG_USERAUTH_REQUEST];
            let user_len = 5u32.to_be_bytes();
            let svc_len_b = 14u32.to_be_bytes();
            let meth_len = 9u32.to_be_bytes();
            let true_b = [1u8];
            let alg_len = 11u32.to_be_bytes();
            let blob_len = (good_blob.len() as u32).to_be_bytes();
            let raw_sig = test_sign_ed25519_basepoint(&[
                &sid_len,
                &session_id,
                &msg_byte,
                &user_len,
                b"admin",
                &svc_len_b,
                b"ssh-connection",
                &meth_len,
                b"publickey",
                &true_b,
                &alg_len,
                b"ssh-ed25519",
                &blob_len,
                &good_blob,
            ]);
            let mut sig_blob = [0u8; 96];
            let sig_blob_len = {
                let mut w = Writer::new(&mut sig_blob);
                w.write_string(b"ssh-ed25519").unwrap();
                w.write_string(&raw_sig).unwrap();
                w.len()
            };
            let mut auth_req = [0u8; 256];
            let ar_len = {
                let mut w = Writer::new(&mut auth_req);
                w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
                w.write_string(b"admin").unwrap();
                w.write_string(b"ssh-connection").unwrap();
                w.write_string(b"publickey").unwrap();
                w.write_bool(true).unwrap();
                w.write_string(b"ssh-ed25519").unwrap();
                w.write_string(&good_blob).unwrap();
                w.write_string(&sig_blob[..sig_blob_len]).unwrap();
                w.len()
            };
            client.send_data(&mut net, &encode_client_pkt(&auth_req[..ar_len], Some(&mut c_tx), &mut sym));
            now_ms += 5;
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
            let auth_ok = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym)
                .expect("USERAUTH_SUCCESS");
            assert_eq!(auth_ok, vec![SSH_MSG_USERAUTH_SUCCESS]);

            // 8. CHANNEL_OPEN("session") + CHANNEL_REQUEST("exec", cmd).
            let mut ch_open = [0u8; 64];
            let co_len = {
                let mut w = Writer::new(&mut ch_open);
                w.write_u8(SSH_MSG_CHANNEL_OPEN).unwrap();
                w.write_string(b"session").unwrap();
                w.write_u32(7).unwrap();
                w.write_u32(65_536).unwrap();
                w.write_u32(4_096).unwrap();
                w.len()
            };
            let mut ch_exec = [0u8; 128];
            let ce_len = {
                let mut w = Writer::new(&mut ch_exec);
                w.write_u8(SSH_MSG_CHANNEL_REQUEST).unwrap();
                w.write_u32(0).unwrap();
                w.write_string(b"exec").unwrap();
                w.write_bool(true).unwrap();
                w.write_string(cmd.as_bytes()).unwrap();
                w.len()
            };
            let mut flight4 = encode_client_pkt(&ch_open[..co_len], Some(&mut c_tx), &mut sym);
            flight4.extend_from_slice(&encode_client_pkt(&ch_exec[..ce_len], Some(&mut c_tx), &mut sym));
            client.send_data(&mut net, &flight4);

            let mut stdout = Vec::new();
            let mut exit_code = u32::MAX;
            let mut saw_ch_open_ok = false;
            let mut saw_ch_success = false;
            let mut saw_eof = false;
            let mut saw_ch_close = false;

            for _ in 0..8 {
                now_ms += 5;
                srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
                if client.absorb_server_tx(&mut net) {
                    client.send_ack(&mut net);
                }
                while let Some(pkt) = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym) {
                    match pkt[0] {
                        SSH_MSG_CHANNEL_OPEN_CONFIRMATION => saw_ch_open_ok = true,
                        SSH_MSG_CHANNEL_SUCCESS => saw_ch_success = true,
                        SSH_MSG_CHANNEL_DATA => {
                            let mut dr = Reader::new(&pkt[1..]);
                            let _recip = dr.read_u32().unwrap();
                            stdout.extend_from_slice(dr.read_string().unwrap());
                        }
                        SSH_MSG_CHANNEL_REQUEST => {
                            let mut rr = Reader::new(&pkt[1..]);
                            let _recip = rr.read_u32().unwrap();
                            let rtype = rr.read_string().unwrap();
                            let _want = rr.read_bool().unwrap();
                            if rtype == b"exit-status" {
                                exit_code = rr.read_u32().unwrap();
                            }
                        }
                        SSH_MSG_CHANNEL_EOF => saw_eof = true,
                        SSH_MSG_CHANNEL_CLOSE => saw_ch_close = true,
                        _ => {}
                    }
                }
                if saw_ch_close {
                    break;
                }
            }
            assert!(saw_ch_open_ok && saw_ch_success && saw_eof && saw_ch_close);

            // 9. Client replies with CHANNEL_CLOSE + TCP FIN -> clean session drop & TCP teardown.
            let mut ch_close = [0u8; 8];
            let cc_len = {
                let mut w = Writer::new(&mut ch_close);
                w.write_u8(SSH_MSG_CHANNEL_CLOSE).unwrap();
                w.write_u32(0).unwrap();
                w.len()
            };
            client.send_data(&mut net, &encode_client_pkt(&ch_close[..cc_len], Some(&mut c_tx), &mut sym));
            client.send_fin(&mut net);
            for _ in 0..4 {
                now_ms += 5;
                srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, now_ms, live_banner, &mut handler);
                if client.absorb_server_tx(&mut net) {
                    client.send_ack(&mut net);
                }
            }
            assert!(client.saw_fin, "expected clean TCP FIN from server");
            assert_eq!(srv.active_sessions(), 0, "session must drop + zeroize immediately");

            (stdout, exit_code, got_banner)
        };

        let (out_status, rc_status, got_banner) = run_cmd(50_001, "status");
        assert_eq!(rc_status, 0);
        assert_eq!(got_banner.as_slice(), live_banner);
        assert_eq!(out_status.as_slice(), snapshots.text_body());

        let (out_stats, rc_stats, _) = run_cmd(50_002, "stats");
        assert_eq!(rc_stats, 0);
        assert!(out_stats.ends_with(b"\n"));
        assert_eq!(&out_stats[..out_stats.len() - 1], snapshots.json_body());

        let (out_bad, rc_bad, _) = run_cmd(50_003, "rm -rf /");
        assert_eq!(rc_bad, 127);
        assert_eq!(out_bad.as_slice(), UNKNOWN_CMD_TEXT);

        assert_eq!(srv.stats().connections_accepted, 3);
        assert_eq!(srv.stats().connections_authenticated, 3);
        assert_eq!(srv.stats().connections_closed_clean, 3);
    }

    #[test]
    fn pre_auth_slowloris_aborted_at_10s_even_with_trickling_bytes() {
        let cfg = BaoSshConfig::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, 0xAAAA_0001);
        let mut srv = BaoSshServer::new(cfg, &[]).expect("ssh server");
        let (mut x25519, mut signer, mut sym) = make_test_crypto();
        let mut handler = BaoSshCommandHandler::new(b"ok\n", b"{}");
        let mut net = MockNet::new();
        let mut client = MockTcpClient::new(51_001, 0x2000_0000);

        // Complete TCP 3WHS at t = 1_000 ms.
        client.send_syn(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 1_000, b"", &mut handler);
        assert!(client.absorb_server_tx(&mut net));
        client.send_ack(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 1_000, b"", &mut handler);
        if client.absorb_server_tx(&mut net) {
            client.send_ack(&mut net);
        }
        assert_eq!(srv.active_sessions(), 1);

        // Slowloris trickle: 1 byte of "SSH-2.0-" every 1 s up to t = 10_999 ms (< 10 s elapsed).
        let drip = b"SSH-2.0-slow";
        for (i, &b) in drip.iter().take(9).enumerate() {
            let t = 1_000 + ((i as u64 + 1) * 1_000);
            client.send_data(&mut net, &[b]);
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, t, b"", &mut handler);
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
            assert_eq!(srv.active_sessions(), 1, "still within 10 s pre-auth window at t={t}");
        }

        // At t = 11_000 ms (exact 10_000 ms wall-clock since connect), Slowloris slot is RSTed!
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 11_000, b"", &mut handler);
        let _ = client.absorb_server_tx(&mut net);
        assert!(client.saw_rst, "expected RST on 10 s pre-auth Slowloris timeout");
        assert_eq!(srv.active_sessions(), 0);
        assert_eq!(srv.active_tcp_conns(), 0);
    }

    #[test]
    fn post_auth_idle_timeout_aborts_at_15s_and_cancels_pending_crypto_on_rst() {
        let auth_keys = [AuthorizedKey::Ed25519(TEST_ED25519_PK_BASEPOINT)];
        let cfg = BaoSshConfig::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, 0xBBBB_0002);
        let mut srv = BaoSshServer::new(cfg, &auth_keys).expect("ssh server");
        let (mut x25519, mut signer, mut sym) = make_test_crypto();
        let mut handler = BaoSshCommandHandler::new(b"ok\n", b"{}");
        let mut net = MockNet::new();

        // Part A: Peer RST mid-KEX cancels pending async X25519 job cleanly!
        x25519.hold_pending = true;
        let mut c1 = MockTcpClient::new(52_001, 0x3000_0000);
        c1.send_syn(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 100, b"", &mut handler);
        assert!(c1.absorb_server_tx(&mut net));
        c1.send_ack(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 100, b"", &mut handler);
        let _ = c1.absorb_server_tx(&mut net);

        let i_c = build_client_kexinit(&[0x77; 16]);
        let mut ecdh_init = [0u8; 64];
        let ecdh_len = {
            let mut w = Writer::new(&mut ecdh_init);
            w.write_u8(SSH_MSG_KEX_ECDH_INIT).unwrap();
            w.write_string(&[0x09; 32]).unwrap();
            w.len()
        };
        let mut msg = b"SSH-2.0-CancelTest\r\n".to_vec();
        msg.extend_from_slice(&encode_client_pkt(&i_c, None, &mut sym));
        msg.extend_from_slice(&encode_client_pkt(&ecdh_init[..ecdh_len], None, &mut sym));
        c1.send_data(&mut net, &msg);

        let step = srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 110, b"", &mut handler);
        assert!(step.pending_crypto, "expected PendingCrypto while X25519 held");
        assert_eq!(x25519.queue_depth(), 1);

        // Peer sends TCP RST -> X25519 job MUST be canceled immediately!
        c1.send_rst(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 120, b"", &mut handler);
        assert_eq!(x25519.canceled, 1);
        assert_eq!(x25519.queue_depth(), 0);
        assert_eq!(srv.active_sessions(), 0);

        // Part B: 4 concurrent slots accepted; 5th SYN dropped cleanly while all 4 are active.
        x25519.hold_pending = false;
        let mut clients = Vec::new();
        for i in 0..SSH_MAX_CONNS {
            let mut c = MockTcpClient::new(53_000 + i as u16, 0x4000_0000 + (i as u32) * 1000);
            c.send_syn(&mut net);
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 500, b"", &mut handler);
            assert!(c.absorb_server_tx(&mut net));
            c.send_ack(&mut net);
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 500, b"", &mut handler);
            let _ = c.absorb_server_tx(&mut net);
            clients.push(c);
        }
        assert_eq!(srv.active_sessions(), SSH_MAX_CONNS);

        // 5th client SYN is dropped cleanly (pool full).
        let mut c5 = MockTcpClient::new(53_999, 0x5000_0000);
        c5.send_syn(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 510, b"", &mut handler);
        assert!(!c5.absorb_server_tx(&mut net));
        assert_eq!(srv.active_sessions(), SSH_MAX_CONNS);
        assert_eq!(srv.tcp_counters().syn_dropped_overload, 1);

        // Drop all 4 via shutdown helper -> 0 sessions.
        srv.shutdown(&mut x25519, &mut signer);
        assert_eq!(srv.active_sessions(), 0);
        assert_eq!(srv.active_tcp_conns(), 0);
    }

    #[test]
    fn post_auth_idle_reaps_after_15s() {
        let auth_keys = [AuthorizedKey::Ed25519(TEST_ED25519_PK_BASEPOINT)];
        let cfg = BaoSshConfig::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, 0xCCCC_0003);
        let mut srv = BaoSshServer::new(cfg, &auth_keys).expect("ssh server");
        let (mut x25519, mut signer, mut sym) = make_test_crypto();
        let mut handler = BaoSshCommandHandler::new(b"ok\n", b"{}");
        let mut net = MockNet::new();
        let mut client = MockTcpClient::new(54_001, 0x6000_0000);

        // Establish TCP + SSH KEX + Ed25519 Auth at t = 200 ms.
        client.send_syn(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 200, b"", &mut handler);
        assert!(client.absorb_server_tx(&mut net));
        client.send_ack(&mut net);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 200, b"", &mut handler);
        if client.absorb_server_tx(&mut net) {
            client.send_ack(&mut net);
        }

        let nl = client.rx_stream.iter().position(|&b| b == b'\n').unwrap();
        client.rx_stream.drain(..=nl);
        let i_s = decode_next_server_pkt(&mut client.rx_stream, None, &sym).unwrap();
        let v_c = b"SSH-2.0-IdleTest";
        let i_c = build_client_kexinit(&[0x99; 16]);
        let c_sk = StaticSecret::from([0x66; 32]);
        let q_c = PublicKey::from(&c_sk).to_bytes();
        let mut ecdh_init = [0u8; 64];
        let ecdh_len = {
            let mut w = Writer::new(&mut ecdh_init);
            w.write_u8(SSH_MSG_KEX_ECDH_INIT).unwrap();
            w.write_string(&q_c).unwrap();
            w.len()
        };
        let mut flight = Vec::new();
        flight.extend_from_slice(v_c);
        flight.extend_from_slice(b"\r\n");
        flight.extend_from_slice(&encode_client_pkt(&i_c, None, &mut sym));
        flight.extend_from_slice(&encode_client_pkt(&ecdh_init[..ecdh_len], None, &mut sym));
        client.send_data(&mut net, &flight);

        for _ in 0..4 {
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 210, b"", &mut handler);
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
        }
        let reply = decode_next_server_pkt(&mut client.rx_stream, None, &sym).unwrap();
        let mut r = Reader::new(&reply[1..]);
        let k_s = r.read_string().unwrap();
        let q_s = r.read_string().unwrap();
        let mut q_s_arr = [0u8; 32];
        q_s_arr.copy_from_slice(q_s);
        let _ = decode_next_server_pkt(&mut client.rx_stream, None, &sym).unwrap(); // NEWKEYS
        let shared_k = c_sk.diffie_hellman(&PublicKey::from(q_s_arr)).to_bytes();
        let mut hasher = bao_traits::sha256::Sha256::new();
        hash_ssh_string(&mut hasher, v_c);
        hash_ssh_string(&mut hasher, SERVER_VERSION);
        hash_ssh_string(&mut hasher, &i_c);
        hash_ssh_string(&mut hasher, &i_s);
        hash_ssh_string(&mut hasher, k_s);
        hash_ssh_string(&mut hasher, &q_c);
        hash_ssh_string(&mut hasher, &q_s_arr);
        hash_ssh_mpint(&mut hasher, &shared_k);
        let session_id = hasher.finalize_clone();
        let derived = derive_ciphers(&shared_k, &session_id, &session_id, &sym);
        let mut c_tx = derived.rx;
        let mut c_rx = derived.tx;

        let mut svc_req = [0u8; 32];
        let svc_len = {
            let mut w = Writer::new(&mut svc_req);
            w.write_u8(SSH_MSG_SERVICE_REQUEST).unwrap();
            w.write_string(b"ssh-userauth").unwrap();
            w.len()
        };
        let good_blob = build_ed25519_pubkey_blob(&TEST_ED25519_PK_BASEPOINT);
        let sid_len = 32u32.to_be_bytes();
        let msg_byte = [SSH_MSG_USERAUTH_REQUEST];
        let user_len = 5u32.to_be_bytes();
        let svc_len_b = 14u32.to_be_bytes();
        let meth_len = 9u32.to_be_bytes();
        let true_b = [1u8];
        let alg_len = 11u32.to_be_bytes();
        let blob_len = (good_blob.len() as u32).to_be_bytes();
        let raw_sig = test_sign_ed25519_basepoint(&[
            &sid_len,
            &session_id,
            &msg_byte,
            &user_len,
            b"admin",
            &svc_len_b,
            b"ssh-connection",
            &meth_len,
            b"publickey",
            &true_b,
            &alg_len,
            b"ssh-ed25519",
            &blob_len,
            &good_blob,
        ]);
        let mut sig_blob = [0u8; 96];
        let sig_blob_len = {
            let mut w = Writer::new(&mut sig_blob);
            w.write_string(b"ssh-ed25519").unwrap();
            w.write_string(&raw_sig).unwrap();
            w.len()
        };
        let mut auth_req = [0u8; 256];
        let ar_len = {
            let mut w = Writer::new(&mut auth_req);
            w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
            w.write_string(b"admin").unwrap();
            w.write_string(b"ssh-connection").unwrap();
            w.write_string(b"publickey").unwrap();
            w.write_bool(true).unwrap();
            w.write_string(b"ssh-ed25519").unwrap();
            w.write_string(&good_blob).unwrap();
            w.write_string(&sig_blob[..sig_blob_len]).unwrap();
            w.len()
        };
        let mut f2 = encode_client_pkt(&[SSH_MSG_NEWKEYS], None, &mut sym);
        f2.extend_from_slice(&encode_client_pkt(&svc_req[..svc_len], Some(&mut c_tx), &mut sym));
        f2.extend_from_slice(&encode_client_pkt(&auth_req[..ar_len], Some(&mut c_tx), &mut sym));
        client.send_data(&mut net, &f2);

        for _ in 0..3 {
            srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 220, b"", &mut handler);
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
        }
        let _ = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym).unwrap();
        let ok_pkt = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym).unwrap();
        assert_eq!(ok_pkt, vec![SSH_MSG_USERAUTH_SUCCESS]);
        assert_eq!(srv.stats().connections_authenticated, 1);

        // Stay completely idle past 10 s (proves pre-auth timeout no longer applies!), up to 15_219 ms.
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 12_000, b"", &mut handler);
        assert_eq!(srv.active_sessions(), 1);
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 15_219, b"", &mut handler);
        assert_eq!(srv.active_sessions(), 1);

        // At t = 15_220 ms (15_000 ms idle post-auth), cleanly aborted with RST!
        srv.poll_step(&mut net, &mut x25519, &mut signer, &mut sym, 15_220, b"", &mut handler);
        let _ = client.absorb_server_tx(&mut net);
        assert!(client.saw_rst, "expected RST on 15 s post-auth idle timeout");
        assert_eq!(srv.active_sessions(), 0);
        assert_eq!(srv.active_tcp_conns(), 0);
    }

    #[test]
    fn sftp_v3_init_open_write_close_tmp_file_over_poll_step_full() {
        use bao_sftp::sftp::{
            SFTP_VERSION, SSH_FX_OK, SSH_FXF_CREAT, SSH_FXF_TRUNC, SSH_FXF_WRITE, SSH_FXP_CLOSE,
            SSH_FXP_HANDLE, SSH_FXP_INIT, SSH_FXP_OPEN, SSH_FXP_STATUS, SSH_FXP_VERSION,
            SSH_FXP_WRITE,
        };
        use bao_sftp::{RRAM_FS_BASE, RRAM_FS_LEN};
        use bao1x_rram_vault::{RramRegion, SimRram};

        let sim = SimRram::new_bao1x_vault();
        let region: RramRegion<RRAM_FS_BASE, RRAM_FS_LEN, SimRram> =
            RramRegion::new_user_data(sim);
        let mut vfs = BaoVfs::mount(region, 16 * 1024).expect("mount VFS");

        let auth_keys = [AuthorizedKey::Ed25519(TEST_ED25519_PK_BASEPOINT)];
        let cfg = BaoSshConfig::new(DEVICE_IP, DEVICE_PREFIX_LEN, DEVICE_MAC, 0xDDDD_0004);
        let mut srv = BaoSshServer::new(cfg, &auth_keys).expect("ssh server");
        let (mut x25519, mut signer, mut sym) = make_test_crypto();
        let mut handler = BaoSshCommandHandler::new(b"ok\n", b"{}");
        let mut net = MockNet::new();
        let mut client = MockTcpClient::new(55_001, 0x7000_0000);
        let mut now_ms = 300u64;
        let now_unix_s = 1_700_000_123u32;

        // 1. TCP 3WHS + SSH KEX + Ed25519 Auth.
        client.send_syn(&mut net);
        srv.poll_step_full(
            &mut net,
            &mut x25519,
            &mut signer,
            &mut sym,
            None::<&mut NoMlkem768>,
            false,
            Some(&mut vfs),
            now_ms,
            now_unix_s,
            b"",
            &mut handler,
        );
        assert!(client.absorb_server_tx(&mut net));
        client.send_ack(&mut net);
        now_ms += 5;
        srv.poll_step_full(
            &mut net,
            &mut x25519,
            &mut signer,
            &mut sym,
            None::<&mut NoMlkem768>,
            false,
            Some(&mut vfs),
            now_ms,
            now_unix_s,
            b"",
            &mut handler,
        );
        if client.absorb_server_tx(&mut net) {
            client.send_ack(&mut net);
        }

        let nl = client.rx_stream.iter().position(|&b| b == b'\n').unwrap();
        client.rx_stream.drain(..=nl);
        let i_s = decode_next_server_pkt(&mut client.rx_stream, None, &sym).unwrap();
        let v_c = b"SSH-2.0-SftpTest";
        let i_c = build_client_kexinit(&[0x5A; 16]);
        let c_sk = StaticSecret::from([0x77; 32]);
        let q_c = PublicKey::from(&c_sk).to_bytes();
        let mut ecdh_init = [0u8; 64];
        let ecdh_len = {
            let mut w = Writer::new(&mut ecdh_init);
            w.write_u8(SSH_MSG_KEX_ECDH_INIT).unwrap();
            w.write_string(&q_c).unwrap();
            w.len()
        };
        let mut flight = Vec::new();
        flight.extend_from_slice(v_c);
        flight.extend_from_slice(b"\r\n");
        flight.extend_from_slice(&encode_client_pkt(&i_c, None, &mut sym));
        flight.extend_from_slice(&encode_client_pkt(&ecdh_init[..ecdh_len], None, &mut sym));
        client.send_data(&mut net, &flight);

        for _ in 0..4 {
            now_ms += 5;
            srv.poll_step_full(
                &mut net,
                &mut x25519,
                &mut signer,
                &mut sym,
                None::<&mut NoMlkem768>,
                false,
                Some(&mut vfs),
                now_ms,
                now_unix_s,
                b"",
                &mut handler,
            );
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
        }
        let reply = decode_next_server_pkt(&mut client.rx_stream, None, &sym).unwrap();
        let mut r = Reader::new(&reply[1..]);
        let k_s = r.read_string().unwrap();
        let q_s = r.read_string().unwrap();
        let mut q_s_arr = [0u8; 32];
        q_s_arr.copy_from_slice(q_s);
        let _ = decode_next_server_pkt(&mut client.rx_stream, None, &sym).unwrap();
        let shared_k = c_sk.diffie_hellman(&PublicKey::from(q_s_arr)).to_bytes();
        let mut hasher = bao_traits::sha256::Sha256::new();
        hash_ssh_string(&mut hasher, v_c);
        hash_ssh_string(&mut hasher, SERVER_VERSION);
        hash_ssh_string(&mut hasher, &i_c);
        hash_ssh_string(&mut hasher, &i_s);
        hash_ssh_string(&mut hasher, k_s);
        hash_ssh_string(&mut hasher, &q_c);
        hash_ssh_string(&mut hasher, &q_s_arr);
        hash_ssh_mpint(&mut hasher, &shared_k);
        let session_id = hasher.finalize_clone();
        let derived = derive_ciphers(&shared_k, &session_id, &session_id, &sym);
        let mut c_tx = derived.rx;
        let mut c_rx = derived.tx;

        let mut svc_req = [0u8; 32];
        let svc_len = {
            let mut w = Writer::new(&mut svc_req);
            w.write_u8(SSH_MSG_SERVICE_REQUEST).unwrap();
            w.write_string(b"ssh-userauth").unwrap();
            w.len()
        };
        let good_blob = build_ed25519_pubkey_blob(&TEST_ED25519_PK_BASEPOINT);
        let sid_len = 32u32.to_be_bytes();
        let msg_byte = [SSH_MSG_USERAUTH_REQUEST];
        let user_len = 5u32.to_be_bytes();
        let svc_len_b = 14u32.to_be_bytes();
        let meth_len = 9u32.to_be_bytes();
        let true_b = [1u8];
        let alg_len = 11u32.to_be_bytes();
        let blob_len = (good_blob.len() as u32).to_be_bytes();
        let raw_sig = test_sign_ed25519_basepoint(&[
            &sid_len,
            &session_id,
            &msg_byte,
            &user_len,
            b"admin",
            &svc_len_b,
            b"ssh-connection",
            &meth_len,
            b"publickey",
            &true_b,
            &alg_len,
            b"ssh-ed25519",
            &blob_len,
            &good_blob,
        ]);
        let mut sig_blob = [0u8; 96];
        let sig_blob_len = {
            let mut w = Writer::new(&mut sig_blob);
            w.write_string(b"ssh-ed25519").unwrap();
            w.write_string(&raw_sig).unwrap();
            w.len()
        };
        let mut auth_req = [0u8; 256];
        let ar_len = {
            let mut w = Writer::new(&mut auth_req);
            w.write_u8(SSH_MSG_USERAUTH_REQUEST).unwrap();
            w.write_string(b"admin").unwrap();
            w.write_string(b"ssh-connection").unwrap();
            w.write_string(b"publickey").unwrap();
            w.write_bool(true).unwrap();
            w.write_string(b"ssh-ed25519").unwrap();
            w.write_string(&good_blob).unwrap();
            w.write_string(&sig_blob[..sig_blob_len]).unwrap();
            w.len()
        };
        let mut f2 = encode_client_pkt(&[SSH_MSG_NEWKEYS], None, &mut sym);
        f2.extend_from_slice(&encode_client_pkt(&svc_req[..svc_len], Some(&mut c_tx), &mut sym));
        f2.extend_from_slice(&encode_client_pkt(&auth_req[..ar_len], Some(&mut c_tx), &mut sym));
        client.send_data(&mut net, &f2);
        for _ in 0..3 {
            now_ms += 5;
            srv.poll_step_full(
                &mut net,
                &mut x25519,
                &mut signer,
                &mut sym,
                None::<&mut NoMlkem768>,
                false,
                Some(&mut vfs),
                now_ms,
                now_unix_s,
                b"",
                &mut handler,
            );
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
        }
        let _ = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym).unwrap();
        let ok_pkt = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym).unwrap();
        assert_eq!(ok_pkt, vec![SSH_MSG_USERAUTH_SUCCESS]);

        // 2. Open "session" channel + request "subsystem"("sftp").
        let mut ch_open = [0u8; 64];
        let co_len = {
            let mut w = Writer::new(&mut ch_open);
            w.write_u8(SSH_MSG_CHANNEL_OPEN).unwrap();
            w.write_string(b"session").unwrap();
            w.write_u32(1).unwrap();
            w.write_u32(65_536).unwrap();
            w.write_u32(4_096).unwrap();
            w.len()
        };
        let mut ch_sub = [0u8; 64];
        let cs_len = {
            let mut w = Writer::new(&mut ch_sub);
            w.write_u8(SSH_MSG_CHANNEL_REQUEST).unwrap();
            w.write_u32(0).unwrap();
            w.write_string(b"subsystem").unwrap();
            w.write_bool(true).unwrap();
            w.write_string(b"sftp").unwrap();
            w.len()
        };
        let mut f3 = encode_client_pkt(&ch_open[..co_len], Some(&mut c_tx), &mut sym);
        f3.extend_from_slice(&encode_client_pkt(&ch_sub[..cs_len], Some(&mut c_tx), &mut sym));
        client.send_data(&mut net, &f3);
        for _ in 0..3 {
            now_ms += 5;
            srv.poll_step_full(
                &mut net,
                &mut x25519,
                &mut signer,
                &mut sym,
                None::<&mut NoMlkem768>,
                false,
                Some(&mut vfs),
                now_ms,
                now_unix_s,
                b"",
                &mut handler,
            );
            if client.absorb_server_tx(&mut net) {
                client.send_ack(&mut net);
            }
        }
        let open_ok = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym).unwrap();
        assert_eq!(open_ok[0], SSH_MSG_CHANNEL_OPEN_CONFIRMATION);
        let sub_ok = decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym).unwrap();
        assert_eq!(sub_ok[0], SSH_MSG_CHANNEL_SUCCESS);

        // Helper to send SFTP bytes wrapped in SSH_MSG_CHANNEL_DATA and collect reply bytes.
        let mut send_sftp = |sftp_bytes: &[u8]| -> Vec<u8> {
            let mut ch_data = vec![0u8; sftp_bytes.len() + 16];
            let cd_len = {
                let mut w = Writer::new(&mut ch_data);
                w.write_u8(SSH_MSG_CHANNEL_DATA).unwrap();
                w.write_u32(0).unwrap();
                w.write_string(sftp_bytes).unwrap();
                w.len()
            };
            client.send_data(
                &mut net,
                &encode_client_pkt(&ch_data[..cd_len], Some(&mut c_tx), &mut sym),
            );
            let mut out = Vec::new();
            for _ in 0..4 {
                now_ms += 5;
                srv.poll_step_full(
                    &mut net,
                    &mut x25519,
                    &mut signer,
                    &mut sym,
                    None::<&mut NoMlkem768>,
                    false,
                    Some(&mut vfs),
                    now_ms,
                    now_unix_s,
                    b"",
                    &mut handler,
                );
                if client.absorb_server_tx(&mut net) {
                    client.send_ack(&mut net);
                }
                while let Some(pkt) =
                    decode_next_server_pkt(&mut client.rx_stream, Some(&mut c_rx), &sym)
                {
                    if pkt[0] == SSH_MSG_CHANNEL_DATA {
                        let mut dr = Reader::new(&pkt[1..]);
                        let _ = dr.read_u32().unwrap();
                        out.extend_from_slice(dr.read_string().unwrap());
                    }
                }
                if !out.is_empty() {
                    break;
                }
            }
            out
        };

        // 3. SFTP INIT(3) -> VERSION(3).
        let mut init_pkt = Vec::new();
        init_pkt.extend_from_slice(&5u32.to_be_bytes());
        init_pkt.push(SSH_FXP_INIT);
        init_pkt.extend_from_slice(&SFTP_VERSION.to_be_bytes());
        let ver_reply = send_sftp(&init_pkt);
        assert!(ver_reply.len() >= 9);
        assert_eq!(ver_reply[4], SSH_FXP_VERSION);
        assert_eq!(
            u32::from_be_bytes([ver_reply[5], ver_reply[6], ver_reply[7], ver_reply[8]]),
            SFTP_VERSION
        );

        // 4. SFTP OPEN("/tmp/hello.txt", WRITE|CREAT|TRUNC) -> HANDLE.
        let path = b"/tmp/hello.txt";
        let open_body_len = 1 + 4 + 4 + path.len() + 4 + 4;
        let mut open_pkt = Vec::new();
        open_pkt.extend_from_slice(&(open_body_len as u32).to_be_bytes());
        open_pkt.push(SSH_FXP_OPEN);
        open_pkt.extend_from_slice(&1u32.to_be_bytes()); // req_id = 1
        open_pkt.extend_from_slice(&(path.len() as u32).to_be_bytes());
        open_pkt.extend_from_slice(path);
        open_pkt.extend_from_slice(&(SSH_FXF_WRITE | SSH_FXF_CREAT | SSH_FXF_TRUNC).to_be_bytes());
        open_pkt.extend_from_slice(&0u32.to_be_bytes()); // attrs flags = 0
        let handle_reply = send_sftp(&open_pkt);
        assert_eq!(handle_reply[4], SSH_FXP_HANDLE);
        let h_len = u32::from_be_bytes([
            handle_reply[9],
            handle_reply[10],
            handle_reply[11],
            handle_reply[12],
        ]) as usize;
        let handle = handle_reply[13..13 + h_len].to_vec();

        // 5. SFTP WRITE(handle, offset=0, "hello sftp v3!\n") -> STATUS(OK).
        let payload = b"hello sftp v3!\n";
        let write_body_len = 1 + 4 + 4 + handle.len() + 8 + 4 + payload.len();
        let mut write_pkt = Vec::new();
        write_pkt.extend_from_slice(&(write_body_len as u32).to_be_bytes());
        write_pkt.push(SSH_FXP_WRITE);
        write_pkt.extend_from_slice(&2u32.to_be_bytes()); // req_id = 2
        write_pkt.extend_from_slice(&(handle.len() as u32).to_be_bytes());
        write_pkt.extend_from_slice(&handle);
        write_pkt.extend_from_slice(&0u64.to_be_bytes()); // offset = 0
        write_pkt.extend_from_slice(&(payload.len() as u32).to_be_bytes());
        write_pkt.extend_from_slice(payload);
        let write_reply = send_sftp(&write_pkt);
        assert_eq!(write_reply[4], SSH_FXP_STATUS);
        assert_eq!(
            u32::from_be_bytes([
                write_reply[9],
                write_reply[10],
                write_reply[11],
                write_reply[12],
            ]),
            SSH_FX_OK
        );

        // 6. SFTP CLOSE(handle) -> STATUS(OK).
        let close_body_len = 1 + 4 + 4 + handle.len();
        let mut close_pkt = Vec::new();
        close_pkt.extend_from_slice(&(close_body_len as u32).to_be_bytes());
        close_pkt.push(SSH_FXP_CLOSE);
        close_pkt.extend_from_slice(&3u32.to_be_bytes()); // req_id = 3
        close_pkt.extend_from_slice(&(handle.len() as u32).to_be_bytes());
        close_pkt.extend_from_slice(&handle);
        let close_reply = send_sftp(&close_pkt);
        assert_eq!(close_reply[4], SSH_FXP_STATUS);
        assert_eq!(
            u32::from_be_bytes([
                close_reply[9],
                close_reply[10],
                close_reply[11],
                close_reply[12],
            ]),
            SSH_FX_OK
        );

        // 7. Verify `/tmp/hello.txt` is immediately readable from VFS!
        let meta = vfs.http_stat("/tmp/hello.txt").expect("stat /tmp/hello.txt");
        assert_eq!(meta.size as usize, payload.len());
        let mut read_back = [0u8; 32];
        let n = vfs
            .http_read_chunk("/tmp/hello.txt", 0, &mut read_back)
            .expect("read /tmp/hello.txt");
        assert_eq!(&read_back[..n], payload);
    }
}
