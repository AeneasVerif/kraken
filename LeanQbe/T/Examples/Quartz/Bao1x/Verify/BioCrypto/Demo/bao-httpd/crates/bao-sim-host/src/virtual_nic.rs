//! Zero-root virtual L2 Ethernet NICs and `smoltcp::phy::Device` adapter.
//!
//! Includes:
//! - [`SmoltcpNetAdapter`]: zero-allocation `no_std` bridge from any
//!   [`bao_traits::NetDevice`] to [`smoltcp::phy::Device`].
//! - [`LoopbackPair`] / [`LoopbackNic`]: zero-root, zero-per-packet-allocation
//!   in-memory L2 Ethernet cable (`no_std + alloc`).
//! - [`UdpEthernetNic`] (`std`): zero-root UDP-framed L2 Ethernet tunnel over
//!   localhost sockets for multi-process simulation.
//! - [`TapNic`] (`std`, Linux): optional real `/dev/net/tun` `tap0` adapter.

use alloc::boxed::Box;
use alloc::rc::Rc;
use core::cell::RefCell;

use bao_traits::{NetDevice, NetError};
use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::time::Instant;

/// Maximum Ethernet frame size supported (14-byte header + 1500-byte payload + 4-byte VLAN/slack).
pub const MAX_ETH_FRAME_LEN: usize = 1536;

// ---------------------------------------------------------------------------
// Zero-allocation `bao_traits::NetDevice` -> `smoltcp::phy::Device` adapter
// ---------------------------------------------------------------------------

/// Adapts any [`bao_traits::NetDevice`] into a [`smoltcp::phy::Device`] with
/// two fixed scratch buffers (zero heap allocation per frame).
pub struct SmoltcpNetAdapter<D: NetDevice> {
    dev: D,
    rx_buf: Box<[u8; MAX_ETH_FRAME_LEN]>,
    tx_buf: Box<[u8; MAX_ETH_FRAME_LEN]>,
}

impl<D: NetDevice> SmoltcpNetAdapter<D> {
    pub fn new(dev: D) -> Self {
        Self {
            dev,
            rx_buf: Box::new([0u8; MAX_ETH_FRAME_LEN]),
            tx_buf: Box::new([0u8; MAX_ETH_FRAME_LEN]),
        }
    }

    pub fn device(&self) -> &D {
        &self.dev
    }

    pub fn device_mut(&mut self) -> &mut D {
        &mut self.dev
    }

    pub fn into_inner(self) -> D {
        self.dev
    }
}

pub struct AdapterRxToken<'a> {
    buf: &'a mut [u8],
}

impl<'a> RxToken for AdapterRxToken<'a> {
    fn consume<R, F>(self, f: F) -> R
    where
        F: FnOnce(&[u8]) -> R,
    {
        f(self.buf)
    }
}

pub struct AdapterTxToken<'a, D: NetDevice> {
    dev: &'a mut D,
    buf: &'a mut [u8; MAX_ETH_FRAME_LEN],
}

impl<'a, D: NetDevice> TxToken for AdapterTxToken<'a, D> {
    fn consume<R, F>(self, len: usize, f: F) -> R
    where
        F: FnOnce(&mut [u8]) -> R,
    {
        let clamped = len.min(MAX_ETH_FRAME_LEN);
        let slice = &mut self.buf[..clamped];
        let result = f(slice);
        // Never panic if TX ring is temporarily full; TCP will retransmit.
        let _ = self.dev.send_frame(slice);
        result
    }
}

impl<D: NetDevice> Device for SmoltcpNetAdapter<D> {
    type RxToken<'a>
        = AdapterRxToken<'a>
    where
        Self: 'a;
    type TxToken<'a>
        = AdapterTxToken<'a, D>
    where
        Self: 'a;

    fn receive(&mut self, _timestamp: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
        let len = self.dev.recv_frame(&mut self.rx_buf[..])?;
        if len == 0 || len > MAX_ETH_FRAME_LEN {
            return None;
        }
        let rx = AdapterRxToken {
            buf: &mut self.rx_buf[..len],
        };
        let tx = AdapterTxToken {
            dev: &mut self.dev,
            buf: &mut self.tx_buf,
        };
        Some((rx, tx))
    }

    fn transmit(&mut self, _timestamp: Instant) -> Option<Self::TxToken<'_>> {
        Some(AdapterTxToken {
            dev: &mut self.dev,
            buf: &mut self.tx_buf,
        })
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = self.dev.mtu().saturating_add(14).min(MAX_ETH_FRAME_LEN);
        caps.max_burst_size = Some(1);
        caps
    }
}

// ---------------------------------------------------------------------------
// Zero-root, zero-allocation-per-frame in-memory L2 Ethernet cable
// ---------------------------------------------------------------------------

struct FrameSlot {
    len: u16,
    data: [u8; MAX_ETH_FRAME_LEN],
}

impl FrameSlot {
    fn empty() -> Self {
        Self {
            len: 0,
            data: [0u8; MAX_ETH_FRAME_LEN],
        }
    }
}

struct FrameRing {
    slots: Box<[FrameSlot]>,
    head: usize,
    tail: usize,
    count: usize,
    dropped: u64,
    frames_moved: u64,
    bytes_moved: u64,
}

impl FrameRing {
    fn new(capacity: usize) -> Self {
        let cap = capacity.max(2);
        let mut v = alloc::vec::Vec::with_capacity(cap);
        for _ in 0..cap {
            v.push(FrameSlot::empty());
        }
        Self {
            slots: v.into_boxed_slice(),
            head: 0,
            tail: 0,
            count: 0,
            dropped: 0,
            frames_moved: 0,
            bytes_moved: 0,
        }
    }

    fn push(&mut self, frame: &[u8]) -> Result<(), NetError> {
        if frame.len() > MAX_ETH_FRAME_LEN {
            return Err(NetError::FrameTooLarge);
        }
        if self.count == self.slots.len() {
            self.dropped += 1;
            return Err(NetError::TxFull);
        }
        let slot = &mut self.slots[self.tail];
        slot.len = frame.len() as u16;
        slot.data[..frame.len()].copy_from_slice(frame);
        self.tail = (self.tail + 1) % self.slots.len();
        self.count += 1;
        self.frames_moved += 1;
        self.bytes_moved += frame.len() as u64;
        Ok(())
    }

    fn pop(&mut self, out: &mut [u8]) -> Option<usize> {
        if self.count == 0 {
            return None;
        }
        let slot = &self.slots[self.head];
        let len = slot.len as usize;
        self.head = (self.head + 1) % self.slots.len();
        self.count -= 1;
        if len > out.len() {
            // Silently drop oversized frame rather than panicking.
            self.dropped += 1;
            return None;
        }
        out[..len].copy_from_slice(&slot.data[..len]);
        Some(len)
    }
}

/// Telemetry for one direction of a [`LoopbackNic`].
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct LinkStats {
    pub rx_pending: usize,
    pub tx_pending: usize,
    pub tx_frames: u64,
    pub tx_bytes: u64,
    pub tx_dropped: u64,
    pub rx_frames: u64,
    pub rx_bytes: u64,
    pub rx_dropped: u64,
}

/// One end of a zero-root in-memory L2 Ethernet link.
pub struct LoopbackNic {
    mac: [u8; 6],
    mtu: usize,
    rx: Rc<RefCell<FrameRing>>,
    tx: Rc<RefCell<FrameRing>>,
}

impl LoopbackNic {
    /// Create a connected pair `(server_nic, client_nic)` with `ring_frames`
    /// pre-allocated frame slots per direction.
    pub fn pair(mac_a: [u8; 6], mac_b: [u8; 6], ring_frames: usize) -> (Self, Self) {
        let a_to_b = Rc::new(RefCell::new(FrameRing::new(ring_frames)));
        let b_to_a = Rc::new(RefCell::new(FrameRing::new(ring_frames)));
        let nic_a = Self {
            mac: mac_a,
            mtu: 1500,
            rx: b_to_a.clone(),
            tx: a_to_b.clone(),
        };
        let nic_b = Self {
            mac: mac_b,
            mtu: 1500,
            rx: a_to_b,
            tx: b_to_a,
        };
        (nic_a, nic_b)
    }

    /// Inject a raw L2 Ethernet frame directly into this NIC's RX ring
    /// (useful for synthetic SYN flood / malformed packet fuzz tests).
    pub fn inject_rx_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
        self.rx.borrow_mut().push(frame)
    }

    /// Snapshot link counters for this NIC.
    pub fn stats(&self) -> LinkStats {
        let rx = self.rx.borrow();
        let tx = self.tx.borrow();
        LinkStats {
            rx_pending: rx.count,
            tx_pending: tx.count,
            tx_frames: tx.frames_moved,
            tx_bytes: tx.bytes_moved,
            tx_dropped: tx.dropped,
            rx_frames: rx.frames_moved,
            rx_bytes: rx.bytes_moved,
            rx_dropped: rx.dropped,
        }
    }

    /// Number of queued frames awaiting reception on this NIC.
    pub fn rx_pending(&self) -> usize {
        self.rx.borrow().count
    }
}

impl NetDevice for LoopbackNic {
    fn mtu(&self) -> usize {
        self.mtu
    }

    fn mac_addr(&self) -> [u8; 6] {
        self.mac
    }

    fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
        self.rx.borrow_mut().pop(buf)
    }

    fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
        self.tx.borrow_mut().push(frame)
    }
}

// ---------------------------------------------------------------------------
// Helper: synthesize raw Ethernet + IPv4 + TCP SYN frame (for SYN_RCVD tests)
// ---------------------------------------------------------------------------

fn internet_checksum(mut sum: u32, data: &[u8]) -> u16 {
    let mut i = 0;
    while i + 1 < data.len() {
        sum += u16::from_be_bytes([data[i], data[i + 1]]) as u32;
        i += 2;
    }
    if i < data.len() {
        sum += (data[i] as u32) << 8;
    }
    while (sum >> 16) != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// Build a valid 54-byte raw Ethernet + IPv4 + TCP SYN frame into `out`.
///
/// Used to exercise half-open `SYN_RCVD` reaping and untrusted packet handling
/// without allocating a client TCP stack.
pub fn build_raw_tcp_syn_frame(
    src_mac: [u8; 6],
    dst_mac: [u8; 6],
    src_ip: [u8; 4],
    dst_ip: [u8; 4],
    src_port: u16,
    dst_port: u16,
    seq: u32,
    out: &mut [u8; 54],
) -> usize {
    out.fill(0);
    // Ethernet header (14 bytes)
    out[0..6].copy_from_slice(&dst_mac);
    out[6..12].copy_from_slice(&src_mac);
    out[12..14].copy_from_slice(&0x0800u16.to_be_bytes()); // EtherType IPv4

    // IPv4 header (20 bytes at offset 14..34)
    let ip = &mut out[14..34];
    ip[0] = 0x45; // Version 4, IHL 5
    ip[1] = 0x00;
    ip[2..4].copy_from_slice(&40u16.to_be_bytes()); // Total len: 20 IP + 20 TCP
    ip[4..6].copy_from_slice(&0x1234u16.to_be_bytes());
    ip[6..8].copy_from_slice(&0x4000u16.to_be_bytes()); // DF
    ip[8] = 64; // TTL
    ip[9] = 6; // TCP
    ip[12..16].copy_from_slice(&src_ip);
    ip[16..20].copy_from_slice(&dst_ip);
    let ip_cksum = internet_checksum(0, ip);
    ip[10..12].copy_from_slice(&ip_cksum.to_be_bytes());

    // TCP header (20 bytes at offset 34..54)
    let tcp = &mut out[34..54];
    tcp[0..2].copy_from_slice(&src_port.to_be_bytes());
    tcp[2..4].copy_from_slice(&dst_port.to_be_bytes());
    tcp[4..8].copy_from_slice(&seq.to_be_bytes());
    tcp[8..12].copy_from_slice(&0u32.to_be_bytes());
    tcp[12] = 0x50; // Data offset 5 words
    tcp[13] = 0x02; // SYN flag
    tcp[14..16].copy_from_slice(&4096u16.to_be_bytes()); // Window

    // Pseudo-header sum for TCP checksum
    let mut pseudo: u32 = 0;
    pseudo += u16::from_be_bytes([src_ip[0], src_ip[1]]) as u32;
    pseudo += u16::from_be_bytes([src_ip[2], src_ip[3]]) as u32;
    pseudo += u16::from_be_bytes([dst_ip[0], dst_ip[1]]) as u32;
    pseudo += u16::from_be_bytes([dst_ip[2], dst_ip[3]]) as u32;
    pseudo += 6u32; // protocol TCP
    pseudo += 20u32; // TCP length
    let tcp_cksum = internet_checksum(pseudo, tcp);
    tcp[16..18].copy_from_slice(&tcp_cksum.to_be_bytes());

    54
}

// ---------------------------------------------------------------------------
// Host-only (`std`) zero-root UDP-framed virtual Ethernet pair
// ---------------------------------------------------------------------------

#[cfg(feature = "std")]
pub mod host {
    use super::*;
    use std::io;
    use std::net::{SocketAddr, UdpSocket};

    /// Zero-root virtual L2 Ethernet NIC carrying raw Ethernet frames over
    /// non-blocking localhost UDP datagrams.
    pub struct UdpEthernetNic {
        mac: [u8; 6],
        mtu: usize,
        sock: UdpSocket,
        peer: SocketAddr,
    }

    impl UdpEthernetNic {
        /// Bind a UDP-framed Ethernet NIC to `local_addr` sending frames to `peer`.
        pub fn bind(mac: [u8; 6], local_addr: SocketAddr, peer: SocketAddr) -> io::Result<Self> {
            let sock = UdpSocket::bind(local_addr)?;
            sock.set_nonblocking(true)?;
            Ok(Self {
                mac,
                mtu: 1500,
                sock,
                peer,
            })
        }

        /// Create a connected zero-root pair of UDP-framed NICs on `127.0.0.1`
        /// using OS-assigned ephemeral ports.
        pub fn localhost_pair(mac_a: [u8; 6], mac_b: [u8; 6]) -> io::Result<(Self, Self)> {
            let sa = UdpSocket::bind("127.0.0.1:0")?;
            let sb = UdpSocket::bind("127.0.0.1:0")?;
            sa.set_nonblocking(true)?;
            sb.set_nonblocking(true)?;
            let addr_a = sa.local_addr()?;
            let addr_b = sb.local_addr()?;
            Ok((
                Self {
                    mac: mac_a,
                    mtu: 1500,
                    sock: sa,
                    peer: addr_b,
                },
                Self {
                    mac: mac_b,
                    mtu: 1500,
                    sock: sb,
                    peer: addr_a,
                },
            ))
        }

        pub fn local_addr(&self) -> io::Result<SocketAddr> {
            self.sock.local_addr()
        }

        pub fn peer_addr(&self) -> SocketAddr {
            self.peer
        }
    }

    impl NetDevice for UdpEthernetNic {
        fn mtu(&self) -> usize {
            self.mtu
        }

        fn mac_addr(&self) -> [u8; 6] {
            self.mac
        }

        fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
            match self.sock.recv(buf) {
                Ok(n) if n > 0 => Some(n),
                _ => None,
            }
        }

        fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
            if frame.len() > MAX_ETH_FRAME_LEN {
                return Err(NetError::FrameTooLarge);
            }
            match self.sock.send_to(frame, self.peer) {
                Ok(_) => Ok(()),
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => Err(NetError::TxFull),
                Err(_) => Err(NetError::LinkDown),
            }
        }
    }

    /// Optional Linux `tap0` L2 Ethernet adapter backed by `/dev/net/tun`.
    ///
    /// Requires `/dev/net/tun` and `CAP_NET_ADMIN` (or a pre-created user TAP).
    #[cfg(target_os = "linux")]
    pub struct TapNic {
        fd: libc::c_int,
        mac: [u8; 6],
        mtu: usize,
    }

    #[cfg(target_os = "linux")]
    impl TapNic {
        /// Open and attach to a Linux TAP interface (e.g. `"tap0"`).
        pub fn open(ifname: &str, mac: [u8; 6]) -> io::Result<Self> {
            use std::ffi::CString;

            const IFF_TAP: libc::c_short = 0x0002;
            const IFF_NO_PI: libc::c_short = 0x1000;
            const TUNSETIFF: libc::c_ulong = 0x4004_54ca;

            #[repr(C)]
            struct IfReq {
                ifr_name: [libc::c_char; libc::IFNAMSIZ],
                ifr_flags: libc::c_short,
                _pad: [u8; 22],
            }

            let path = CString::new("/dev/net/tun")
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid path"))?;
            let fd = unsafe { libc::open(path.as_ptr(), libc::O_RDWR | libc::O_NONBLOCK) };
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }

            let mut ifr = IfReq {
                ifr_name: [0; libc::IFNAMSIZ],
                ifr_flags: IFF_TAP | IFF_NO_PI,
                _pad: [0; 22],
            };
            let bytes = ifname.as_bytes();
            let copy_len = bytes.len().min(libc::IFNAMSIZ - 1);
            for i in 0..copy_len {
                ifr.ifr_name[i] = bytes[i] as libc::c_char;
            }

            let ret = unsafe { libc::ioctl(fd, TUNSETIFF as _, &mut ifr as *mut IfReq) };
            if ret < 0 {
                let err = io::Error::last_os_error();
                unsafe { libc::close(fd) };
                return Err(err);
            }

            Ok(Self { fd, mac, mtu: 1500 })
        }
    }

    #[cfg(target_os = "linux")]
    impl Drop for TapNic {
        fn drop(&mut self) {
            unsafe {
                libc::close(self.fd);
            }
        }
    }

    #[cfg(target_os = "linux")]
    impl NetDevice for TapNic {
        fn mtu(&self) -> usize {
            self.mtu
        }

        fn mac_addr(&self) -> [u8; 6] {
            self.mac
        }

        fn recv_frame(&mut self, buf: &mut [u8]) -> Option<usize> {
            let n = unsafe { libc::read(self.fd, buf.as_mut_ptr() as *mut _, buf.len()) };
            if n > 0 { Some(n as usize) } else { None }
        }

        fn send_frame(&mut self, frame: &[u8]) -> Result<(), NetError> {
            if frame.len() > MAX_ETH_FRAME_LEN {
                return Err(NetError::FrameTooLarge);
            }
            let n = unsafe { libc::write(self.fd, frame.as_ptr() as *const _, frame.len()) };
            if n < 0 {
                let err = io::Error::last_os_error();
                if err.kind() == io::ErrorKind::WouldBlock {
                    Err(NetError::TxFull)
                } else {
                    Err(NetError::LinkDown)
                }
            } else {
                Ok(())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loopback_pair_round_trip() {
        let (mut a, mut b) = LoopbackNic::pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2], 8);
        let payload = [0xAAu8; 64];
        a.send_frame(&payload).unwrap();
        let mut rx = [0u8; 128];
        let n = b.recv_frame(&mut rx).unwrap();
        assert_eq!(n, 64);
        assert_eq!(&rx[..n], &payload);
    }

    #[cfg(feature = "std")]
    #[test]
    fn udp_ethernet_pair_round_trip() {
        let (mut a, mut b) =
            host::UdpEthernetNic::localhost_pair([0x02, 0, 0, 0, 0, 1], [0x02, 0, 0, 0, 0, 2])
                .unwrap();
        let frame = [0x5Au8; 60];
        a.send_frame(&frame).unwrap();
        let mut rx = [0u8; 128];
        let mut got = None;
        for _ in 0..100 {
            if let Some(n) = b.recv_frame(&mut rx) {
                got = Some(n);
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(1));
        }
        assert_eq!(got, Some(60));
        assert_eq!(&rx[..60], &frame);
    }
}
