//! USB 2.0 High-Speed / Full-Speed composite `CDC-NCM 1.0` + `CDC-ACM` descriptors (VID:PID `1d50:6196`).
//!
//! Uses VID:PID `1d50:6196` so `99-bao.rules` automatically names the Linux
//! `cdc_ncm` network interface **`bao0`** and the composite read-only log tty **`/dev/bao-log`**.
//!
//! Endpoint topology:
//! - `EP0` (`0x00`/`0x80`, `PEI 0/1`): Control, 64 B MPS
//! - `EP1 IN` (`0x81`, `PEI 2`): CDC-NCM Interrupt Notification (`16 B`, HS `bInterval=9` / 32 ms)
//! - `EP2 IN` (`0x82`, `PEI 4`): CDC-NCM Bulk IN (`512 B` HS / `64 B` FS, `NTB16` up to `16 KiB`)
//! - `EP2 OUT` (`0x02`, `PEI 5`): CDC-NCM Bulk OUT (`512 B` HS / `64 B` FS, `NTB16` up to `8 KiB`)
//! - `EP3 IN` (`0x83`, `PEI 6`): CDC-ACM Interrupt Notification (`16 B`, HS `bInterval=9` / 32 ms)
//! - `EP4 IN` (`0x84`, `PEI 8`): CDC-ACM Bulk IN (`512 B` HS / `64 B` FS, read-only `BOOT_LOG` stream)
//! - `EP4 OUT` (`0x04`, `PEI 9`): CDC-ACM Bulk OUT (`512 B` HS / `64 B` FS, silently discarded)

/// Openmoko / Baochip VID:PID (`1d50:6196`) matched by `99-bao.rules` -> `bao0`.
pub const USB_VENDOR_ID: u16 = 0x1D50;
pub const USB_PRODUCT_ID: u16 = 0x6196;

/// CDC-NCM Interrupt Notification endpoint (`EP1 IN`, `PEI 2`).
pub const NCM_NOTIF_EP_NUM: u8 = 1;
/// CDC-NCM Bulk Data endpoint pair (`EP2 IN` = `PEI 4`, `EP2 OUT` = `PEI 5`).
pub const NCM_DATA_EP_NUM: u8 = 2;
/// CDC-ACM Interrupt Notification endpoint (`EP3 IN`, `PEI 6`).
pub const ACM_NOTIF_EP_NUM: u8 = 3;
/// CDC-ACM Bulk Data endpoint pair (`EP4 IN` = `PEI 8`, `EP4 OUT` = `PEI 9`).
pub const ACM_DATA_EP_NUM: u8 = 4;

pub const NCM_NOTIF_EP_IN_ADDR: u8 = 0x80 | NCM_NOTIF_EP_NUM; // 0x81
pub const NCM_DATA_EP_OUT_ADDR: u8 = NCM_DATA_EP_NUM; // 0x02
pub const NCM_DATA_EP_IN_ADDR: u8 = 0x80 | NCM_DATA_EP_NUM; // 0x82
pub const ACM_NOTIF_EP_IN_ADDR: u8 = 0x80 | ACM_NOTIF_EP_NUM; // 0x83
pub const ACM_DATA_EP_OUT_ADDR: u8 = ACM_DATA_EP_NUM; // 0x04
pub const ACM_DATA_EP_IN_ADDR: u8 = 0x80 | ACM_DATA_EP_NUM; // 0x84

/// Interface numbers (IAD0 = IF 0..1 NCM, IAD1 = IF 2..3 ACM).
pub const NCM_COMM_IF_NUM: u8 = 0;
pub const NCM_DATA_IF_NUM: u8 = 1;
pub const ACM_COMM_IF_NUM: u8 = 2;
pub const ACM_DATA_IF_NUM: u8 = 3;

pub const HS_BULK_MPS: u16 = 512;
pub const FS_BULK_MPS: u16 = 64;
/// 16 B fits both 8 B `NETWORK_CONNECTION` and 16 B `CONNECTION_SPEED_CHANGE` in 1 packet at HS & FS.
pub const NCM_INT_MPS: u16 = 16;
/// 16 B fits 10 B `SERIAL_STATE` notifications on `EP3 IN` at HS & FS.
pub const ACM_INT_MPS: u16 = 16;
/// HS `bInterval = 9` -> `2^(9-1) * 125 us = 32 ms`.
pub const HS_INT_INTERVAL: u8 = 9;
/// FS `bInterval = 32` -> `32 ms`.
pub const FS_INT_INTERVAL: u8 = 32;

/// Maximum Ethernet frame size advertised in CDC Ethernet Networking Functional Descriptor.
pub const NCM_MAX_SEGMENT_SIZE: u16 = 1514;

// Standard USB request types & recipients
pub const USB_TYPE_MASK: u8 = 0x03 << 5;
pub const USB_TYPE_STANDARD: u8 = 0x00 << 5;
pub const USB_TYPE_CLASS: u8 = 0x01 << 5;
pub const USB_TYPE_VENDOR: u8 = 0x02 << 5;
pub const USB_RECIP_MASK: u8 = 0x1F;
pub const USB_RECIP_DEVICE: u8 = 0x00;
pub const USB_RECIP_INTERFACE: u8 = 0x01;
pub const USB_RECIP_ENDPOINT: u8 = 0x02;

/// Vendor EP0 diagnostic request (`bmRequestType = 0xC0`, `bRequest = 0xBA`):
/// - `wValue = 0`: 64-byte LE live `NcmDiag` + `EPENABLE`/`EPRUNNING` + RX/TX/parse state snapshot
/// - `wValue = 1`: first 64 bytes (`0..64`) of last received `EP2 OUT` `NTB16` buffer
/// - `wValue = 2`: first 64 bytes (`0..64`) of last transmitted `EP2 IN` `NTB16` buffer
/// - `wValue = 3`: bytes `128..192` of last received `EP2 OUT` `NTB16` buffer
pub const VENDOR_REQ_BAO_DIAG: u8 = 0xBA;
/// 4-byte ASCII magic header at offset 0 of `VENDOR_REQ_BAO_DIAG` (`wValue = 0`) response.
pub const VENDOR_DIAG_MAGIC: [u8; 4] = *b"BAOD";

// Standard USB bRequest codes
pub const USB_REQ_GET_STATUS: u8 = 0x00;
pub const USB_REQ_CLEAR_FEATURE: u8 = 0x01;
pub const USB_REQ_SET_FEATURE: u8 = 0x03;
pub const USB_REQ_SET_ADDRESS: u8 = 0x05;
pub const USB_REQ_GET_DESCRIPTOR: u8 = 0x06;
pub const USB_REQ_GET_CONFIGURATION: u8 = 0x08;
pub const USB_REQ_SET_CONFIGURATION: u8 = 0x09;
pub const USB_REQ_GET_INTERFACE: u8 = 0x0A;
pub const USB_REQ_SET_INTERFACE: u8 = 0x0B;
pub const USB_REQ_SET_SEL: u8 = 0x30;
pub const USB_REQ_SET_ISOCH_DELAY: u8 = 0x31;

// CDC-ACM Class bRequest codes (USB CDC PSTN 1.2)
pub const CDC_REQ_SET_LINE_CODING: u8 = 0x20;
pub const CDC_REQ_GET_LINE_CODING: u8 = 0x21;
pub const CDC_REQ_SET_CONTROL_LINE_STATE: u8 = 0x22;

/// Default CDC-ACM line coding: 115200 baud, 1 stop bit, no parity, 8 data bits (7 B LE).
pub const DEFAULT_ACM_LINE_CODING: [u8; 7] = [0x00, 0xC2, 0x01, 0x00, 0x00, 0x00, 0x08];

// CDC-ECM / CDC-NCM Class bRequest codes (USB CDC 1.2 + NCM 1.0 Table 6-2)
pub const CDC_REQ_SET_ETHERNET_PACKET_FILTER: u8 = 0x43;
pub const CDC_REQ_GET_NTB_PARAMETERS: u8 = 0x80;
pub const CDC_REQ_GET_NET_ADDRESS: u8 = 0x81;
pub const CDC_REQ_SET_NET_ADDRESS: u8 = 0x82;
pub const CDC_REQ_GET_NTB_FORMAT: u8 = 0x83;
pub const CDC_REQ_SET_NTB_FORMAT: u8 = 0x84;
pub const CDC_REQ_GET_NTB_INPUT_SIZE: u8 = 0x85;
pub const CDC_REQ_SET_NTB_INPUT_SIZE: u8 = 0x86;
pub const CDC_REQ_GET_MAX_DATAGRAM_SIZE: u8 = 0x87;
pub const CDC_REQ_SET_MAX_DATAGRAM_SIZE: u8 = 0x88;
pub const CDC_REQ_GET_CRC_MODE: u8 = 0x89;
pub const CDC_REQ_SET_CRC_MODE: u8 = 0x8A;

// CDC Class Notification codes (sent on Interrupt EP1 IN)
pub const CDC_NOTIF_NETWORK_CONNECTION: u8 = 0x00;
pub const CDC_NOTIF_CONNECTION_SPEED_CHANGE: u8 = 0x2A;

// Descriptor types
pub const USB_DT_DEVICE: u8 = 0x01;
pub const USB_DT_CONFIG: u8 = 0x02;
pub const USB_DT_STRING: u8 = 0x03;
pub const USB_DT_INTERFACE: u8 = 0x04;
pub const USB_DT_ENDPOINT: u8 = 0x05;
pub const USB_DT_DEVICE_QUALIFIER: u8 = 0x06;
pub const USB_DT_OTHER_SPEED_CONFIG: u8 = 0x07;
pub const USB_DT_IAD: u8 = 0x0B;
pub const USB_DT_BOS: u8 = 0x0F;
pub const USB_DT_CS_INTERFACE: u8 = 0x24;

// CDC Class / Subclass / Protocol codes
pub const USB_CLASS_CDC_COMM: u8 = 0x02;
pub const USB_CLASS_CDC_DATA: u8 = 0x0A;
pub const USB_SUBCLASS_ACM: u8 = 0x02;
pub const USB_SUBCLASS_NCM: u8 = 0x0D;
pub const USB_PROTO_NCM_NTB: u8 = 0x01;

// CDC CS_INTERFACE Descriptor SubTypes
pub const CDC_CS_HEADER: u8 = 0x00;
pub const CDC_CS_CALL_MGMT: u8 = 0x01;
pub const CDC_CS_ACM: u8 = 0x02;
pub const CDC_CS_UNION: u8 = 0x06;
pub const CDC_CS_ETHERNET: u8 = 0x0F;
pub const CDC_CS_NCM: u8 = 0x1A;

// String descriptor indices
pub const STR_IDX_LANGID: u8 = 0;
pub const STR_IDX_MANUFACTURER: u8 = 1;
pub const STR_IDX_PRODUCT: u8 = 2;
pub const STR_IDX_SERIAL: u8 = 3;
pub const STR_IDX_MAC_ADDRESS: u8 = 4;

/// Total byte length of the USB 2.0 composite `CDC-NCM 1.0` + `CDC-ACM` Configuration Descriptor (`160 bytes`).
pub const NCM_CONFIG_DESC_LEN: usize = 160;
/// Alias emphasizing composite `CDC-NCM` + `CDC-ACM` configuration descriptor length (`160 bytes`).
pub const COMPOSITE_CONFIG_DESC_LEN: usize = NCM_CONFIG_DESC_LEN;

/// Size of the `GET_NTB_PARAMETERS` response structure (`28 bytes`, NCM 1.0 Table 6-3).
pub const NTB_PARAMETERS_LEN: usize = 28;

/// Default locally administered unicast MAC advertised in `iMACAddress` (host `bao0` MAC).
pub const DEFAULT_HOST_MAC: [u8; 6] = [0x02, 0xBA, 0x01, 0x00, 0x00, 0x01];
/// Default locally administered unicast MAC for Baochip's `NetDevice::mac_addr()`.
/// Distinct from `DEFAULT_HOST_MAC` so Linux does not drop device frames as self-sourced.
pub const DEFAULT_DEVICE_MAC: [u8; 6] = [0x02, 0xBA, 0x01, 0x00, 0x00, 0x02];

/// Parsed 8-byte USB Control SETUP packet.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SetupPacket {
    pub bm_request_type: u8,
    pub b_request: u8,
    pub w_value: u16,
    pub w_index: u16,
    pub w_length: u16,
}

impl SetupPacket {
    #[inline]
    pub const fn from_bytes(b: [u8; 8]) -> Self {
        Self {
            bm_request_type: b[0],
            b_request: b[1],
            w_value: u16::from_le_bytes([b[2], b[3]]),
            w_index: u16::from_le_bytes([b[4], b[5]]),
            w_length: u16::from_le_bytes([b[6], b[7]]),
        }
    }

    #[inline]
    pub const fn to_bytes(self) -> [u8; 8] {
        let v = self.w_value.to_le_bytes();
        let i = self.w_index.to_le_bytes();
        let l = self.w_length.to_le_bytes();
        [
            self.bm_request_type,
            self.b_request,
            v[0],
            v[1],
            i[0],
            i[1],
            l[0],
            l[1],
        ]
    }

    #[inline]
    pub const fn request_type(&self) -> u8 {
        self.bm_request_type & USB_TYPE_MASK
    }

    #[inline]
    pub const fn recipient(&self) -> u8 {
        self.bm_request_type & USB_RECIP_MASK
    }

    #[inline]
    pub const fn is_device_to_host(&self) -> bool {
        (self.bm_request_type & 0x80) != 0
    }
}

/// 18-byte USB 2.0 High-Speed Device Descriptor (VID:PID `1d50:6196`, IAD class `EF/02/01`).
pub const DEVICE_DESCRIPTOR: [u8; 18] = [
    18,                            // bLength
    USB_DT_DEVICE,                 // bDescriptorType = DEVICE
    0x00,
    0x02,                          // bcdUSB = 2.00 (High Speed)
    0xEF,                          // bDeviceClass = Misc (IAD composite-safe)
    0x02,                          // bDeviceSubClass = Common Class
    0x01,                          // bDeviceProtocol = Interface Association Descriptor
    64,                            // bMaxPacketSize0 = 64 B (mandatory for HS)
    (USB_VENDOR_ID & 0xFF) as u8,  // idVendor lo
    (USB_VENDOR_ID >> 8) as u8,    // idVendor hi
    (USB_PRODUCT_ID & 0xFF) as u8, // idProduct lo
    (USB_PRODUCT_ID >> 8) as u8,   // idProduct hi
    0x00,
    0x01,                          // bcdDevice = 1.00
    STR_IDX_MANUFACTURER,          // iManufacturer ("Baochip")
    STR_IDX_PRODUCT,               // iProduct ("Baochip-1x NCM")
    STR_IDX_SERIAL,                // iSerialNumber
    0x01,                          // bNumConfigurations = 1
];

/// 10-byte USB 2.0 Device Qualifier Descriptor (enables clean HS/FS dual-speed enumeration).
pub const DEVICE_QUALIFIER_DESCRIPTOR: [u8; 10] = [
    10,                      // bLength
    USB_DT_DEVICE_QUALIFIER, // bDescriptorType
    0x00,
    0x02,                    // bcdUSB = 2.00
    0xEF,                    // bDeviceClass
    0x02,                    // bDeviceSubClass
    0x01,                    // bDeviceProtocol
    64,                      // bMaxPacketSize0
    0x01,                    // bNumConfigurations
    0x00,                    // bReserved
];

/// Build the 160-byte USB 2.0 composite `CDC-NCM 1.0` + `CDC-ACM` Configuration (or Other-Speed) Descriptor.
pub const fn build_config_descriptor(
    high_speed: bool,
    other_speed: bool,
) -> [u8; NCM_CONFIG_DESC_LEN] {
    let desc_type = if other_speed {
        USB_DT_OTHER_SPEED_CONFIG
    } else {
        USB_DT_CONFIG
    };
    let int_iv = if high_speed {
        HS_INT_INTERVAL
    } else {
        FS_INT_INTERVAL
    };
    let bulk_mps = if high_speed { HS_BULK_MPS } else { FS_BULK_MPS };

    [
        // --- Configuration Descriptor (9 B) ---
        9,
        desc_type,
        (NCM_CONFIG_DESC_LEN & 0xFF) as u8,
        (NCM_CONFIG_DESC_LEN >> 8) as u8,
        4,    // bNumInterfaces = 4 (NCM IF 0..1 + ACM IF 2..3)
        1,    // bConfigurationValue = 1
        0,    // iConfiguration
        0x80, // bmAttributes = bus-powered
        125,  // bMaxPower = 250 mA (125 * 2 mA)
        // --- Interface Association Descriptor 0 (8 B): IF 0..1 = CDC-NCM ---
        8,
        USB_DT_IAD,
        NCM_COMM_IF_NUM,    // bFirstInterface = 0
        2,                  // bInterfaceCount = 2
        USB_CLASS_CDC_COMM, // bFunctionClass = 0x02 (CDC)
        USB_SUBCLASS_NCM,   // bFunctionSubClass = 0x0D (NCM)
        0x00,               // bFunctionProtocol = 0
        0,                  // iFunction
        // --- Interface 0, Alt 0: CDC Communication (NCM) (9 B) ---
        9,
        USB_DT_INTERFACE,
        NCM_COMM_IF_NUM,    // bInterfaceNumber = 0
        0,                  // bAlternateSetting = 0
        1,                  // bNumEndpoints = 1 (EP1 IN Intr)
        USB_CLASS_CDC_COMM, // bInterfaceClass = 0x02
        USB_SUBCLASS_NCM,   // bInterfaceSubClass = 0x0D (NCM)
        0x00,               // bInterfaceProtocol = 0
        0,                  // iInterface
        // --- CDC Header Functional Descriptor (5 B): bcdCDC = 1.20 ---
        5,
        USB_DT_CS_INTERFACE,
        CDC_CS_HEADER,
        0x20,
        0x01,
        // --- CDC Union Functional Descriptor (5 B): Control IF 0, Data IF 1 ---
        5,
        USB_DT_CS_INTERFACE,
        CDC_CS_UNION,
        NCM_COMM_IF_NUM,
        NCM_DATA_IF_NUM,
        // --- CDC Ethernet Networking Functional Descriptor (13 B) ---
        13,
        USB_DT_CS_INTERFACE,
        CDC_CS_ETHERNET,
        STR_IDX_MAC_ADDRESS, // iMACAddress = String 4 (12-char uppercase hex)
        0x00,
        0x00,
        0x00,
        0x00,                                  // bmEthernetStatistics = 0
        (NCM_MAX_SEGMENT_SIZE & 0xFF) as u8,   // wMaxSegmentSize lo (1514 = 0x05EA)
        (NCM_MAX_SEGMENT_SIZE >> 8) as u8,     // wMaxSegmentSize hi
        0x00,
        0x00, // wNumberMCFilters = 0
        0x00, // bNumberPowerFilters = 0
        // --- CDC NCM Functional Descriptor (6 B): bcdNcmVersion = 1.00 ---
        6,
        USB_DT_CS_INTERFACE,
        CDC_CS_NCM,
        0x00,
        0x01, // bcdNcmVersion = 1.00
        0x00, // bmNetworkCapabilities = 0 (NTB16 only, no CRC mode)
        // --- Endpoint 1 IN: Interrupt Notification (7 B, PEI = 2) ---
        7,
        USB_DT_ENDPOINT,
        NCM_NOTIF_EP_IN_ADDR, // 0x81
        0x03,                 // bmAttributes = Interrupt
        (NCM_INT_MPS & 0xFF) as u8,
        (NCM_INT_MPS >> 8) as u8,
        int_iv,
        // --- Interface 1, Alt 0: CDC Data IDLE (0 endpoints, required by NCM spec!) (9 B) ---
        9,
        USB_DT_INTERFACE,
        NCM_DATA_IF_NUM,    // bInterfaceNumber = 1
        0,                  // bAlternateSetting = 0 (IDLE)
        0,                  // bNumEndpoints = 0
        USB_CLASS_CDC_DATA, // bInterfaceClass = 0x0A
        0x00,               // bInterfaceSubClass = 0
        USB_PROTO_NCM_NTB,  // bInterfaceProtocol = 0x01 (NTB)
        0,                  // iInterface
        // --- Interface 1, Alt 1: CDC Data ACTIVE (2 Bulk endpoints) (9 B) ---
        9,
        USB_DT_INTERFACE,
        NCM_DATA_IF_NUM,    // bInterfaceNumber = 1
        1,                  // bAlternateSetting = 1 (ACTIVE)
        2,                  // bNumEndpoints = 2 (EP2 OUT + EP2 IN)
        USB_CLASS_CDC_DATA, // bInterfaceClass = 0x0A
        0x00,               // bInterfaceSubClass = 0
        USB_PROTO_NCM_NTB,  // bInterfaceProtocol = 0x01 (NTB)
        0,                  // iInterface
        // --- Endpoint 2 OUT: Bulk Data OUT (7 B, PEI = 5) ---
        7,
        USB_DT_ENDPOINT,
        NCM_DATA_EP_OUT_ADDR, // 0x02
        0x02,                 // bmAttributes = Bulk
        (bulk_mps & 0xFF) as u8,
        (bulk_mps >> 8) as u8,
        0, // bInterval = 0
        // --- Endpoint 2 IN: Bulk Data IN (7 B, PEI = 4) ---
        7,
        USB_DT_ENDPOINT,
        NCM_DATA_EP_IN_ADDR, // 0x82
        0x02,                // bmAttributes = Bulk
        (bulk_mps & 0xFF) as u8,
        (bulk_mps >> 8) as u8,
        0, // bInterval = 0
        // --- Interface Association Descriptor 1 (8 B): IF 2..3 = CDC-ACM Log ---
        8,
        USB_DT_IAD,
        ACM_COMM_IF_NUM,    // bFirstInterface = 2
        2,                  // bInterfaceCount = 2
        USB_CLASS_CDC_COMM, // bFunctionClass = 0x02 (CDC)
        USB_SUBCLASS_ACM,   // bFunctionSubClass = 0x02 (ACM)
        0x00,               // bFunctionProtocol = 0 (no AT commands)
        0,                  // iFunction
        // --- Interface 2, Alt 0: CDC Communication (ACM) (9 B) ---
        9,
        USB_DT_INTERFACE,
        ACM_COMM_IF_NUM,    // bInterfaceNumber = 2
        0,                  // bAlternateSetting = 0
        1,                  // bNumEndpoints = 1 (EP3 IN Intr)
        USB_CLASS_CDC_COMM, // bInterfaceClass = 0x02
        USB_SUBCLASS_ACM,   // bInterfaceSubClass = 0x02 (ACM)
        0x00,               // bInterfaceProtocol = 0
        0,                  // iInterface
        // --- CDC Header Functional Descriptor (5 B): bcdCDC = 1.20 ---
        5,
        USB_DT_CS_INTERFACE,
        CDC_CS_HEADER,
        0x20,
        0x01,
        // --- CDC Call Management Functional Descriptor (5 B) ---
        5,
        USB_DT_CS_INTERFACE,
        CDC_CS_CALL_MGMT,
        0x00,            // bmCapabilities = 0 (no call management)
        ACM_DATA_IF_NUM, // bDataInterface = 3
        // --- CDC ACM Functional Descriptor (4 B) ---
        4,
        USB_DT_CS_INTERFACE,
        CDC_CS_ACM,
        0x02, // bmCapabilities = Line Coding + Control Line State
        // --- CDC Union Functional Descriptor (5 B): Control IF 2, Data IF 3 ---
        5,
        USB_DT_CS_INTERFACE,
        CDC_CS_UNION,
        ACM_COMM_IF_NUM,
        ACM_DATA_IF_NUM,
        // --- Endpoint 3 IN: ACM Interrupt Notification (7 B, PEI = 6) ---
        7,
        USB_DT_ENDPOINT,
        ACM_NOTIF_EP_IN_ADDR, // 0x83
        0x03,                 // bmAttributes = Interrupt
        (ACM_INT_MPS & 0xFF) as u8,
        (ACM_INT_MPS >> 8) as u8,
        int_iv,
        // --- Interface 3, Alt 0: CDC-ACM Data (2 Bulk endpoints) (9 B) ---
        9,
        USB_DT_INTERFACE,
        ACM_DATA_IF_NUM,    // bInterfaceNumber = 3
        0,                  // bAlternateSetting = 0
        2,                  // bNumEndpoints = 2 (EP4 OUT + EP4 IN)
        USB_CLASS_CDC_DATA, // bInterfaceClass = 0x0A
        0x00,               // bInterfaceSubClass = 0
        0x00,               // bInterfaceProtocol = 0
        0,                  // iInterface
        // --- Endpoint 4 OUT: ACM Bulk Data OUT (7 B, PEI = 9, discarded) ---
        7,
        USB_DT_ENDPOINT,
        ACM_DATA_EP_OUT_ADDR, // 0x04
        0x02,                 // bmAttributes = Bulk
        (bulk_mps & 0xFF) as u8,
        (bulk_mps >> 8) as u8,
        0, // bInterval = 0
        // --- Endpoint 4 IN: ACM Bulk Data IN (7 B, PEI = 8, BOOT_LOG stream) ---
        7,
        USB_DT_ENDPOINT,
        ACM_DATA_EP_IN_ADDR, // 0x84
        0x02,                // bmAttributes = Bulk
        (bulk_mps & 0xFF) as u8,
        (bulk_mps >> 8) as u8,
        0, // bInterval = 0
    ]
}

pub const CONFIG_DESC_HS: [u8; NCM_CONFIG_DESC_LEN] = build_config_descriptor(true, false);
pub const CONFIG_DESC_FS: [u8; NCM_CONFIG_DESC_LEN] = build_config_descriptor(false, false);
pub const OTHER_SPEED_DESC_HS: [u8; NCM_CONFIG_DESC_LEN] = build_config_descriptor(true, true);
pub const OTHER_SPEED_DESC_FS: [u8; NCM_CONFIG_DESC_LEN] = build_config_descriptor(false, true);

pub const DEFAULT_MANUFACTURER: &str = "Baochip";
pub const DEFAULT_PRODUCT: &str = "Baochip-1x NCM";
pub const DEFAULT_SERIAL: &str = "BAO1X-NCM-0001";

/// USB CDC-NCM 1.0 `GET_NTB_PARAMETERS` 28-byte structure (Table 6-3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NtbParameters {
    pub w_length: u16,
    pub bm_ntb_formats_supported: u16,
    pub dw_ntb_in_max_size: u32,
    pub w_ndp_in_divisor: u16,
    pub w_ndp_in_payload_remainder: u16,
    pub w_ndp_in_alignment: u16,
    pub w_reserved: u16,
    pub dw_ntb_out_max_size: u32,
    pub w_ndp_out_divisor: u16,
    pub w_ndp_out_payload_remainder: u16,
    pub w_ndp_out_alignment: u16,
    pub w_ntb_out_max_datagrams: u16,
}

impl NtbParameters {
    /// Default Baochip-1x `IFRAM1` NTB16 parameters (`16,384 B` IN / `8,192 B` OUT,
    /// 4 B divisor/align, 32 max datagrams; matches Linux `cdc_ncm` `CDC_NCM_NTB_MAX_SIZE_RX`).
    pub const BAO1X_DEFAULT: Self = Self {
        w_length: NTB_PARAMETERS_LEN as u16,
        bm_ntb_formats_supported: 0x0001, // NTB16 only
        dw_ntb_in_max_size: crate::layout::NCM_TX_SLOT_BYTES as u32,
        w_ndp_in_divisor: 4,
        w_ndp_in_payload_remainder: 0,
        w_ndp_in_alignment: 4,
        w_reserved: 0,
        dw_ntb_out_max_size: crate::layout::NCM_RX_SLOT_BYTES as u32,
        w_ndp_out_divisor: 4,
        w_ndp_out_payload_remainder: 0,
        w_ndp_out_alignment: 4,
        w_ntb_out_max_datagrams: 32,
    };

    /// Serialize into exact 28-byte little-endian wire layout.
    pub const fn to_le_bytes(self) -> [u8; NTB_PARAMETERS_LEN] {
        let l = self.w_length.to_le_bytes();
        let f = self.bm_ntb_formats_supported.to_le_bytes();
        let im = self.dw_ntb_in_max_size.to_le_bytes();
        let id = self.w_ndp_in_divisor.to_le_bytes();
        let ir = self.w_ndp_in_payload_remainder.to_le_bytes();
        let ia = self.w_ndp_in_alignment.to_le_bytes();
        let rs = self.w_reserved.to_le_bytes();
        let om = self.dw_ntb_out_max_size.to_le_bytes();
        let od = self.w_ndp_out_divisor.to_le_bytes();
        let or = self.w_ndp_out_payload_remainder.to_le_bytes();
        let oa = self.w_ndp_out_alignment.to_le_bytes();
        let md = self.w_ntb_out_max_datagrams.to_le_bytes();
        [
            l[0], l[1], f[0], f[1], im[0], im[1], im[2], im[3], id[0], id[1], ir[0], ir[1], ia[0],
            ia[1], rs[0], rs[1], om[0], om[1], om[2], om[3], od[0], od[1], or[0], or[1], oa[0],
            oa[1], md[0], md[1],
        ]
    }
}

/// Build the 8-byte `NETWORK_CONNECTION` Interrupt IN notification (`EP1 IN`).
#[inline]
pub const fn build_network_connection_notif(connected: bool) -> [u8; 8] {
    [
        0xA1, // bmRequestType: Dev->Host, Class, Interface
        CDC_NOTIF_NETWORK_CONNECTION,
        if connected { 0x01 } else { 0x00 },
        0x00,
        NCM_COMM_IF_NUM,
        0x00,
        0x00,
        0x00, // wLength = 0
    ]
}

/// Build the 16-byte `CONNECTION_SPEED_CHANGE` Interrupt IN notification (`EP1 IN`).
#[inline]
pub const fn build_speed_change_notif(dl_bps: u32, ul_bps: u32) -> [u8; 16] {
    let dl = dl_bps.to_le_bytes();
    let ul = ul_bps.to_le_bytes();
    [
        0xA1, // bmRequestType: Dev->Host, Class, Interface
        CDC_NOTIF_CONNECTION_SPEED_CHANGE,
        0x00,
        0x00,
        NCM_COMM_IF_NUM,
        0x00,
        0x08,
        0x00, // wLength = 8
        dl[0],
        dl[1],
        dl[2],
        dl[3],
        ul[0],
        ul[1],
        ul[2],
        ul[3],
    ]
}

/// Encode an ASCII string into a USB UTF-16LE String Descriptor inside `out`.
/// Returns total descriptor length written (`<= out.len()`).
pub fn encode_string_descriptor(s: &str, out: &mut [u8]) -> usize {
    if out.len() < 2 {
        return 0;
    }
    let max_chars = ((out.len() - 2) / 2).min(126);
    let bytes = s.as_bytes();
    let count = bytes.len().min(max_chars);
    let total_len = 2 + count * 2;
    out[0] = total_len as u8;
    out[1] = USB_DT_STRING;
    let mut i = 0;
    while i < count {
        out[2 + i * 2] = bytes[i];
        out[2 + i * 2 + 1] = 0;
        i += 1;
    }
    total_len
}

/// Encode a 6-byte MAC address as a 12-character uppercase hex USB UTF-16LE String Descriptor (26 B).
/// Required by USB CDC-ECM/NCM `iMACAddress` (Linux `usbnet_get_ethernet_addr()`).
pub fn encode_mac_string_descriptor(mac: [u8; 6], out: &mut [u8]) -> usize {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    const TOTAL_LEN: usize = 2 + 12 * 2; // 26 bytes
    if out.len() < TOTAL_LEN {
        return 0;
    }
    out[0] = TOTAL_LEN as u8;
    out[1] = USB_DT_STRING;
    let mut i = 0;
    while i < 6 {
        let b = mac[i];
        let hi = HEX[(b >> 4) as usize];
        let lo = HEX[(b & 0x0F) as usize];
        let base = 2 + i * 4;
        out[base] = hi;
        out[base + 1] = 0;
        out[base + 2] = lo;
        out[base + 3] = 0;
        i += 1;
    }
    TOTAL_LEN
}

/// Derive a distinct `(device_mac, host_mac)` locally-administered unicast pair from raw
/// Baochip RRAM UUID bytes (`0x603E_0000..0x603E_003F`).
pub fn mac_pair_from_uuid(uuid: &[u8]) -> ([u8; 6], [u8; 6]) {
    let mut h = [0x02u8, 0xBA, 0x01, 0x00, 0x00, 0x00];
    let mut acc = 0x5A3C_96E1u32;
    for &b in uuid {
        acc = acc.wrapping_mul(0x0100_0193) ^ (b as u32);
    }
    let bytes = acc.to_le_bytes();
    h[2] = bytes[0];
    h[3] = bytes[1];
    h[4] = bytes[2];
    h[5] = bytes[3] & 0xFE; // even -> host MAC
    // Ensure locally administered (bit 1 = 1) and unicast (bit 0 = 0)
    h[0] = (h[0] & 0xFE) | 0x02;
    let mut dev = h;
    dev[5] |= 0x01; // odd -> device MAC (guaranteed distinct from host MAC!)
    (dev, h)
}

const _: () = assert!(CONFIG_DESC_HS.len() == NCM_CONFIG_DESC_LEN);
const _: () = assert!(NCM_CONFIG_DESC_LEN <= crate::layout::UDC_EP0_BUF_BYTES);
const _: () = assert!(NtbParameters::BAO1X_DEFAULT.to_le_bytes().len() == NTB_PARAMETERS_LEN);
const _: () = assert!(
    NtbParameters::BAO1X_DEFAULT.dw_ntb_in_max_size as usize == crate::layout::NCM_TX_SLOT_BYTES
);
const _: () = assert!(
    NtbParameters::BAO1X_DEFAULT.dw_ntb_out_max_size as usize == crate::layout::NCM_RX_SLOT_BYTES
);
