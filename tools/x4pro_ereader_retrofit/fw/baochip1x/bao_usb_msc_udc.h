/*
 * bao_usb_msc_udc.h — Baochip-1x Corigine USB 2.0 HS 480 Mbps UDC & SCSI BOT MSC (Rev K)
 *
 * Implements (closing R3-CRIT-11):
 *   - Full 20 KiB (5x 4 KiB pages) IFRAM working set: ERST, 32-TRB Event Ring,
 *     Device Context EPCX (indexed by pei - 2!), EP0 (16 TRB) & EP1..4 IN/OUT
 *     (64 TRB) Transfer Rings with LINK TRB wrap, cycle-bit toggle, AND credit check!
 *   - 18-register PHY tuning + double SOFT_RESET + 72-word dummy read + EP0 primer
 *   - Complete USB 2.0 HS EP0 enumeration: GET_DESCRIPTOR (Device, Config+Interface+
 *     Bulk 512B EPs, Device Qualifier, Strings 0..3 in IFRAM), GET_STATUS,
 *     CLEAR_FEATURE(ENDPOINT_HALT), SET_FEATURE, SET_ADDRESS, SET_CONFIGURATION,
 *     MSC GET_MAX_LUN (0xFE) & BULK_ONLY_MASS_STORAGE_RESET (0xFF)
 *   - IRQ_ARRAY1 (NVIC 145) handler + dcd_corigine_poll_pending_events() wedge fix
 *   - Streaming multi-chunk > 4 KiB (1..65535 sectors!) READ_10 & WRITE_10
 *   - Deferred PC13 (EMS4000RSW) hardware SE0 disconnect AFTER TRANSFER_EVENT confirms CSW ACK!
 */

#ifndef BAO_USB_MSC_UDC_H
#define BAO_USB_MSC_UDC_H

#include "bao_x4p_board.h"
#include "bao_sd_spi_bio_dma.h"

#ifdef __cplusplus
extern "C" {
#endif

/* Corigine reversed direction convention */
#define BAO_UDC_DIR_IN            0u /* Device -> Host (even PEI: 0,2,4,6,8) */
#define BAO_UDC_DIR_OUT           1u /* Host -> Device (odd  PEI: 1,3,5,7,9) */
#define BAO_UDC_PEI(ep, dir)      ((uint32_t)(ep) * 2u + ((uint32_t)(dir) & 1u))

#define BAO_UDC_EP_TYPE_ISO_IN    1u
#define BAO_UDC_EP_TYPE_BULK_IN   2u
#define BAO_UDC_EP_TYPE_INTR_IN   3u
#define BAO_UDC_EP_TYPE_ISO_OUT   5u
#define BAO_UDC_EP_TYPE_BULK_OUT  6u
#define BAO_UDC_EP_TYPE_INTR_OUT  7u

/* TRB types in dw3[15:10] */
#define BAO_TRB_TYPE_XFER_NORMAL  1u
#define BAO_TRB_TYPE_DATA_STAGE   3u
#define BAO_TRB_TYPE_STATUS_STAGE 4u
#define BAO_TRB_TYPE_LINK         6u
#define BAO_TRB_TYPE_EV_TRANSFER  32u
#define BAO_TRB_TYPE_EV_CMD_COMP  33u
#define BAO_TRB_TYPE_EV_PORT_CHG  34u
#define BAO_TRB_TYPE_SETUP_PKT    40u

#define BAO_TRB_CYCLE             (1u << 0)
#define BAO_TRB_LINK_TOGGLE_CYCLE (1u << 1)
#define BAO_TRB_ISP               (1u << 2)
#define BAO_TRB_IOC               (1u << 5)
#define BAO_TRB_TYPE_SHIFT        10u
#define BAO_TRB_TYPE_MASK         (0x3Fu << 10)
#define BAO_TRB_DIR_IN_BIT        (1u << 16)
#define BAO_TRB_SET_ADDR_BIT      (1u << 17)
#define BAO_TRB_SETUP_TAG_SHIFT   21u
#define BAO_TRB_TD_SIZE_ONE       (1u << 18) /* Mandatory on Corigine bulk TRBs */

#define BAO_UDC_EV_RING_LEN       32u
#define BAO_UDC_EP0_RING_LEN      16u
#define BAO_UDC_BULK_RING_LEN     64u
#define BAO_UDC_NUM_BULK_PEIS     8u  /* PEIs 2..9 (EP1..4 IN/OUT) */
#define BAO_UDC_MSC_EP_NUM        1u
#define BAO_UDC_MSC_PEI_IN        BAO_UDC_PEI(BAO_UDC_MSC_EP_NUM, BAO_UDC_DIR_IN)       /* 2 */
#define BAO_UDC_MSC_PEI_OUT       BAO_UDC_PEI(BAO_UDC_MSC_EP_NUM, BAO_UDC_DIR_OUT)      /* 3 */
#define BAO_UDC_CDC_DATA_EP_NUM   2u
#define BAO_UDC_CDC_PEI_IN        BAO_UDC_PEI(BAO_UDC_CDC_DATA_EP_NUM, BAO_UDC_DIR_IN)  /* 4 */
#define BAO_UDC_CDC_PEI_OUT       BAO_UDC_PEI(BAO_UDC_CDC_DATA_EP_NUM, BAO_UDC_DIR_OUT) /* 5 */
#define BAO_UDC_CDC_NOTIF_EP_NUM  3u
#define BAO_UDC_CDC_PEI_NOTIF     BAO_UDC_PEI(BAO_UDC_CDC_NOTIF_EP_NUM, BAO_UDC_DIR_IN) /* 6 */
#define BAO_UDC_HS_BULK_MPS       512u
#define BAO_UDC_FS_BULK_MPS       64u
#define BAO_UDC_CDC_INTR_MPS      16u
#define BAO_USB_CDC_RING_SIZE     512u
#define BAO_UDC_PHY_INIT_COUNT    18u
#define BAO_MSC_CHUNK_MAX_SECTORS 8u  /* 4096 B / 512 B per IFRAM chunk */

/* USB 2.0 Standard, MSC & CDC ACM Class-Specific Request & Descriptor Types */
#define BAO_USB_REQ_GET_STATUS                 0x00u
#define BAO_USB_REQ_CLEAR_FEATURE              0x01u
#define BAO_USB_REQ_SET_FEATURE                0x03u
#define BAO_USB_REQ_SET_ADDRESS                0x05u
#define BAO_USB_REQ_GET_DESCRIPTOR             0x06u
#define BAO_USB_REQ_SET_CONFIGURATION          0x09u
#define BAO_USB_REQ_CDC_SET_LINE_CODING        0x20u
#define BAO_USB_REQ_CDC_GET_LINE_CODING        0x21u
#define BAO_USB_REQ_CDC_SET_CONTROL_LINE_STATE 0x22u
#define BAO_USB_REQ_MSC_GET_MAX_LUN            0xFEu
#define BAO_USB_REQ_MSC_BOT_RESET              0xFFu

/* USB DFU 1.1 Class-Specific Requests & States (Stage-A Recovery @ 0x6006_0000, NEW-5) */
#define BAO_USB_REQ_DFU_DETACH                 0x00u
#define BAO_USB_REQ_DFU_DNLOAD                 0x01u
#define BAO_USB_REQ_DFU_UPLOAD                 0x02u
#define BAO_USB_REQ_DFU_GETSTATUS              0x03u
#define BAO_USB_REQ_DFU_CLRSTATUS              0x04u
#define BAO_USB_REQ_DFU_GETSTATE               0x05u
#define BAO_USB_REQ_DFU_ABORT                  0x06u

#define BAO_DFU_STATUS_OK                      0x00u
#define BAO_DFU_ERR_TARGET                     0x01u
#define BAO_DFU_ERR_WRITE                      0x03u
#define BAO_DFU_ERR_VERIFY                     0x07u
#define BAO_DFU_ERR_ADDRESS                    0x08u
#define BAO_DFU_ERR_FIRMWARE                   0x0Bu
#define BAO_DFU_ERR_STALLEDPKT                 0x0Fu

#define BAO_DFU_STATE_APP_IDLE                 0u
#define BAO_DFU_STATE_APP_DETACH               1u
#define BAO_DFU_STATE_IDLE                     2u
#define BAO_DFU_STATE_DNLOAD_SYNC              3u
#define BAO_DFU_STATE_DNBUSY                   4u
#define BAO_DFU_STATE_DNLOAD_IDLE              5u
#define BAO_DFU_STATE_MANIFEST_SYNC            6u
#define BAO_DFU_STATE_MANIFEST                 7u
#define BAO_DFU_STATE_MANIFEST_WAIT_RESET      8u
#define BAO_DFU_STATE_UPLOAD_IDLE              9u
#define BAO_DFU_STATE_ERROR                    10u

#define BAO_USB_DESC_DEVICE                    0x01u
#define BAO_USB_DESC_CONFIGURATION             0x02u
#define BAO_USB_DESC_STRING                    0x03u
#define BAO_USB_DESC_INTERFACE                 0x04u
#define BAO_USB_DESC_ENDPOINT                  0x05u
#define BAO_USB_DESC_DEVICE_QUALIFIER          0x06u
#define BAO_USB_DESC_OTHER_SPEED_CONFIG        0x07u
#define BAO_USB_DESC_INTERFACE_ASSOC           0x0Bu
#define BAO_USB_DESC_CS_INTERFACE              0x24u
#define BAO_USB_CDC_CONFIG_TOTAL_LEN           98u

typedef struct {
    uint32_t seg_addr_lo;
    uint32_t seg_addr_hi;
    uint32_t seg_size;
    uint32_t reserved;
} bao_udc_erst_entry_t;

typedef struct {
    uint32_t dw0;
    uint32_t dw1;
    uint32_t dw2;
    uint32_t dw3;
} bao_udc_trb_t;

typedef struct {
    uint32_t dw0;
    uint32_t dw1;
    uint32_t dw2;
    uint32_t dw3;
} bao_udc_epcx_t;

/* Exact 20 KiB (20,480 B = 5 x 4 KiB pages) IFRAM working set */
typedef struct {
    bao_udc_erst_entry_t erst[16];                              /* 0x0000:   256 B */
    bao_udc_trb_t        event_ring[BAO_UDC_EV_RING_LEN];       /* 0x0100:   512 B */
    bao_udc_epcx_t       epcx[32];                              /* 0x0300:   512 B (indexed by pei-2) */
    bao_udc_trb_t        ep0_ring[BAO_UDC_EP0_RING_LEN];        /* 0x0500:   256 B */
    bao_udc_trb_t        ep_rings[BAO_UDC_NUM_BULK_PEIS][BAO_UDC_BULK_RING_LEN]; /* 0x0600: 8192 B */
    uint8_t              ep0_stage[256];                        /* 0x2600:   256 B */
    uint8_t              ep_stage[10][512];                     /* 0x2700:  5120 B */
    uint8_t              msc_bulk_buf[4096];                    /* 0x3B00:  4096 B (8 sectors) */
    uint8_t              reserved[1280];                        /* 0x4B00:  1280 B */
} bao_udc_ifram_t;

_Static_assert(sizeof(bao_udc_ifram_t) == 20480u, "Corigine UDC IFRAM layout must be exactly 20 KiB");

/* SCSI Bulk-Only Transport CBW (31 bytes) & CSW (13 bytes) */
#define BAO_MSC_CBW_SIGNATURE     0x43425355u /* 'USBC' */
#define BAO_MSC_CSW_SIGNATURE     0x53425355u /* 'USBS' */
#define BAO_MSC_CSW_STATUS_OK     0u
#define BAO_MSC_CSW_STATUS_FAIL   1u
#define BAO_MSC_CSW_STATUS_PHASE  2u

#define BAO_SCSI_TEST_UNIT_READY  0x00u
#define BAO_SCSI_REQUEST_SENSE    0x03u
#define BAO_SCSI_INQUIRY          0x12u
#define BAO_SCSI_MODE_SENSE_6           0x1Au
#define BAO_SCSI_START_STOP_UNIT        0x1Bu
#define BAO_SCSI_READ_FORMAT_CAPACITIES 0x23u
#define BAO_SCSI_READ_CAPACITY_10       0x25u
#define BAO_SCSI_READ_10                0x28u
#define BAO_SCSI_WRITE_10               0x2Au

typedef struct {
    uint32_t enqueue;
    uint32_t ring_len;
    uint32_t pending_trbs; /* Credit tracker: must stay < ring_len - 1 (R3-CRIT-11) */
    uint8_t  pcs;          /* Producer Cycle State (starts 1, toggles on LINK TRB wrap) */
    uint32_t wrap_count;
} bao_udc_ring_state_t;

typedef enum {
    BAO_MSC_PHASE_CBW      = 0, /* IDLE: awaiting 31 B CBW on EP1_OUT */
    BAO_MSC_PHASE_DATA_IN  = 1, /* Active single/multi-chunk DATA_IN TRB in flight on EP1_IN */
    BAO_MSC_PHASE_DATA_OUT = 2, /* Active single/multi-chunk DATA_OUT TRB in flight on EP1_OUT */
    BAO_MSC_PHASE_CSW      = 3, /* Active 13 B CSW_IN TRB in flight on EP1_IN */
    BAO_MSC_PHASE_EJECTED  = 4  /* Detached via deferred PC13 open-drain SE0 after CSW ACK */
} bao_msc_phase_t;

#define BAO_MSC_PHASE_IDLE   BAO_MSC_PHASE_CBW
#define BAO_MSC_PHASE_CSW_IN BAO_MSC_PHASE_CSW

/* 7-byte USB CDC PSTN Line Coding Structure */
typedef struct {
    uint32_t dw_dte_rate;   /* Baud rate (default 115200) */
    uint8_t  b_char_format; /* 0 = 1 stop bit, 1 = 1.5, 2 = 2 */
    uint8_t  b_parity_type; /* 0 = None, 1 = Odd, 2 = Even */
    uint8_t  b_data_bits;   /* 5, 6, 7, 8 (default 8) */
} bao_cdc_line_coding_t;

typedef struct {
    uint32_t             ifram_phys;
    bao_udc_ifram_t     *ifram;
    uint32_t             ev_dequeue;
    uint8_t              ev_ccs; /* Consumer Cycle State (starts 1) */
    bao_udc_ring_state_t ep0_state;
    bao_udc_ring_state_t ep_states[BAO_UDC_NUM_BULK_PEIS];

    bool                 initialized;
    bool                 connected;
    bool                 configured;
    bool                 ejected;
    bool                 pending_eject_disconnect; /* Deferred PC13 SE0 until CSW ACK! */
    uint8_t              usb_addr;
    uint8_t              speed;
    uint8_t              last_setup_tag;
    uint16_t             last_ep0_tx_len;
    uint32_t             ep_halted_mask;
    uint32_t             irq_events_processed;
    uint32_t             wedge_recoveries;

    /* SCSI BOT MSC state (supports multi-chunk streaming 1..65535 sectors!) */
    bao_blkdev_t        *blkdev;
    bao_msc_phase_t      msc_phase;
    bool                 msc_bot_reset_recovery_req; /* R1-M14: Latched bulk stall on invalid CBW until BOT Reset! */
    uint32_t             cbw_tag;
    uint32_t             cbw_data_len;
    uint8_t              cbw_flags;
    uint32_t             pending_lba;
    uint32_t             pending_sectors;
    uint32_t             stream_lba;
    uint32_t             stream_sectors_rem;
    uint32_t             stream_chunk_sectors;
    uint32_t             stream_bytes_done;
    uint8_t              csw_status;
    uint8_t              sense_key;
    uint8_t              sense_asc;

    /* Composite USB 2.0 HS CDC ACM Virtual Serial Console State (EP2 PEI 4/5 + EP3 PEI 6) */
    bao_cdc_line_coding_t cdc_line_coding;
    bool                 cdc_dtr;
    bool                 cdc_rts;
    bool                 cdc_awaiting_line_coding;
    bool                 cdc_tx_inflight;
    uint16_t             cdc_last_tx_len;
    uint16_t             cdc_rx_head;
    uint16_t             cdc_rx_tail;
    uint16_t             cdc_rx_count;
    uint16_t             cdc_tx_head;
    uint16_t             cdc_tx_tail;
    uint16_t             cdc_tx_count;
    uint8_t              cdc_rx_ring[BAO_USB_CDC_RING_SIZE];
    uint8_t              cdc_tx_ring[BAO_USB_CDC_RING_SIZE];

    /* USB DFU 1.1 EP0 Recovery State (Stage-A Boot0 -> Main SRAM 0x6102_0000 staging, NEW-5) */
    bool                 dfu_mode_enabled;
    bool                 dfu_manifest_ready;
    bool                 dfu_detach_requested;
    uint8_t              dfu_status;
    uint8_t              dfu_state;
    uint16_t             dfu_expected_block;
    uint16_t             dfu_awaiting_dnload_len;
    uint8_t             *dfu_stage_base;
    uint32_t             dfu_stage_cap;
    uint32_t             dfu_bytes_staged;
} bao_usb_msc_ctx_t;

/* --- Mandatory PC13 (EMS4000RSW) Hardware SE0 Switch --- */
void bao_usb_se0_disconnect(bao_usb_msc_ctx_t *ctx, uint32_t hold_ms);
void bao_usb_se0_connect(bao_usb_msc_ctx_t *ctx);
void tud_disconnect_bao(bao_usb_msc_ctx_t *ctx);

/* --- Corigine UDC Core, DFU 1.1 EP0 & Ring Operations --- */
int  bao_udc_init(bao_usb_msc_ctx_t *ctx, bao_blkdev_t *blkdev);
int  bao_udc_init_dfu(bao_usb_msc_ctx_t *ctx, uint8_t *stage_base, uint32_t stage_cap);
int  bao_udc_ep_open(bao_usb_msc_ctx_t *ctx, uint8_t ep_num, uint8_t dir,
                     uint8_t ep_type, uint16_t mps);
int  bao_udc_enqueue_bulk_trb(bao_usb_msc_ctx_t *ctx, uint32_t pei,
                              uint32_t buf_phys, uint32_t len);
void bao_udc_ring_reclaim(bao_usb_msc_ctx_t *ctx, uint32_t pei, uint32_t count);
int  bao_udc_irq_handler(bao_usb_msc_ctx_t *ctx);
int  dcd_corigine_poll_pending_events(bao_usb_msc_ctx_t *ctx);

/* --- SCSI Bulk-Only Transport & Partial-Sector RMW Processing --- */
int  bao_msc_handle_cbw_len(bao_usb_msc_ctx_t *ctx, const uint8_t *cbw, uint32_t rx_len);
int  bao_msc_handle_cbw(bao_usb_msc_ctx_t *ctx, const uint8_t cbw[31]);
int  bao_msc_handle_data_in_done(bao_usb_msc_ctx_t *ctx);
int  bao_msc_handle_data_out(bao_usb_msc_ctx_t *ctx, const uint8_t *data, uint32_t len);
int  bao_msc_read_bytes(bao_usb_msc_ctx_t *ctx, uint32_t lba, uint32_t byte_offset,
                        uint8_t *dst, uint32_t len);
int  bao_msc_write_bytes(bao_usb_msc_ctx_t *ctx, uint32_t lba, uint32_t byte_offset,
                         const uint8_t *src, uint32_t len);

/* --- Composite USB 2.0 HS CDC ACM Virtual Serial Console (Non-Blocking) --- */
int  bao_usb_cdc_write(bao_usb_msc_ctx_t *ctx, const uint8_t *data, uint32_t len,
                       uint32_t *out_written);
int  bao_usb_cdc_read(bao_usb_msc_ctx_t *ctx, uint8_t *dst, uint32_t max_len,
                      uint32_t *out_read);

#ifdef __cplusplus
}
#endif

#endif /* BAO_USB_MSC_UDC_H */
