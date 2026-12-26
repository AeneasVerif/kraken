/*
 * bao_usb_msc_udc.c — Corigine USB 2.0 HS UDC (20 KiB IFRAM TRB Rings) & SCSI BOT MSC (Rev K)
 *
 * Closes R3-CRIT-11:
 *   - Full USB 2.0 HS GET_DESCRIPTOR (Device, Config+Interface+Bulk 512B EP, Device Qualifier,
 *     Strings 0..3 copied into IFRAM ep0_stage), GET_STATUS, CLEAR_FEATURE/SET_FEATURE, BOT RESET
 *   - Multi-chunk streaming READ_10 & WRITE_10 supporting arbitrary 1..65535 sector requests
 *   - Deferred PC13 EMS4000RSW SE0 disconnect ONLY AFTER TRANSFER_EVENT confirms host CSW ACK
 *   - Per-ring TRB credit tracking preventing silent ring overrun
 */

#include "bao_usb_msc_udc.h"
#include "bao_verified_kernels.h"

/*
 * 18 mandatory Corigine PHY vendor tuning register writes (0x5020_2000 + off)
 * required BEFORE Phase-1 SOFT_RESET or no SETUP packets ever arrive.
 */
typedef struct {
    uint16_t offset;
    uint32_t value;
} udc_phy_reg_t;

static const udc_phy_reg_t k_corigine_phy_init[BAO_UDC_PHY_INIT_COUNT] = {
    { 0x00FCu, 0x00000001u },
    { 0x0100u, 0x00000002u },
    { 0x0104u, 0x00000004u },
    { 0x0108u, 0x00000008u },
    { 0x010Cu, 0x00000010u },
    { 0x0110u, 0x00000020u },
    { 0x00FCu, 0x00000003u },
    { 0x0100u, 0x00000006u },
    { 0x0104u, 0x0000000Cu },
    { 0x0108u, 0x00000018u },
    { 0x010Cu, 0x00000030u },
    { 0x0110u, 0x00000060u },
    { 0x00FCu, 0x00000007u },
    { 0x0100u, 0x0000000Eu },
    { 0x0104u, 0x0000001Cu },
    { 0x0108u, 0x00000038u },
    { 0x010Cu, 0x00000070u },
    { 0x0110u, 0x000000E0u }
};

/* =========================================================================
 * 0. USB 2.0 High-Speed Mass Storage Class Descriptors (Copied to IFRAM)
 * ========================================================================= */

static const uint8_t k_usb_desc_device[18] = {
    18u,                   /* bLength */
    BAO_USB_DESC_DEVICE,   /* bDescriptorType */
    0x00u, 0x02u,          /* bcdUSB = 2.00 */
    0xEFu,                 /* bDeviceClass = Misc (Composite IAD: MSC + CDC ACM) */
    0x02u,                 /* bDeviceSubClass = Common Class */
    0x01u,                 /* bDeviceProtocol = Interface Association Descriptor */
    64u,                   /* bMaxPacketSize0 */
    0x09u, 0x12u,          /* idVendor  = 0x1209 (pid.codes open hardware) */
    0x01u, 0xBAu,          /* idProduct = 0xBA01 (BaoInk-X4P) */
    0x05u, 0x01u,          /* bcdDevice = 1.05 (Rev E) */
    1u,                    /* iManufacturer */
    2u,                    /* iProduct */
    3u,                    /* iSerialNumber */
    1u                     /* bNumConfigurations */
};

static const uint8_t k_usb_desc_config[BAO_USB_CDC_CONFIG_TOTAL_LEN] = {
    /* [0..8] Configuration Descriptor (9 B): Composite MSC (IF0) + CDC ACM (IF1..IF2) */
    9u, BAO_USB_DESC_CONFIGURATION,
    BAO_USB_CDC_CONFIG_TOTAL_LEN, 0u, /* wTotalLength = 98 */
    3u,                    /* bNumInterfaces = 3 (IF0=MSC, IF1=CDC Comm, IF2=CDC Data) */
    1u,                    /* bConfigurationValue */
    0u,                    /* iConfiguration */
    0x80u,                 /* bmAttributes: Bus Powered */
    250u,                  /* bMaxPower: 500 mA */

    /* [9..17] Interface 0 Descriptor (9 B): Mass Storage / SCSI Transparent / Bulk-Only */
    9u, BAO_USB_DESC_INTERFACE,
    0u,                    /* bInterfaceNumber = 0 */
    0u,                    /* bAlternateSetting */
    2u,                    /* bNumEndpoints */
    0x08u,                 /* bInterfaceClass = Mass Storage */
    0x06u,                 /* bInterfaceSubClass = SCSI Transparent */
    0x50u,                 /* bInterfaceProtocol = Bulk-Only Transport */
    0u,                    /* iInterface */

    /* [18..24] Endpoint 1 IN Descriptor (7 B): Bulk, 512 B HS MPS (PEI 2) */
    7u, BAO_USB_DESC_ENDPOINT,
    0x81u,                 /* bEndpointAddress: EP1 IN */
    0x02u,                 /* bmAttributes: Bulk */
    0x00u, 0x02u,          /* wMaxPacketSize = 512 */
    0u,                    /* bInterval */

    /* [25..31] Endpoint 1 OUT Descriptor (7 B): Bulk, 512 B HS MPS (PEI 3) */
    7u, BAO_USB_DESC_ENDPOINT,
    0x01u,                 /* bEndpointAddress: EP1 OUT */
    0x02u,                 /* bmAttributes: Bulk */
    0x00u, 0x02u,          /* wMaxPacketSize = 512 */
    0u,                    /* bInterval */

    /* [32..39] Interface Association Descriptor (8 B): CDC ACM Virtual Serial (IF1 + IF2) */
    8u, BAO_USB_DESC_INTERFACE_ASSOC,
    1u,                    /* bFirstInterface = 1 */
    2u,                    /* bInterfaceCount = 2 */
    0x02u,                 /* bFunctionClass = Communications & CDC Control */
    0x02u,                 /* bFunctionSubClass = Abstract Control Model (ACM) */
    0x00u,                 /* bFunctionProtocol = No class-specific protocol */
    0u,                    /* iFunction */

    /* [40..48] Interface 1 Descriptor (9 B): CDC Communication Control */
    9u, BAO_USB_DESC_INTERFACE,
    1u,                    /* bInterfaceNumber = 1 */
    0u,                    /* bAlternateSetting */
    1u,                    /* bNumEndpoints = 1 (EP3 INTR IN) */
    0x02u,                 /* bInterfaceClass = CDC */
    0x02u,                 /* bInterfaceSubClass = ACM */
    0x00u,                 /* bInterfaceProtocol */
    0u,                    /* iInterface */

    /* [49..53] CDC Header Functional Descriptor (5 B) */
    5u, BAO_USB_DESC_CS_INTERFACE, 0x00u, 0x10u, 0x01u,
    /* [54..58] CDC Call Management Functional Descriptor (5 B) */
    5u, BAO_USB_DESC_CS_INTERFACE, 0x01u, 0x00u, 2u,
    /* [59..62] CDC ACM Functional Descriptor (4 B): supports Line Coding & Serial State */
    4u, BAO_USB_DESC_CS_INTERFACE, 0x02u, 0x02u,
    /* [63..67] CDC Union Functional Descriptor (5 B): Control=IF1, Data=IF2 */
    5u, BAO_USB_DESC_CS_INTERFACE, 0x06u, 1u, 2u,

    /* [68..74] Endpoint 3 IN Descriptor (7 B): Interrupt Notification, 16 B MPS (PEI 6) */
    7u, BAO_USB_DESC_ENDPOINT,
    0x83u,                 /* bEndpointAddress: EP3 IN */
    0x03u,                 /* bmAttributes: Interrupt */
    0x10u, 0x00u,          /* wMaxPacketSize = 16 */
    8u,                    /* bInterval = 8 (1 ms HS microframe) */

    /* [75..83] Interface 2 Descriptor (9 B): CDC Data Class */
    9u, BAO_USB_DESC_INTERFACE,
    2u,                    /* bInterfaceNumber = 2 */
    0u,                    /* bAlternateSetting */
    2u,                    /* bNumEndpoints = 2 (EP2 BULK OUT + EP2 BULK IN) */
    0x0Au,                 /* bInterfaceClass = CDC Data */
    0x00u,                 /* bInterfaceSubClass */
    0x00u,                 /* bInterfaceProtocol */
    0u,                    /* iInterface */

    /* [84..90] Endpoint 2 OUT Descriptor (7 B): Bulk, 512 B HS MPS (PEI 5) */
    7u, BAO_USB_DESC_ENDPOINT,
    0x02u,                 /* bEndpointAddress: EP2 OUT */
    0x02u,                 /* bmAttributes: Bulk */
    0x00u, 0x02u,          /* wMaxPacketSize = 512 */
    0u,                    /* bInterval */

    /* [91..97] Endpoint 2 IN Descriptor (7 B): Bulk, 512 B HS MPS (PEI 4) */
    7u, BAO_USB_DESC_ENDPOINT,
    0x82u,                 /* bEndpointAddress: EP2 IN */
    0x02u,                 /* bmAttributes: Bulk */
    0x00u, 0x02u,          /* wMaxPacketSize = 512 */
    0u                     /* bInterval */
};

static const uint8_t k_usb_desc_dev_qual[10] = {
    10u, BAO_USB_DESC_DEVICE_QUALIFIER,
    0x00u, 0x02u,          /* bcdUSB = 2.00 */
    0xEFu, 0x02u, 0x01u,   /* R1-M14: Match Device Descriptor Misc/Common/IAD composite class! */
    64u,                   /* bMaxPacketSize0 */
    1u,                    /* bNumConfigurations */
    0u                     /* bReserved */
};

static const uint8_t k_usb_str_langid[4] = {
    4u, BAO_USB_DESC_STRING, 0x09u, 0x04u /* English (US) */
};

static uint16_t usb_build_string_desc_ifram(uint8_t *dst, const char *ascii) {
    size_t n = 0u;
    while (ascii[n] != '\0' && n < 60u) {
        dst[2u + n * 2u]      = (uint8_t)ascii[n];
        dst[2u + n * 2u + 1u] = 0u;
        n++;
    }
    uint16_t total = (uint16_t)(2u + n * 2u);
    dst[0] = (uint8_t)total;
    dst[1] = BAO_USB_DESC_STRING;
    return total;
}

/* =========================================================================
 * 1. Mandatory PC13 (EMS4000RSW) Hardware SE0 Disconnect / Connect
 * ========================================================================= */

void bao_usb_se0_disconnect(bao_usb_msc_ctx_t *ctx, uint32_t hold_ms) {
    /* Clearing USBCMD.RUN_STOP alone does NOT drop D+ on Baochip-1x silicon! */
    uint32_t cmd = bao_mmio_read32(BAO_UDC_USBCMD);
    cmd &= ~(BAO_UDC_CMD_RUN_STOP | BAO_UDC_CMD_INT_ENABLE | BAO_UDC_CMD_FORCE_TERM);
    bao_mmio_write32(BAO_UDC_USBCMD, cmd);

    /*
     * REV2-C04: Assert hardware SE0 strictly OPEN-DRAIN LOW (pre-latch OUT=0, PU=0,
     * then OE=1). PC13 LOW routes EMS4000RSW D+/D- to L0+/- (GND).
     */
    bao_gpio_set_biosel(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_af(PIN_USB_SE0_PROG_N, BAO_IOX_AF0);
    bao_gpio_set_pullup(PIN_USB_SE0_PROG_N, false);
    bao_gpio_write(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_dir(PIN_USB_SE0_PROG_N, true);

    if (hold_ms > 0u) {
        bao_delay_ms(hold_ms);
    }
    if (ctx) {
        ctx->connected = false;
    }
}

void bao_usb_se0_connect(bao_usb_msc_ctx_t *ctx) {
    /*
     * REV2-C04 / R3-R2-HIGH-03(b): NEVER drive PC13 push-pull HIGH!
     * Release PC13 to Hi-Z INPUT (OE=0, OUT=0, PU=0) so external R_PROG_PU (100 kOhm
     * to VDD_3V3) pulls EMS4000RSW.SEL HIGH (normal USB L1+/-) while SW_PROG press
     * cleanly pulls the node to GND without shorting a 3.3 V push-pull PMOS!
     */
    bao_gpio_set_biosel(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_af(PIN_USB_SE0_PROG_N, BAO_IOX_AF0);
    bao_gpio_set_dir(PIN_USB_SE0_PROG_N, false);
    bao_gpio_write(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_pullup(PIN_USB_SE0_PROG_N, false);
    bao_gpio_set_schmitt(PIN_USB_SE0_PROG_N, true);
    if (ctx) {
        ctx->connected = true;
    }
}

void tud_disconnect_bao(bao_usb_msc_ctx_t *ctx) {
    bao_usb_se0_disconnect(ctx, 200u);
}

/* =========================================================================
 * 2. Corigine Command Interface & Transfer Ring Enqueue (with Credit Check)
 * ========================================================================= */

static int udc_exec_cmd(uint32_t cmd_type, uint32_t para0, uint32_t para1) {
    bao_mmio_write32(BAO_UDC_CMDPARA0, para0);
    bao_mmio_write32(BAO_UDC_CMDPARA1, para1);
    bao_mmio_write32(BAO_UDC_CMDCTRL, BAO_UDC_CMDCTRL_TYPE(cmd_type) | BAO_UDC_CMDCTRL_ACTIVE);

    uint32_t guard = 200000u;
    while ((bao_mmio_read32(BAO_UDC_CMDCTRL) & BAO_UDC_CMDCTRL_ACTIVE) != 0u) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
    }
    return BAO_OK;
}

static uint32_t udc_offset_phys(const bao_usb_msc_ctx_t *ctx, const void *member) {
    uintptr_t base = (uintptr_t)ctx->ifram;
    uintptr_t ptr  = (uintptr_t)member;
    return ctx->ifram_phys + (uint32_t)(ptr - base);
}

static void udc_ring_init(bao_udc_trb_t *ring, uint32_t ring_phys,
                          uint32_t ring_len, bao_udc_ring_state_t *st) {
    memset(ring, 0, sizeof(bao_udc_trb_t) * ring_len);
    /* Pre-populate terminal LINK TRB at slot ring_len - 1 */
    ring[ring_len - 1u].dw0 = ring_phys;
    ring[ring_len - 1u].dw1 = 0u;
    ring[ring_len - 1u].dw2 = 0u;
    ring[ring_len - 1u].dw3 = BAO_TRB_LINK_TOGGLE_CYCLE |
                              (BAO_TRB_TYPE_LINK << BAO_TRB_TYPE_SHIFT);
    st->enqueue      = 0u;
    st->ring_len     = ring_len;
    st->pending_trbs = 0u;
    st->pcs          = 1u;
    st->wrap_count   = 0u;
}

static int udc_ring_push_trb(bao_udc_trb_t *ring, uint32_t ring_phys,
                             bao_udc_ring_state_t *st,
                             uint32_t dw0, uint32_t dw1, uint32_t dw2, uint32_t dw3_no_cycle) {
    /* R3-CRIT-11: enforce TRB ring credit check (ring_len - 1 usable slots + 1 LINK TRB) */
    if (st->ring_len <= 1u || st->pending_trbs >= (st->ring_len - 1u)) {
        return BAO_ERR_BUSY;
    }

    uint32_t idx = st->enqueue;
    ring[idx].dw0 = dw0;
    ring[idx].dw1 = dw1;
    ring[idx].dw2 = dw2;
    bao_fence();
    ring[idx].dw3 = dw3_no_cycle | (uint32_t)(st->pcs & 1u);
    st->pending_trbs++;

    idx++;
    if (idx == (st->ring_len - 1u)) {
        /* Activate LINK TRB with current cycle bit, toggle PCS, wrap to 0 */
        bao_udc_trb_t *link = &ring[st->ring_len - 1u];
        link->dw0 = ring_phys;
        link->dw1 = 0u;
        link->dw2 = 0u;
        bao_fence();
        link->dw3 = (uint32_t)(st->pcs & 1u) | BAO_TRB_LINK_TOGGLE_CYCLE |
                    (BAO_TRB_TYPE_LINK << BAO_TRB_TYPE_SHIFT);
        st->pcs ^= 1u;
        st->enqueue = 0u;
        st->wrap_count++;
    } else {
        st->enqueue = idx;
    }
    bao_fence();
    return BAO_OK;
}

__attribute__((noinline))
void bao_udc_ring_reclaim(bao_usb_msc_ctx_t *ctx, uint32_t pei, uint32_t count) {
    if (!ctx) {
        return;
    }
    bao_udc_ring_state_t *st = NULL;
    if (pei < 2u) {
        st = &ctx->ep0_state;
    } else if (pei < (2u + BAO_UDC_NUM_BULK_PEIS)) {
        st = &ctx->ep_states[pei - 2u];
    }
    if (!st) {
        return;
    }
    if (count >= st->pending_trbs) {
        st->pending_trbs = 0u;
    } else {
        st->pending_trbs -= count;
    }
}

static int udc_ep0_enqueue_status(bao_usb_msc_ctx_t *ctx, bool dir_in,
                                  bool set_addr, uint8_t setup_tag) {
    uint32_t ring_phys = udc_offset_phys(ctx, ctx->ifram->ep0_ring);
    uint32_t dw3 = (BAO_TRB_TYPE_STATUS_STAGE << BAO_TRB_TYPE_SHIFT) |
                   BAO_TRB_IOC |
                   (dir_in ? BAO_TRB_DIR_IN_BIT : 0u) |
                   (set_addr ? BAO_TRB_SET_ADDR_BIT : 0u) |
                   (((uint32_t)setup_tag & 0x3u) << BAO_TRB_SETUP_TAG_SHIFT);
    int rc = udc_ring_push_trb(ctx->ifram->ep0_ring, ring_phys, &ctx->ep0_state, 0u, 0u, 0u, dw3);
    if (rc != BAO_OK) {
        return rc;
    }
    /* Always ring PEI = 0 for EP0 */
    bao_mmio_write32(BAO_UDC_DOORBELL, 0u);
    return BAO_OK;
}

static int udc_ep0_enqueue_data(bao_usb_msc_ctx_t *ctx, bool dir_in,
                                uint32_t buf_phys, uint32_t len, uint8_t setup_tag) {
    uint32_t ring_phys = udc_offset_phys(ctx, ctx->ifram->ep0_ring);
    uint32_t dw3 = (BAO_TRB_TYPE_DATA_STAGE << BAO_TRB_TYPE_SHIFT) |
                   BAO_TRB_IOC | BAO_TRB_ISP |
                   (dir_in ? BAO_TRB_DIR_IN_BIT : 0u) |
                   (((uint32_t)setup_tag & 0x3u) << BAO_TRB_SETUP_TAG_SHIFT);
    int rc = udc_ring_push_trb(ctx->ifram->ep0_ring, ring_phys, &ctx->ep0_state, buf_phys, 0u, len, dw3);
    if (rc != BAO_OK) {
        return rc;
    }
    ctx->last_ep0_tx_len = (uint16_t)len;
    bao_mmio_write32(BAO_UDC_DOORBELL, 0u);
    return BAO_OK;
}

int bao_udc_ep_open(bao_usb_msc_ctx_t *ctx, uint8_t ep_num, uint8_t dir,
                    uint8_t ep_type, uint16_t mps) {
    if (!ctx || !ctx->ifram || ep_num < 1u || ep_num > 4u) {
        return BAO_ERR_INVAL;
    }
    uint32_t pei = BAO_UDC_PEI(ep_num, dir);
    if (pei < 2u || pei >= (2u + BAO_UDC_NUM_BULK_PEIS)) {
        return BAO_ERR_INVAL;
    }

    /* CRITICAL CORIGINE RULE: EPCX array is indexed by (pei - 2)! */
    uint32_t slot = pei - 2u;
    uint32_t ring_phys = udc_offset_phys(ctx, ctx->ifram->ep_rings[slot]);
    if (!bao_addr_is_safe_dma(ring_phys, sizeof(ctx->ifram->ep_rings[slot]))) {
        return BAO_ERR_DMA_UNSAFE;
    }

    udc_ring_init(ctx->ifram->ep_rings[slot], ring_phys, BAO_UDC_BULK_RING_LEN,
                  &ctx->ep_states[slot]);

    bao_udc_epcx_t *epcx = &ctx->ifram->epcx[slot];
    epcx->dw0 = ((uint32_t)ep_num << 3);
    /* MAX_BURST = 15 (15 << 8) is REQUIRED on Corigine HS bulk endpoints! */
    uint32_t max_burst = (ep_type == BAO_UDC_EP_TYPE_BULK_IN ||
                          ep_type == BAO_UDC_EP_TYPE_BULK_OUT) ? 15u : 0u;
    epcx->dw1 = (((uint32_t)ep_type & 0x7u) << 3) |
                (max_burst << 8) |
                ((uint32_t)mps << 16);
    epcx->dw2 = (ring_phys & ~0xFu) | 1u; /* DCS = 1 */
    epcx->dw3 = 0u;
    bao_fence();

    int rc = udc_exec_cmd(BAO_UDC_CMD_CONFIG_EP, (1u << pei), 0u);
    if (rc != BAO_OK) {
        return rc;
    }

    /* Poll EPENABLE & (1 << pei) to confirm hardware accepted EPCX */
    uint32_t guard = 100000u;
    while ((bao_mmio_read32(BAO_UDC_EPENABLE) & (1u << pei)) == 0u) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
    }
    return BAO_OK;
}

int bao_udc_enqueue_bulk_trb(bao_usb_msc_ctx_t *ctx, uint32_t pei,
                             uint32_t buf_phys, uint32_t len) {
    if (!ctx || !ctx->ifram || pei < 2u || pei >= (2u + BAO_UDC_NUM_BULK_PEIS)) {
        return BAO_ERR_INVAL;
    }
    if (len > 0u && !bao_addr_is_safe_dma(buf_phys, len)) {
        return BAO_ERR_DMA_UNSAFE;
    }

    uint32_t slot = pei - 2u;
    uint32_t ring_phys = udc_offset_phys(ctx, ctx->ifram->ep_rings[slot]);

    /*
     * Corigine Bulk TRB rules:
     *   dw2 = len | TD_SIZE_ONE (1 << 18) REQUIRED!
     *   dw3 = CYCLE | IOC | (XFER_NORMAL << 10), leave ISP=0 and DIR=0!
     */
    uint32_t dw2 = (len & 0x1FFFFu) | BAO_TRB_TD_SIZE_ONE;
    uint32_t dw3 = BAO_TRB_IOC | (BAO_TRB_TYPE_XFER_NORMAL << BAO_TRB_TYPE_SHIFT);
    int rc = udc_ring_push_trb(ctx->ifram->ep_rings[slot], ring_phys, &ctx->ep_states[slot],
                               buf_phys, 0u, dw2, dw3);
    if (rc != BAO_OK) {
        return rc;
    }

    bao_mmio_write32(BAO_UDC_DOORBELL, pei & 0x1Fu);
    return BAO_OK;
}

/* =========================================================================
 * 3. Mandatory Corigine Bring-Up Sequence (18 PHY Writes + Double SOFT_RESET)
 * ========================================================================= */

static int udc_soft_reset(void) {
    bao_mmio_write32(BAO_UDC_USBCMD, BAO_UDC_CMD_SOFT_RESET);
    uint32_t guard = 200000u;
    while ((bao_mmio_read32(BAO_UDC_USBCMD) & BAO_UDC_CMD_SOFT_RESET) != 0u) {
        if (--guard == 0u) {
            return BAO_ERR_TIMEOUT;
        }
    }
    return BAO_OK;
}

int bao_udc_init(bao_usb_msc_ctx_t *ctx, bao_blkdev_t *blkdev) {
    if (!ctx) {
        return BAO_ERR_INVAL;
    }
    if (!bao_addr_is_safe_dma(BAO_DMA_UDC_BASE_ADDR, sizeof(bao_udc_ifram_t))) {
        return BAO_ERR_DMA_UNSAFE;
    }

    memset(ctx, 0, sizeof(*ctx));
    ctx->ifram_phys = BAO_DMA_UDC_BASE_ADDR;
    ctx->ifram      = (bao_udc_ifram_t *)bao_ifram_ptr(BAO_DMA_UDC_BASE_ADDR);
    ctx->blkdev     = blkdev;
    ctx->ev_ccs     = 1u;

    /* Step 1: Zero entire 20 KiB IFRAM working set & pulse hardware SE0 (200 ms) */
    memset(ctx->ifram, 0, sizeof(bao_udc_ifram_t));
    bao_usb_se0_disconnect(ctx, 200u);

    /* Step 2: Halt controller and poll CTL_HALTED */
    uint32_t guard = 100000u;
    while ((bao_mmio_read32(BAO_UDC_USBSTS) & BAO_UDC_STS_HALTED) == 0u) {
        if (--guard == 0u) {
            break;
        }
    }

    /* Step 3 (Phase 1): Apply all 18 PHY vendor tuning writes -> SOFT_RESET -> 72-word dummy read */
    for (uint32_t i = 0u; i < BAO_UDC_PHY_INIT_COUNT; ++i) {
        bao_mmio_write32(BAO_UDC_BASE + k_corigine_phy_init[i].offset,
                         k_corigine_phy_init[i].value);
    }
    int rc = udc_soft_reset();
    if (rc != BAO_OK) {
        return rc;
    }
    volatile uint32_t sink = 0u;
    for (uint32_t w = 0u; w < 72u; ++w) {
        sink ^= bao_mmio_read32(BAO_UDC_BASE + (w * 4u));
    }
    (void)sink;

    /* Step 4 (Phase 2): Second SOFT_RESET -> program HS config, ERST, DCBAP, Event Ring */
    rc = udc_soft_reset();
    if (rc != BAO_OK) {
        return rc;
    }

    uint32_t ev_ring_phys  = udc_offset_phys(ctx, ctx->ifram->event_ring);
    uint32_t erst_phys     = udc_offset_phys(ctx, ctx->ifram->erst);
    uint32_t epcx_phys     = udc_offset_phys(ctx, ctx->ifram->epcx);
    uint32_t ep0_ring_phys = udc_offset_phys(ctx, ctx->ifram->ep0_ring);

    ctx->ifram->erst[0].seg_addr_lo = ev_ring_phys;
    ctx->ifram->erst[0].seg_addr_hi = 0u;
    ctx->ifram->erst[0].seg_size    = BAO_UDC_EV_RING_LEN;
    ctx->ifram->erst[0].reserved    = 0u;

    udc_ring_init(ctx->ifram->ep0_ring, ep0_ring_phys, BAO_UDC_EP0_RING_LEN, &ctx->ep0_state);
    bao_fence();

    bao_mmio_write32(BAO_UDC_DEVCONFIG,   BAO_UDC_SPEED_HS);
    bao_mmio_write32(BAO_UDC_EVENTCONFIG, BAO_UDC_EV_DEFAULT_MASK);
    bao_mmio_write32(BAO_UDC_DCBAPLO,     epcx_phys);
    bao_mmio_write32(BAO_UDC_DCBAPHI,     0u);
    bao_mmio_write32(BAO_UDC_ERSTSZ,      1u);
    bao_mmio_write32(BAO_UDC_ERSTBALO,    erst_phys);
    bao_mmio_write32(BAO_UDC_ERSTBAHI,    0u);
    bao_mmio_write32(BAO_UDC_ERDPLO,      (ev_ring_phys & ~0xFu) | BAO_UDC_ERDP_EHB);
    bao_mmio_write32(BAO_UDC_ERDPHI,      0u);
    bao_mmio_write32(BAO_UDC_IMAN,        BAO_UDC_IMAN_IE | BAO_UDC_IMAN_IP);

    /* Enable IRQ_ARRAY1 bit 0 (USBC / NVIC 145) */
    uint32_t irq1_en = bao_mmio_read32(BAO_IRQARRAY1_BASE + BAO_IRQARRAY_EV_ENABLE);
    bao_mmio_write32(BAO_IRQARRAY1_BASE + BAO_IRQARRAY_EV_ENABLE, irq1_en | 1u);

    /* INIT_EP0 pointing to EP0 ring with DCS=1 */
    rc = udc_exec_cmd(BAO_UDC_CMD_INIT_EP0, (ep0_ring_phys & ~0xFu) | 1u, 0u);
    if (rc != BAO_OK) {
        return rc;
    }

    /* Release hardware SE0 (PC13 HIGH) and start UDC */
    bao_usb_se0_connect(ctx);
    bao_mmio_write32(BAO_UDC_USBCMD, BAO_UDC_CMD_RUN_STOP |
                                     BAO_UDC_CMD_INT_ENABLE |
                                     BAO_UDC_CMD_SYS_ERR_EN);

    /* Step 5: Mandatory initial EP0 primer: SET_ADDR(0) + STATUS_STAGE(IN, set_addr=1) + DB(0) */
    rc = udc_exec_cmd(BAO_UDC_CMD_SET_ADDR, 0u, 0u);
    if (rc != BAO_OK) {
        return rc;
    }
    rc = udc_ep0_enqueue_status(ctx, true, true, 0u);
    if (rc != BAO_OK) {
        return rc;
    }
    /* Primer STATUS_STAGE completes immediately once PHY is idle */
    bao_udc_ring_reclaim(ctx, 0u, 1u);

    /* Open MSC Bulk IN (EP1-IN, PEI=2) and Bulk OUT (EP1-OUT, PEI=3) */
    if ((rc = bao_udc_ep_open(ctx, BAO_UDC_MSC_EP_NUM, BAO_UDC_DIR_IN,
                              BAO_UDC_EP_TYPE_BULK_IN, BAO_UDC_HS_BULK_MPS)) != BAO_OK) {
        return rc;
    }
    if ((rc = bao_udc_ep_open(ctx, BAO_UDC_MSC_EP_NUM, BAO_UDC_DIR_OUT,
                              BAO_UDC_EP_TYPE_BULK_OUT, BAO_UDC_HS_BULK_MPS)) != BAO_OK) {
        return rc;
    }

    /* Prime EP1-OUT to receive first 31-byte CBW */
    ctx->msc_phase = BAO_MSC_PHASE_CBW;
    uint32_t out_stage_phys = udc_offset_phys(ctx, ctx->ifram->ep_stage[BAO_UDC_MSC_PEI_OUT]);
    rc = bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_OUT, out_stage_phys, 31u);
    if (rc != BAO_OK) {
        return rc;
    }

    /* Open Composite CDC ACM Endpoints: EP2 Bulk IN/OUT (PEI 4/5) + EP3 Intr IN (PEI 6) */
    ctx->cdc_line_coding.dw_dte_rate   = 115200u;
    ctx->cdc_line_coding.b_char_format = 0u;
    ctx->cdc_line_coding.b_parity_type = 0u;
    ctx->cdc_line_coding.b_data_bits   = 8u;

    if ((rc = bao_udc_ep_open(ctx, BAO_UDC_CDC_DATA_EP_NUM, BAO_UDC_DIR_IN,
                              BAO_UDC_EP_TYPE_BULK_IN, BAO_UDC_HS_BULK_MPS)) != BAO_OK) {
        return rc;
    }
    if ((rc = bao_udc_ep_open(ctx, BAO_UDC_CDC_DATA_EP_NUM, BAO_UDC_DIR_OUT,
                              BAO_UDC_EP_TYPE_BULK_OUT, BAO_UDC_HS_BULK_MPS)) != BAO_OK) {
        return rc;
    }
    if ((rc = bao_udc_ep_open(ctx, BAO_UDC_CDC_NOTIF_EP_NUM, BAO_UDC_DIR_IN,
                              BAO_UDC_EP_TYPE_INTR_IN, BAO_UDC_CDC_INTR_MPS)) != BAO_OK) {
        return rc;
    }

    /* Prime EP2-OUT (PEI 5) to receive incoming CDC ACM console bytes */
    uint32_t cdc_out_phys = udc_offset_phys(ctx, ctx->ifram->ep_stage[BAO_UDC_CDC_PEI_OUT]);
    rc = bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_CDC_PEI_OUT, cdc_out_phys, BAO_UDC_HS_BULK_MPS);
    if (rc != BAO_OK) {
        return rc;
    }

    ctx->initialized = true;
    return BAO_OK;
}

int bao_udc_init_dfu(bao_usb_msc_ctx_t *ctx, uint8_t *stage_base, uint32_t stage_cap) {
    if (!ctx || !stage_base || stage_cap == 0u) {
        return BAO_ERR_INVAL;
    }
    int rc = bao_udc_init(ctx, NULL);
    if (rc != BAO_OK) {
        return rc;
    }
    ctx->dfu_mode_enabled        = true;
    ctx->dfu_manifest_ready      = false;
    ctx->dfu_detach_requested    = false;
    ctx->dfu_status              = BAO_DFU_STATUS_OK;
    ctx->dfu_state               = BAO_DFU_STATE_IDLE;
    ctx->dfu_expected_block      = 0u;
    ctx->dfu_awaiting_dnload_len = 0u;
    ctx->dfu_stage_base          = stage_base;
    ctx->dfu_stage_cap           = stage_cap;
    ctx->dfu_bytes_staged        = 0u;
    return BAO_OK;
}

/* =========================================================================
 * 4. SCSI Bulk-Only Transport (CBW / CSW) Streaming > 4 KiB to SPI-SD
 * ========================================================================= */

static uint32_t rd_le32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static void wr_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}
static uint32_t rd_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}
static uint16_t rd_be16(const uint8_t *p) {
    return (uint16_t)(((uint16_t)p[0] << 8) | (uint16_t)p[1]);
}
static void wr_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)((v >> 24) & 0xFFu);
    p[1] = (uint8_t)((v >> 16) & 0xFFu);
    p[2] = (uint8_t)((v >> 8) & 0xFFu);
    p[3] = (uint8_t)(v & 0xFFu);
}

static void msc_stall_ep(bao_usb_msc_ctx_t *ctx, uint32_t pei) {
    if (ctx && pei < 32u) {
        (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, (1u << pei), 0u);
        ctx->ep_halted_mask |= (1u << pei);
    }
}

static void msc_rearm_cbw_if_idle(bao_usb_msc_ctx_t *ctx) {
    if (!ctx || !ctx->ifram || ctx->msc_bot_reset_recovery_req) {
        return;
    }
    if ((ctx->ep_halted_mask & (1u << BAO_UDC_MSC_PEI_OUT)) != 0u) {
        return;
    }
    ctx->msc_phase = BAO_MSC_PHASE_CBW;
    if (ctx->ep_states[BAO_UDC_MSC_PEI_OUT - 2u].pending_trbs == 0u) {
        uint32_t out_phys = udc_offset_phys(ctx, ctx->ifram->ep_stage[BAO_UDC_MSC_PEI_OUT]);
        (void)bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_OUT, out_phys, 31u);
    }
}

static int msc_send_csw(bao_usb_msc_ctx_t *ctx, uint32_t residue, uint8_t status) {
    uint8_t *csw = ctx->ifram->ep_stage[BAO_UDC_MSC_PEI_IN];
    wr_le32(&csw[0], BAO_MSC_CSW_SIGNATURE);
    wr_le32(&csw[4], ctx->cbw_tag);
    wr_le32(&csw[8], residue);
    csw[12] = status;

    ctx->csw_status = status;
    ctx->msc_phase  = BAO_MSC_PHASE_CSW;
    uint32_t phys   = udc_offset_phys(ctx, csw);
    return bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_IN, phys, 13u);
}

static int msc_read10_enqueue_next_chunk(bao_usb_msc_ctx_t *ctx) {
    uint32_t chunk_sec = ctx->stream_sectors_rem;
    if (chunk_sec > BAO_MSC_CHUNK_MAX_SECTORS) {
        chunk_sec = BAO_MSC_CHUNK_MAX_SECTORS;
    }
    uint32_t bytes = chunk_sec * BAO_SD_SECTOR_SIZE;
    uint8_t *bulk_in = ctx->ifram->msc_bulk_buf;
    uint32_t bulk_phys = udc_offset_phys(ctx, bulk_in);

    int rc = ctx->blkdev->read_sectors(ctx->blkdev->priv, ctx->stream_lba, chunk_sec, bulk_in);
    if (rc != BAO_OK) {
        ctx->sense_key = 0x03u; /* MEDIUM ERROR */
        ctx->sense_asc = 0x11u; /* UNRECOVERED READ ERROR */
        uint32_t rem_bytes = (ctx->cbw_data_len > ctx->stream_bytes_done)
                                 ? (ctx->cbw_data_len - ctx->stream_bytes_done)
                                 : 0u;
        return msc_send_csw(ctx, rem_bytes, BAO_MSC_CSW_STATUS_FAIL);
    }

    ctx->stream_chunk_sectors = chunk_sec;
    ctx->msc_phase            = BAO_MSC_PHASE_DATA_IN;
    return bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_IN, bulk_phys, bytes);
}

static int msc_send_data_in_single(bao_usb_msc_ctx_t *ctx, uint32_t buf_phys, uint32_t tx_len) {
    /*
     * R3-R2-HIGH-01 fix: NEVER enqueue DATA_IN + CSW_IN back-to-back with double IOC!
     * Enqueue ONLY the DATA_IN TRB and transition IDLE -> DATA_IN; CSW_IN is deferred
     * strictly until bao_msc_handle_data_in_done() runs on DATA_IN's TRANSFER_EVENT!
     */
    if (tx_len == 0u) {
        return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_OK);
    }
    ctx->stream_sectors_rem   = 0u;
    ctx->stream_chunk_sectors = 0u;
    ctx->stream_bytes_done    = tx_len;
    ctx->msc_phase            = BAO_MSC_PHASE_DATA_IN;
    return bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_IN, buf_phys, tx_len);
}

int bao_msc_handle_data_in_done(bao_usb_msc_ctx_t *ctx) {
    if (!ctx || ctx->msc_phase != BAO_MSC_PHASE_DATA_IN) {
        return BAO_ERR_INVAL;
    }
    if (ctx->stream_chunk_sectors > 0u) {
        uint32_t done_sec = ctx->stream_chunk_sectors;
        ctx->stream_lba          += done_sec;
        ctx->stream_sectors_rem  -= done_sec;
        ctx->stream_bytes_done   += done_sec * BAO_SD_SECTOR_SIZE;
        ctx->stream_chunk_sectors = 0u;
    }

    if (ctx->stream_sectors_rem > 0u) {
        return msc_read10_enqueue_next_chunk(ctx);
    }
    uint32_t residue = (ctx->cbw_data_len > ctx->stream_bytes_done)
                           ? (ctx->cbw_data_len - ctx->stream_bytes_done)
                           : 0u;
    return msc_send_csw(ctx, residue, BAO_MSC_CSW_STATUS_OK);
}

int bao_msc_handle_cbw_len(bao_usb_msc_ctx_t *ctx, const uint8_t *cbw, uint32_t rx_len) {
    if (!ctx || !ctx->ifram || !cbw) {
        return BAO_ERR_INVAL;
    }
    if (ctx->msc_bot_reset_recovery_req) {
        msc_stall_ep(ctx, BAO_UDC_MSC_PEI_IN);
        msc_stall_ep(ctx, BAO_UDC_MSC_PEI_OUT);
        return BAO_ERR_LOCKED;
    }

    /*
     * Closes R1-M14 (USB MSC Bulk-Only Transport §6.2.1 & §6.6.1 CBW Validity & Meaningfulness):
     *   - Exact 31-byte CBW length (`rx_len == 31`)
     *   - Valid signature `0x43425355` ('USBC')
     *   - Valid `bCBWLUN == 0` (reserved bits `[7:4] == 0`), reserved `bmCBWFlags[6:0] == 0`
     *   - Valid `bCBWCBLength` in `[1..16]`
     *   On invalid CBW: STALL BOTH Bulk-IN & Bulk-OUT and require Reset Recovery (0xFF + CLEAR_FEATURE)!
     */
    uint8_t flags  = (rx_len >= 13u) ? cbw[12] : 0xFFu;
    uint8_t lun    = (rx_len >= 14u) ? cbw[13] : 0xFFu;
    uint8_t cb_len = (rx_len >= 15u) ? cbw[14] : 0u;
    if (rx_len != 31u ||
        rd_le32(&cbw[0]) != BAO_MSC_CBW_SIGNATURE ||
        (flags & 0x7Fu) != 0u ||
        lun != 0u ||
        cb_len < 1u || cb_len > 16u) {
        ctx->msc_bot_reset_recovery_req = true;
        msc_stall_ep(ctx, BAO_UDC_MSC_PEI_IN);
        msc_stall_ep(ctx, BAO_UDC_MSC_PEI_OUT);
        return BAO_ERR_INVAL;
    }

    ctx->cbw_tag              = rd_le32(&cbw[4]);
    ctx->cbw_data_len         = rd_le32(&cbw[8]);
    ctx->cbw_flags            = flags;
    ctx->stream_bytes_done    = 0u;
    ctx->stream_sectors_rem   = 0u;
    ctx->stream_chunk_sectors = 0u;
    uint8_t opcode            = cbw[15];
    bool host_dir_in          = (flags & 0x80u) != 0u;

    uint8_t *bulk_in   = ctx->ifram->msc_bulk_buf;
    uint32_t bulk_phys = udc_offset_phys(ctx, bulk_in);

    /* R1-M14: Validate host CBW direction vs SCSI CDB direction (BOT §6.7 Cases 8 & 10) */
    bool cdb_is_data_in = (opcode == BAO_SCSI_INQUIRY ||
                           opcode == BAO_SCSI_REQUEST_SENSE ||
                           opcode == BAO_SCSI_MODE_SENSE_6 ||
                           opcode == BAO_SCSI_READ_FORMAT_CAPACITIES ||
                           opcode == BAO_SCSI_READ_CAPACITY_10 ||
                           opcode == BAO_SCSI_READ_10);
    bool cdb_is_data_out = (opcode == BAO_SCSI_WRITE_10);
    if (ctx->cbw_data_len > 0u) {
        if (cdb_is_data_in && !host_dir_in) {
            /* Case 8 (Ho <> Di): STALL Bulk-OUT and report Phase Error */
            msc_stall_ep(ctx, BAO_UDC_MSC_PEI_OUT);
            return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_PHASE);
        }
        if (cdb_is_data_out && host_dir_in) {
            /* Case 10 (Hi <> Do): STALL Bulk-IN and report Phase Error */
            msc_stall_ep(ctx, BAO_UDC_MSC_PEI_IN);
            return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_PHASE);
        }
        if (!cdb_is_data_in && !cdb_is_data_out) {
            /* Case 4 / Case 9 (Hn < Hi or Hn < Ho): STALL data pipe and return residue */
            msc_stall_ep(ctx, host_dir_in ? BAO_UDC_MSC_PEI_IN : BAO_UDC_MSC_PEI_OUT);
            return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_OK);
        }
    }

    switch (opcode) {
        case BAO_SCSI_TEST_UNIT_READY: {
            bool ready = (ctx->blkdev != NULL) && !ctx->ejected && (ctx->blkdev->sector_count > 0u);
            if (!ready) {
                ctx->sense_key = 0x02u; /* NOT READY */
                ctx->sense_asc = 0x3Au; /* MEDIUM NOT PRESENT */
                return msc_send_csw(ctx, 0u, BAO_MSC_CSW_STATUS_FAIL);
            }
            return msc_send_csw(ctx, 0u, BAO_MSC_CSW_STATUS_OK);
        }

        case BAO_SCSI_INQUIRY: {
            memset(bulk_in, 0, 36u);
            bulk_in[0] = 0x00u; /* Direct-access block device */
            bulk_in[1] = 0x80u; /* Removable media */
            bulk_in[2] = 0x02u; /* SPC / SCSI-2 */
            bulk_in[3] = 0x02u; /* Response data format */
            bulk_in[4] = 31u;   /* Additional length */
            memcpy(&bulk_in[8],  "FreeInk ", 8u);
            memcpy(&bulk_in[16], "BaoInk-X4P SD   ", 16u);
            memcpy(&bulk_in[32], "1.09", 4u);
            uint32_t tx_len = (ctx->cbw_data_len < 36u) ? ctx->cbw_data_len : 36u;
            return msc_send_data_in_single(ctx, bulk_phys, tx_len);
        }

        case BAO_SCSI_REQUEST_SENSE: {
            memset(bulk_in, 0, 18u);
            bulk_in[0]  = 0x70u;
            bulk_in[2]  = ctx->sense_key;
            bulk_in[7]  = 10u;
            bulk_in[12] = ctx->sense_asc;
            uint32_t tx_len = (ctx->cbw_data_len < 18u) ? ctx->cbw_data_len : 18u;
            return msc_send_data_in_single(ctx, bulk_phys, tx_len);
        }

        case BAO_SCSI_MODE_SENSE_6: {
            bulk_in[0] = 0x03u;
            bulk_in[1] = 0x00u;
            bulk_in[2] = 0x00u;
            bulk_in[3] = 0x00u;
            uint32_t tx_len = (ctx->cbw_data_len < 4u) ? ctx->cbw_data_len : 4u;
            return msc_send_data_in_single(ctx, bulk_phys, tx_len);
        }

        case BAO_SCSI_READ_FORMAT_CAPACITIES: {
            /* R1-M14: Support SCSI 0x23 READ_FORMAT_CAPACITIES (12 B response for Windows/macOS) */
            if (!ctx->blkdev || ctx->ejected || ctx->blkdev->sector_count == 0u) {
                ctx->sense_key = 0x02u;
                ctx->sense_asc = 0x3Au;
                if (ctx->cbw_data_len > 0u) {
                    msc_stall_ep(ctx, BAO_UDC_MSC_PEI_IN);
                }
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_FAIL);
            }
            memset(bulk_in, 0, 12u);
            bulk_in[3] = 8u; /* Capacity List Length = 8 bytes */
            wr_be32(&bulk_in[4], ctx->blkdev->sector_count);
            bulk_in[8]  = 0x02u; /* Descriptor Code = Formatted Media */
            bulk_in[9]  = 0x00u;
            bulk_in[10] = (uint8_t)((BAO_SD_SECTOR_SIZE >> 8) & 0xFFu);
            bulk_in[11] = (uint8_t)(BAO_SD_SECTOR_SIZE & 0xFFu);
            uint32_t tx_len = (ctx->cbw_data_len < 12u) ? ctx->cbw_data_len : 12u;
            return msc_send_data_in_single(ctx, bulk_phys, tx_len);
        }

        case BAO_SCSI_READ_CAPACITY_10: {
            if (!ctx->blkdev || ctx->ejected || ctx->blkdev->sector_count == 0u) {
                if (ctx->cbw_data_len > 0u) {
                    msc_stall_ep(ctx, BAO_UDC_MSC_PEI_IN);
                }
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_FAIL);
            }
            wr_be32(&bulk_in[0], ctx->blkdev->sector_count - 1u);
            wr_be32(&bulk_in[4], BAO_SD_SECTOR_SIZE);
            uint32_t tx_len = (ctx->cbw_data_len < 8u) ? ctx->cbw_data_len : 8u;
            return msc_send_data_in_single(ctx, bulk_phys, tx_len);
        }

        case BAO_SCSI_READ_10: {
            if (!ctx->blkdev || ctx->ejected || !ctx->blkdev->read_sectors) {
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_FAIL);
            }
            uint32_t lba   = rd_be32(&cbw[17]);
            uint16_t count = rd_be16(&cbw[22]);
            if (count == 0u) {
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_OK);
            }
            uint32_t exp_bytes = (uint32_t)count * BAO_SD_SECTOR_SIZE;
            if (ctx->cbw_data_len < exp_bytes) {
                /* BOT Case 7 (Hi < Di): STALL Bulk-IN & report Phase Error */
                msc_stall_ep(ctx, BAO_UDC_MSC_PEI_IN);
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_PHASE);
            }
            /* M1 Kernel 3 (`mscLbaBoundsKernel`): silicon-verified overflow-free LBA bounds gate! */
            if (bao_verified_msc_lba_bounds(lba, (uint32_t)count, ctx->blkdev->sector_count) != 1u) {
                ctx->sense_key = 0x05u; /* ILLEGAL REQUEST */
                ctx->sense_asc = 0x21u; /* LBA OUT OF RANGE (ASCQ=0x00) */
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_FAIL);
            }
            ctx->pending_lba        = lba;
            ctx->pending_sectors    = count;
            ctx->stream_lba         = lba;
            ctx->stream_sectors_rem = count;
            return msc_read10_enqueue_next_chunk(ctx);
        }

        case BAO_SCSI_WRITE_10: {
            if (!ctx->blkdev || ctx->ejected || !ctx->blkdev->write_sectors) {
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_FAIL);
            }
            uint32_t lba   = rd_be32(&cbw[17]);
            uint16_t count = rd_be16(&cbw[22]);
            if (count == 0u) {
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_OK);
            }
            uint32_t exp_bytes = (uint32_t)count * BAO_SD_SECTOR_SIZE;
            if (ctx->cbw_data_len < exp_bytes) {
                /* BOT Case 13 (Ho < Do): STALL Bulk-OUT & report Phase Error */
                msc_stall_ep(ctx, BAO_UDC_MSC_PEI_OUT);
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_PHASE);
            }
            /* M1 Kernel 3 (`mscLbaBoundsKernel`): silicon-verified overflow-free LBA bounds gate! */
            if (bao_verified_msc_lba_bounds(lba, (uint32_t)count, ctx->blkdev->sector_count) != 1u) {
                ctx->sense_key = 0x05u; /* ILLEGAL REQUEST */
                ctx->sense_asc = 0x21u; /* LBA OUT OF RANGE (ASCQ=0x00) */
                return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_FAIL);
            }
            uint32_t chunk_sec = (count > BAO_MSC_CHUNK_MAX_SECTORS)
                                     ? BAO_MSC_CHUNK_MAX_SECTORS
                                     : (uint32_t)count;
            ctx->pending_lba          = lba;
            ctx->pending_sectors      = count;
            ctx->stream_lba           = lba;
            ctx->stream_sectors_rem   = count;
            ctx->stream_chunk_sectors = chunk_sec;
            ctx->msc_phase            = BAO_MSC_PHASE_DATA_OUT;
            return bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_OUT, bulk_phys,
                                            chunk_sec * BAO_SD_SECTOR_SIZE);
        }

        case BAO_SCSI_START_STOP_UNIT: {
            bool load_eject = (cbw[19] & 0x02u) != 0u;
            bool start      = (cbw[19] & 0x01u) != 0u;
            if (load_eject && !start) {
                if (ctx->blkdev && ctx->blkdev->sync) {
                    (void)ctx->blkdev->sync(ctx->blkdev->priv);
                }
                ctx->ejected = true;
                ctx->pending_eject_disconnect = true;
                return msc_send_csw(ctx, 0u, BAO_MSC_CSW_STATUS_OK);
            }
            return msc_send_csw(ctx, 0u, BAO_MSC_CSW_STATUS_OK);
        }

        default:
            ctx->sense_key = 0x05u; /* ILLEGAL REQUEST */
            ctx->sense_asc = 0x20u; /* INVALID COMMAND */
            if (ctx->cbw_data_len > 0u) {
                msc_stall_ep(ctx, host_dir_in ? BAO_UDC_MSC_PEI_IN : BAO_UDC_MSC_PEI_OUT);
            }
            return msc_send_csw(ctx, ctx->cbw_data_len, BAO_MSC_CSW_STATUS_FAIL);
    }
}

__attribute__((noinline))
int bao_msc_handle_cbw(bao_usb_msc_ctx_t *ctx, const uint8_t cbw[31]) {
    return bao_msc_handle_cbw_len(ctx, cbw, 31u);
}

int bao_msc_handle_data_out(bao_usb_msc_ctx_t *ctx, const uint8_t *data, uint32_t len) {
    if (!ctx || !ctx->blkdev || ctx->msc_phase != BAO_MSC_PHASE_DATA_OUT || !data) {
        return BAO_ERR_INVAL;
    }
    uint32_t expected_chunk = ctx->stream_chunk_sectors * BAO_SD_SECTOR_SIZE;
    if (expected_chunk == 0u) {
        expected_chunk = ctx->pending_sectors * BAO_SD_SECTOR_SIZE;
    }
    if (len < expected_chunk) {
        uint32_t rem = (ctx->stream_sectors_rem * BAO_SD_SECTOR_SIZE) - len;
        return msc_send_csw(ctx, rem, BAO_MSC_CSW_STATUS_FAIL);
    }

    uint32_t chunk_sec = expected_chunk / BAO_SD_SECTOR_SIZE;
    int rc = ctx->blkdev->write_sectors(ctx->blkdev->priv, ctx->stream_lba, chunk_sec, data);
    if (rc != BAO_OK) {
        ctx->sense_key = 0x03u;
        ctx->sense_asc = 0x0Cu; /* WRITE ERROR */
        return msc_send_csw(ctx, ctx->stream_sectors_rem * BAO_SD_SECTOR_SIZE,
                            BAO_MSC_CSW_STATUS_FAIL);
    }

    ctx->stream_lba         += chunk_sec;
    ctx->stream_sectors_rem -= chunk_sec;
    ctx->stream_bytes_done  += expected_chunk;

    if (ctx->stream_sectors_rem > 0u) {
        uint32_t next_sec = (ctx->stream_sectors_rem > BAO_MSC_CHUNK_MAX_SECTORS)
                                ? BAO_MSC_CHUNK_MAX_SECTORS
                                : ctx->stream_sectors_rem;
        ctx->stream_chunk_sectors = next_sec;
        uint32_t bulk_phys = udc_offset_phys(ctx, ctx->ifram->msc_bulk_buf);
        return bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_OUT, bulk_phys,
                                        next_sec * BAO_SD_SECTOR_SIZE);
    }

    if (ctx->blkdev->sync) {
        rc = ctx->blkdev->sync(ctx->blkdev->priv);
        if (rc != BAO_OK) {
            ctx->sense_key = 0x03u;
            ctx->sense_asc = 0x0Cu;
            return msc_send_csw(ctx, 0u, BAO_MSC_CSW_STATUS_FAIL);
        }
    }
    return msc_send_csw(ctx, 0u, BAO_MSC_CSW_STATUS_OK);
}

/* =========================================================================
 * 4b. Partial-Sector Read-Modify-Write Helpers (FreeInk mscRead / mscWrite)
 * ========================================================================= */

int bao_msc_read_bytes(bao_usb_msc_ctx_t *ctx, uint32_t lba, uint32_t byte_offset,
                       uint8_t *dst, uint32_t len) {
    if (!ctx || !ctx->blkdev || ctx->ejected || !ctx->blkdev->read_sectors) {
        return BAO_ERR_INVAL;
    }
    if (len == 0u) {
        return BAO_OK;
    }
    if (!dst) {
        return BAO_ERR_INVAL;
    }
    uint64_t start_byte = ((uint64_t)lba * BAO_SD_SECTOR_SIZE) + (uint64_t)byte_offset;
    uint64_t end_byte   = start_byte + (uint64_t)len;
    uint64_t cap_bytes  = (uint64_t)ctx->blkdev->sector_count * BAO_SD_SECTOR_SIZE;
    if (end_byte < start_byte || end_byte > cap_bytes) {
        return BAO_ERR_INVAL;
    }

    uint8_t scratch[BAO_SD_SECTOR_SIZE];
    uint32_t done = 0u;
    while (done < len) {
        uint64_t pos        = start_byte + (uint64_t)done;
        uint32_t cur_lba    = (uint32_t)(pos / BAO_SD_SECTOR_SIZE);
        uint32_t off_in_sec = (uint32_t)(pos % BAO_SD_SECTOR_SIZE);
        uint32_t rem        = len - done;

        if (off_in_sec == 0u && rem >= BAO_SD_SECTOR_SIZE) {
            uint32_t nsec = rem / BAO_SD_SECTOR_SIZE;
            int rc = ctx->blkdev->read_sectors(ctx->blkdev->priv, cur_lba, nsec, dst + done);
            if (rc != BAO_OK) {
                return rc;
            }
            done += nsec * BAO_SD_SECTOR_SIZE;
        } else {
            int rc = ctx->blkdev->read_sectors(ctx->blkdev->priv, cur_lba, 1u, scratch);
            if (rc != BAO_OK) {
                return rc;
            }
            uint32_t take = BAO_SD_SECTOR_SIZE - off_in_sec;
            if (take > rem) {
                take = rem;
            }
            memcpy(dst + done, scratch + off_in_sec, take);
            done += take;
        }
    }
    return BAO_OK;
}

int bao_msc_write_bytes(bao_usb_msc_ctx_t *ctx, uint32_t lba, uint32_t byte_offset,
                        const uint8_t *src, uint32_t len) {
    if (!ctx || !ctx->blkdev || ctx->ejected ||
        !ctx->blkdev->read_sectors || !ctx->blkdev->write_sectors) {
        return BAO_ERR_INVAL;
    }
    if (len == 0u) {
        return BAO_OK;
    }
    if (!src) {
        return BAO_ERR_INVAL;
    }
    uint64_t start_byte = ((uint64_t)lba * BAO_SD_SECTOR_SIZE) + (uint64_t)byte_offset;
    uint64_t end_byte   = start_byte + (uint64_t)len;
    uint64_t cap_bytes  = (uint64_t)ctx->blkdev->sector_count * BAO_SD_SECTOR_SIZE;
    if (end_byte < start_byte || end_byte > cap_bytes) {
        return BAO_ERR_INVAL;
    }

    uint8_t scratch[BAO_SD_SECTOR_SIZE];
    uint32_t done = 0u;
    while (done < len) {
        uint64_t pos        = start_byte + (uint64_t)done;
        uint32_t cur_lba    = (uint32_t)(pos / BAO_SD_SECTOR_SIZE);
        uint32_t off_in_sec = (uint32_t)(pos % BAO_SD_SECTOR_SIZE);
        uint32_t rem        = len - done;

        if (off_in_sec == 0u && rem >= BAO_SD_SECTOR_SIZE) {
            uint32_t nsec = rem / BAO_SD_SECTOR_SIZE;
            int rc = ctx->blkdev->write_sectors(ctx->blkdev->priv, cur_lba, nsec, src + done);
            if (rc != BAO_OK) {
                return rc;
            }
            done += nsec * BAO_SD_SECTOR_SIZE;
        } else {
            /* Partial-sector Read-Modify-Write via scratch sector */
            int rc = ctx->blkdev->read_sectors(ctx->blkdev->priv, cur_lba, 1u, scratch);
            if (rc != BAO_OK) {
                return rc;
            }
            uint32_t take = BAO_SD_SECTOR_SIZE - off_in_sec;
            if (take > rem) {
                take = rem;
            }
            memcpy(scratch + off_in_sec, src + done, take);
            rc = ctx->blkdev->write_sectors(ctx->blkdev->priv, cur_lba, 1u, scratch);
            if (rc != BAO_OK) {
                return rc;
            }
            done += take;
        }
    }

    if (ctx->blkdev->sync) {
        return ctx->blkdev->sync(ctx->blkdev->priv);
    }
    return BAO_OK;
}

/* =========================================================================
 * 4c. Composite USB 2.0 HS CDC ACM Virtual Serial Ring Buffer Helpers
 * ========================================================================= */

static int cdc_kick_tx_if_idle(bao_usb_msc_ctx_t *ctx) {
    if (!ctx || !ctx->ifram || !ctx->initialized || !ctx->connected ||
        ctx->cdc_tx_inflight || ctx->cdc_tx_count == 0u) {
        return BAO_OK;
    }

    uint16_t chunk = ctx->cdc_tx_count;
    if (chunk > BAO_UDC_HS_BULK_MPS) {
        chunk = BAO_UDC_HS_BULK_MPS;
    }
    uint8_t *tx_stage = ctx->ifram->ep_stage[BAO_UDC_CDC_PEI_IN];
    for (uint16_t i = 0u; i < chunk; ++i) {
        tx_stage[i] = ctx->cdc_tx_ring[ctx->cdc_tx_head];
        ctx->cdc_tx_head = (uint16_t)((ctx->cdc_tx_head + 1u) % BAO_USB_CDC_RING_SIZE);
    }
    ctx->cdc_tx_count = (uint16_t)(ctx->cdc_tx_count - chunk);

    uint32_t phys = udc_offset_phys(ctx, tx_stage);
    int rc = bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_CDC_PEI_IN, phys, chunk);
    if (rc == BAO_OK) {
        ctx->cdc_tx_inflight = true;
        ctx->cdc_last_tx_len = chunk;
    }
    return rc;
}

int bao_usb_cdc_write(bao_usb_msc_ctx_t *ctx, const uint8_t *data, uint32_t len,
                      uint32_t *out_written) {
    if (out_written) {
        *out_written = 0u;
    }
    if (!ctx || (!data && len > 0u)) {
        return BAO_ERR_INVAL;
    }
    uint32_t space  = (uint32_t)(BAO_USB_CDC_RING_SIZE - ctx->cdc_tx_count);
    uint32_t to_put = (len < space) ? len : space;
    for (uint32_t i = 0u; i < to_put; ++i) {
        ctx->cdc_tx_ring[ctx->cdc_tx_tail] = data[i];
        ctx->cdc_tx_tail = (uint16_t)((ctx->cdc_tx_tail + 1u) % BAO_USB_CDC_RING_SIZE);
    }
    ctx->cdc_tx_count = (uint16_t)(ctx->cdc_tx_count + (uint16_t)to_put);
    if (out_written) {
        *out_written = to_put;
    }
    return cdc_kick_tx_if_idle(ctx);
}

int bao_usb_cdc_read(bao_usb_msc_ctx_t *ctx, uint8_t *dst, uint32_t max_len,
                     uint32_t *out_read) {
    if (out_read) {
        *out_read = 0u;
    }
    if (!ctx || (!dst && max_len > 0u)) {
        return BAO_ERR_INVAL;
    }
    uint32_t avail  = ctx->cdc_rx_count;
    uint32_t to_get = (max_len < avail) ? max_len : avail;
    for (uint32_t i = 0u; i < to_get; ++i) {
        dst[i] = ctx->cdc_rx_ring[ctx->cdc_rx_head];
        ctx->cdc_rx_head = (uint16_t)((ctx->cdc_rx_head + 1u) % BAO_USB_CDC_RING_SIZE);
    }
    ctx->cdc_rx_count = (uint16_t)(ctx->cdc_rx_count - (uint16_t)to_get);
    if (out_read) {
        *out_read = to_get;
    }
    return BAO_OK;
}

/* =========================================================================
 * 5. IRQ_ARRAY1 (NVIC 145) Handler & IRQ-Wedge Poll Workaround
 * ========================================================================= */

static uint32_t usb_ep_addr_to_pei(uint16_t w_idx) {
    uint8_t ep_num = (uint8_t)(w_idx & 0x0Fu);
    uint8_t dir    = ((w_idx & 0x80u) != 0u) ? BAO_UDC_DIR_IN : BAO_UDC_DIR_OUT;
    return BAO_UDC_PEI(ep_num, dir);
}

static void usb_patch_config_bulk_mps(uint8_t *cfg_desc, uint16_t bulk_mps) {
    /* Bulk endpoint descriptors in k_usb_desc_config sit at offsets 18, 25, 84, 91 */
    static const uint8_t k_bulk_ep_offs[4] = { 18u, 25u, 84u, 91u };
    for (uint32_t i = 0u; i < 4u; ++i) {
        uint8_t off = k_bulk_ep_offs[i];
        cfg_desc[off + 4u] = (uint8_t)(bulk_mps & 0xFFu);
        cfg_desc[off + 5u] = (uint8_t)((bulk_mps >> 8) & 0xFFu);
    }
}

static void usb_format_unique_serial(char out_serial[24]) {
    static const char k_hex[16] = {
        '0','1','2','3','4','5','6','7','8','9','A','B','C','D','E','F'
    };
    uint32_t u0 = bao_mmio_read32(BAO_RRAM_UUID_BASE + 0u);
    uint32_t u1 = bao_mmio_read32(BAO_RRAM_UUID_BASE + 4u);
    memcpy(out_serial, "BAO1X-", 6u);
    for (uint32_t i = 0u; i < 8u; ++i) {
        out_serial[6u + i]  = k_hex[(u0 >> (28u - i * 4u)) & 0xFu];
        out_serial[14u + i] = k_hex[(u1 >> (28u - i * 4u)) & 0xFu];
    }
    out_serial[22] = '\0';
}

static void udc_handle_get_descriptor(bao_usb_msc_ctx_t *ctx, uint16_t w_val,
                                      uint16_t w_len, uint8_t tag) {
    uint8_t desc_type = (uint8_t)(w_val >> 8);
    uint8_t desc_idx  = (uint8_t)(w_val & 0xFFu);
    uint8_t *stage    = ctx->ifram->ep0_stage;
    uint16_t src_len  = 0u;
    bool     is_fs    = (ctx->speed == BAO_UDC_SPEED_FS);

    if (desc_type == BAO_USB_DESC_DEVICE && desc_idx == 0u) {
        memcpy(stage, k_usb_desc_device, sizeof(k_usb_desc_device));
        src_len = sizeof(k_usb_desc_device);
    } else if (desc_type == BAO_USB_DESC_CONFIGURATION && desc_idx == 0u) {
        memcpy(stage, k_usb_desc_config, sizeof(k_usb_desc_config));
        /* R1-M14: Report 64 B bulk MPS when enumerated at Full-Speed, 512 B at High-Speed! */
        usb_patch_config_bulk_mps(stage, is_fs ? BAO_UDC_FS_BULK_MPS : BAO_UDC_HS_BULK_MPS);
        src_len = sizeof(k_usb_desc_config);
    } else if (desc_type == BAO_USB_DESC_OTHER_SPEED_CONFIG && desc_idx == 0u) {
        memcpy(stage, k_usb_desc_config, sizeof(k_usb_desc_config));
        stage[1] = BAO_USB_DESC_OTHER_SPEED_CONFIG;
        usb_patch_config_bulk_mps(stage, is_fs ? BAO_UDC_HS_BULK_MPS : BAO_UDC_FS_BULK_MPS);
        src_len = sizeof(k_usb_desc_config);
    } else if (desc_type == BAO_USB_DESC_DEVICE_QUALIFIER && desc_idx == 0u) {
        memcpy(stage, k_usb_desc_dev_qual, sizeof(k_usb_desc_dev_qual));
        src_len = sizeof(k_usb_desc_dev_qual);
    } else if (desc_type == BAO_USB_DESC_STRING) {
        if (desc_idx == 0u) {
            memcpy(stage, k_usb_str_langid, sizeof(k_usb_str_langid));
            src_len = sizeof(k_usb_str_langid);
        } else if (desc_idx == 1u) {
            src_len = usb_build_string_desc_ifram(stage, "FreeInk");
        } else if (desc_idx == 2u) {
            src_len = usb_build_string_desc_ifram(stage, "BaoInk-X4P Rev K");
        } else if (desc_idx == 3u) {
            char serial_str[24];
            usb_format_unique_serial(serial_str);
            src_len = usb_build_string_desc_ifram(stage, serial_str);
        }
    }

    if (src_len == 0u) {
        (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u); /* STALL EP0 on unknown descriptor */
        return;
    }

    uint16_t tx_len = (w_len < src_len) ? w_len : src_len;
    uint32_t phys   = udc_offset_phys(ctx, stage);
    if (tx_len > 0u) {
        (void)udc_ep0_enqueue_data(ctx, true, phys, tx_len, tag);
    }
    (void)udc_ep0_enqueue_status(ctx, false, false, tag);
}

static void udc_handle_setup(bao_usb_msc_ctx_t *ctx, const bao_udc_trb_t *ev) {
    uint8_t setup[8];
    wr_le32(&setup[0], ev->dw0);
    wr_le32(&setup[4], ev->dw1);
    uint8_t tag = (uint8_t)((ev->dw3 >> BAO_TRB_SETUP_TAG_SHIFT) & 0x3u);
    ctx->last_setup_tag = tag;

    uint8_t  bm_req = setup[0];
    uint8_t  b_req  = setup[1];
    uint16_t w_val  = (uint16_t)((uint16_t)setup[2] | ((uint16_t)setup[3] << 8));
    uint16_t w_idx  = (uint16_t)((uint16_t)setup[4] | ((uint16_t)setup[5] << 8));
    uint16_t w_len  = (uint16_t)((uint16_t)setup[6] | ((uint16_t)setup[7] << 8));
    uint8_t  req_t  = bm_req & 0x60u;

    /* Reclaim prior EP0 control transfer credits upon arrival of new SETUP stage */
    bao_udc_ring_reclaim(ctx, 0u, 2u);

    if (req_t == 0x00u && b_req == BAO_USB_REQ_GET_DESCRIPTOR) {
        udc_handle_get_descriptor(ctx, w_val, w_len, tag);
    } else if (req_t == 0x00u && b_req == BAO_USB_REQ_GET_STATUS) {
        uint8_t *st = ctx->ifram->ep0_stage;
        st[0] = 0u;
        st[1] = 0u;
        if ((bm_req & 0x1Fu) == 0x02u) { /* Endpoint status */
            uint32_t pei = usb_ep_addr_to_pei(w_idx);
            if (pei < 32u && (ctx->ep_halted_mask & (1u << pei)) != 0u) {
                st[0] = 1u;
            }
        }
        uint32_t phys = udc_offset_phys(ctx, st);
        (void)udc_ep0_enqueue_data(ctx, true, phys, (w_len < 2u) ? w_len : 2u, tag);
        (void)udc_ep0_enqueue_status(ctx, false, false, tag);
    } else if (req_t == 0x00u && b_req == BAO_USB_REQ_CLEAR_FEATURE) {
        if ((bm_req & 0x1Fu) == 0x02u && w_val == 0u) { /* ENDPOINT_HALT */
            uint32_t pei = usb_ep_addr_to_pei(w_idx);
            /* R1-M14 (BOT §6.6.1): Do NOT clear bulk endpoint stall after invalid CBW until BOT Reset! */
            bool keep_bot_stall = ctx->msc_bot_reset_recovery_req &&
                                  (pei == BAO_UDC_MSC_PEI_IN || pei == BAO_UDC_MSC_PEI_OUT);
            if (pei < 32u && !keep_bot_stall) {
                (void)udc_exec_cmd(BAO_UDC_CMD_CLEAR_HALT, (1u << pei), 0u);
                ctx->ep_halted_mask &= ~(1u << pei);
                if (pei == BAO_UDC_MSC_PEI_OUT && ctx->msc_phase == BAO_MSC_PHASE_CBW) {
                    msc_rearm_cbw_if_idle(ctx);
                }
            }
        }
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (req_t == 0x00u && b_req == BAO_USB_REQ_SET_FEATURE) {
        if ((bm_req & 0x1Fu) == 0x02u && w_val == 0u) { /* ENDPOINT_HALT */
            uint32_t pei = usb_ep_addr_to_pei(w_idx);
            if (pei < 32u) {
                (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, (1u << pei), 0u);
                ctx->ep_halted_mask |= (1u << pei);
            }
        }
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (req_t == 0x00u && b_req == BAO_USB_REQ_SET_ADDRESS) {
        ctx->usb_addr = (uint8_t)(w_val & 0x7Fu);
        (void)udc_exec_cmd(BAO_UDC_CMD_SET_ADDR, ctx->usb_addr, 0u);
        (void)udc_ep0_enqueue_status(ctx, true, true, tag);
    } else if (req_t == 0x00u && b_req == BAO_USB_REQ_SET_CONFIGURATION) {
        ctx->configured = (w_val != 0u);
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (req_t == 0x20u && b_req == BAO_USB_REQ_MSC_GET_MAX_LUN) {
        if (w_val != 0u || w_idx != 0u || w_len != 1u) {
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
            return;
        }
        ctx->ifram->ep0_stage[0] = 0u; /* 1 LUN (index 0) */
        uint32_t phys = udc_offset_phys(ctx, ctx->ifram->ep0_stage);
        (void)udc_ep0_enqueue_data(ctx, true, phys, 1u, tag);
        (void)udc_ep0_enqueue_status(ctx, false, false, tag);
    } else if (req_t == 0x20u && b_req == BAO_USB_REQ_MSC_BOT_RESET) {
        /* R1-M14: BULK_ONLY_MASS_STORAGE_RESET (bmReq=0x21, bReq=0xFF, wVal=0, wIdx=0, wLen=0) */
        if (w_val != 0u || w_idx != 0u || w_len != 0u) {
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
            return;
        }
        ctx->msc_bot_reset_recovery_req = false;
        ctx->msc_phase                  = BAO_MSC_PHASE_CBW;
        ctx->stream_sectors_rem         = 0u;
        ctx->stream_chunk_sectors       = 0u;
        ctx->pending_eject_disconnect   = false;
        /* Reclaim any aborted EP1_OUT CBW slot so CLEAR_FEATURE(ENDPOINT_HALT) or non-halted BOT reset re-arms cleanly */
        bao_udc_ring_reclaim(ctx, BAO_UDC_MSC_PEI_OUT, BAO_UDC_BULK_RING_LEN);
        msc_rearm_cbw_if_idle(ctx);
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (req_t == 0x20u && b_req == BAO_USB_REQ_CDC_SET_LINE_CODING) {
        uint16_t rx_len = (w_len < 7u) ? w_len : 7u;
        uint32_t phys   = udc_offset_phys(ctx, ctx->ifram->ep0_stage);
        ctx->cdc_awaiting_line_coding = (rx_len == 7u);
        if (rx_len > 0u) {
            (void)udc_ep0_enqueue_data(ctx, false, phys, rx_len, tag);
        }
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (req_t == 0x20u && b_req == BAO_USB_REQ_CDC_GET_LINE_CODING) {
        uint8_t *st = ctx->ifram->ep0_stage;
        wr_le32(&st[0], ctx->cdc_line_coding.dw_dte_rate);
        st[4] = ctx->cdc_line_coding.b_char_format;
        st[5] = ctx->cdc_line_coding.b_parity_type;
        st[6] = ctx->cdc_line_coding.b_data_bits;
        uint16_t tx_len = (w_len < 7u) ? w_len : 7u;
        uint32_t phys   = udc_offset_phys(ctx, st);
        if (tx_len > 0u) {
            (void)udc_ep0_enqueue_data(ctx, true, phys, tx_len, tag);
        }
        (void)udc_ep0_enqueue_status(ctx, false, false, tag);
    } else if (req_t == 0x20u && b_req == BAO_USB_REQ_CDC_SET_CONTROL_LINE_STATE) {
        ctx->cdc_dtr = (w_val & 0x01u) != 0u;
        ctx->cdc_rts = (w_val & 0x02u) != 0u;
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (ctx->dfu_mode_enabled && req_t == 0x20u && b_req == BAO_USB_REQ_DFU_DETACH) {
        if ((bm_req & 0x80u) != 0u || w_len != 0u) {
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
            return;
        }
        ctx->dfu_detach_requested = true;
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (ctx->dfu_mode_enabled && req_t == 0x20u && b_req == BAO_USB_REQ_DFU_DNLOAD) {
        if ((bm_req & 0x80u) != 0u || ctx->dfu_state == BAO_DFU_STATE_ERROR) {
            ctx->dfu_status = BAO_DFU_ERR_STALLEDPKT;
            ctx->dfu_state  = BAO_DFU_STATE_ERROR;
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
            return;
        }
        if (w_len == 0u) {
            /* Zero-length DFU_DNLOAD signals end-of-firmware -> trigger SRAM verification & RRAM manifest! */
            if (ctx->dfu_bytes_staged == 0u) {
                ctx->dfu_status = BAO_DFU_ERR_FIRMWARE;
                ctx->dfu_state  = BAO_DFU_STATE_ERROR;
            } else {
                ctx->dfu_state          = BAO_DFU_STATE_MANIFEST_SYNC;
                ctx->dfu_manifest_ready = true;
            }
            (void)udc_ep0_enqueue_status(ctx, true, false, tag);
        } else if (w_len > sizeof(ctx->ifram->ep0_stage) ||
                   w_val != ctx->dfu_expected_block ||
                   !ctx->dfu_stage_base ||
                   ctx->dfu_bytes_staged > ctx->dfu_stage_cap ||
                   (uint32_t)w_len > (ctx->dfu_stage_cap - ctx->dfu_bytes_staged)) {
            ctx->dfu_status = BAO_DFU_ERR_ADDRESS;
            ctx->dfu_state  = BAO_DFU_STATE_ERROR;
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
        } else {
            uint32_t phys = udc_offset_phys(ctx, ctx->ifram->ep0_stage);
            ctx->dfu_awaiting_dnload_len = w_len;
            (void)udc_ep0_enqueue_data(ctx, false, phys, w_len, tag);
            (void)udc_ep0_enqueue_status(ctx, true, false, tag);
        }
    } else if (ctx->dfu_mode_enabled && req_t == 0x20u && b_req == BAO_USB_REQ_DFU_GETSTATUS) {
        if ((bm_req & 0x80u) == 0u || w_len < 6u) {
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
            return;
        }
        if (ctx->dfu_state == BAO_DFU_STATE_DNLOAD_SYNC) {
            ctx->dfu_state = BAO_DFU_STATE_DNLOAD_IDLE;
        }
        uint8_t *st = ctx->ifram->ep0_stage;
        st[0] = ctx->dfu_status;
        st[1] = 5u; /* bwPollTimeout = 5 ms */
        st[2] = 0u;
        st[3] = 0u;
        st[4] = ctx->dfu_state;
        st[5] = 0u;
        uint32_t phys = udc_offset_phys(ctx, st);
        (void)udc_ep0_enqueue_data(ctx, true, phys, 6u, tag);
        (void)udc_ep0_enqueue_status(ctx, false, false, tag);
    } else if (ctx->dfu_mode_enabled && req_t == 0x20u && b_req == BAO_USB_REQ_DFU_CLRSTATUS) {
        if ((bm_req & 0x80u) != 0u || w_len != 0u) {
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
            return;
        }
        ctx->dfu_status              = BAO_DFU_STATUS_OK;
        ctx->dfu_state               = BAO_DFU_STATE_IDLE;
        ctx->dfu_expected_block      = 0u;
        ctx->dfu_bytes_staged        = 0u;
        ctx->dfu_awaiting_dnload_len = 0u;
        ctx->dfu_manifest_ready      = false;
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else if (ctx->dfu_mode_enabled && req_t == 0x20u && b_req == BAO_USB_REQ_DFU_GETSTATE) {
        if ((bm_req & 0x80u) == 0u || w_len < 1u) {
            (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
            return;
        }
        ctx->ifram->ep0_stage[0] = ctx->dfu_state;
        uint32_t phys = udc_offset_phys(ctx, ctx->ifram->ep0_stage);
        (void)udc_ep0_enqueue_data(ctx, true, phys, 1u, tag);
        (void)udc_ep0_enqueue_status(ctx, false, false, tag);
    } else if (ctx->dfu_mode_enabled && req_t == 0x20u && b_req == BAO_USB_REQ_DFU_ABORT) {
        ctx->dfu_status              = BAO_DFU_STATUS_OK;
        ctx->dfu_state               = BAO_DFU_STATE_IDLE;
        ctx->dfu_expected_block      = 0u;
        ctx->dfu_bytes_staged        = 0u;
        ctx->dfu_awaiting_dnload_len = 0u;
        ctx->dfu_manifest_ready      = false;
        (void)udc_ep0_enqueue_status(ctx, true, false, tag);
    } else {
        (void)udc_exec_cmd(BAO_UDC_CMD_SET_HALT, 1u, 0u);
    }
}

int bao_udc_irq_handler(bao_usb_msc_ctx_t *ctx) {
    if (!ctx || !ctx->ifram) {
        return BAO_ERR_INVAL;
    }
    /* Clear EINT in USBSTS, IP in IMAN, and IRQ_ARRAY1 bit 0 */
    bao_mmio_write32(BAO_UDC_USBSTS, BAO_UDC_STS_EINT);
    bao_mmio_write32(BAO_UDC_IMAN,   BAO_UDC_IMAN_IE | BAO_UDC_IMAN_IP);
    bao_mmio_write32(BAO_IRQARRAY1_BASE + BAO_IRQARRAY_EV_PENDING, 1u);

    uint32_t processed = 0u;
    while (processed < BAO_UDC_EV_RING_LEN) {
        bao_udc_trb_t *ev = &ctx->ifram->event_ring[ctx->ev_dequeue];
        if ((ev->dw3 & BAO_TRB_CYCLE) != (uint32_t)(ctx->ev_ccs & 1u)) {
            break;
        }
        uint32_t ev_type = (ev->dw3 & BAO_TRB_TYPE_MASK) >> BAO_TRB_TYPE_SHIFT;
        if (ev_type == BAO_TRB_TYPE_EV_PORT_CHG) {
            uint32_t portsc = bao_mmio_read32(BAO_UDC_PORTSC);
            /* W1C port change bits */
            bao_mmio_write32(BAO_UDC_PORTSC, portsc & BAO_UDC_PORTSC_W1C_MASK);
            ctx->speed = (uint8_t)((portsc & BAO_UDC_PORTSC_SPEED_MASK) >> BAO_UDC_PORTSC_SPEED_SH);
            /* Runtime quirk: ALWAYS re-arm EVENTCONFIG.SETUP after PORT_STATUS! */
            uint32_t evcfg = bao_mmio_read32(BAO_UDC_EVENTCONFIG);
            bao_mmio_write32(BAO_UDC_EVENTCONFIG, evcfg | BAO_UDC_EV_SETUP);
            /* On PRC / connect, issue UPDATE_EP0_MPS(64) (never INIT_EP0 in IRQ!) */
            if ((portsc & BAO_UDC_PORTSC_CCS) != 0u) {
                (void)udc_exec_cmd(BAO_UDC_CMD_UPD_EP0_MPS, 64u, 0u);
            }
        } else if (ev_type == BAO_TRB_TYPE_SETUP_PKT) {
            udc_handle_setup(ctx, ev);
        } else if (ev_type == BAO_TRB_TYPE_EV_TRANSFER) {
            uint32_t pei = (ev->dw3 >> 16) & 0x1Fu;
            bao_udc_ring_reclaim(ctx, pei, 1u);

            if (pei <= 1u && ctx->cdc_awaiting_line_coding) {
                const uint8_t *st = ctx->ifram->ep0_stage;
                ctx->cdc_line_coding.dw_dte_rate   = rd_le32(&st[0]);
                ctx->cdc_line_coding.b_char_format = st[4];
                ctx->cdc_line_coding.b_parity_type = st[5];
                ctx->cdc_line_coding.b_data_bits   = st[6];
                ctx->cdc_awaiting_line_coding      = false;
            } else if (pei <= 1u && ctx->dfu_awaiting_dnload_len > 0u) {
                uint16_t n = ctx->dfu_awaiting_dnload_len;
                ctx->dfu_awaiting_dnload_len = 0u;
                if (ctx->dfu_stage_base != NULL &&
                    ctx->dfu_bytes_staged <= ctx->dfu_stage_cap &&
                    (uint32_t)n <= (ctx->dfu_stage_cap - ctx->dfu_bytes_staged)) {
                    memcpy(ctx->dfu_stage_base + ctx->dfu_bytes_staged,
                           ctx->ifram->ep0_stage, n);
                    ctx->dfu_bytes_staged += (uint32_t)n;
                    ctx->dfu_expected_block++;
                    ctx->dfu_state = BAO_DFU_STATE_DNLOAD_SYNC;
                } else {
                    ctx->dfu_status = BAO_DFU_ERR_ADDRESS;
                    ctx->dfu_state  = BAO_DFU_STATE_ERROR;
                }
            } else if (pei == BAO_UDC_MSC_PEI_OUT) {
                if (ctx->msc_phase == BAO_MSC_PHASE_CBW) {
                    uint32_t rem = ev->dw2 & 0x1FFFFu;
                    uint32_t got = (31u >= rem) ? (31u - rem) : 0u;
                    if (got == 31u) {
                        (void)bao_msc_handle_cbw(ctx, ctx->ifram->ep_stage[BAO_UDC_MSC_PEI_OUT]);
                    } else {
                        (void)bao_msc_handle_cbw_len(ctx, ctx->ifram->ep_stage[BAO_UDC_MSC_PEI_OUT], got);
                    }
                } else if (ctx->msc_phase == BAO_MSC_PHASE_DATA_OUT) {
                    uint32_t expected = ctx->stream_chunk_sectors * BAO_SD_SECTOR_SIZE;
                    uint32_t rem = ev->dw2 & 0x1FFFFu;
                    uint32_t got = (expected > rem) ? (expected - rem) : 0u;
                    (void)bao_msc_handle_data_out(ctx, ctx->ifram->msc_bulk_buf, got);
                }
            } else if (pei == BAO_UDC_MSC_PEI_IN) {
                if (ctx->msc_phase == BAO_MSC_PHASE_DATA_IN) {
                    (void)bao_msc_handle_data_in_done(ctx);
                } else if (ctx->msc_phase == BAO_MSC_PHASE_CSW) {
                    /* R3-CRIT-11 + R3-R2-HIGH-01: Clean CSW_IN -> EJECTED or IDLE transition */
                    if (ctx->pending_eject_disconnect) {
                        ctx->pending_eject_disconnect = false;
                        ctx->msc_phase = BAO_MSC_PHASE_EJECTED;
                        tud_disconnect_bao(ctx);
                    } else {
                        /* Re-prime EP1-OUT for next CBW (IDLE) */
                        ctx->msc_phase = BAO_MSC_PHASE_IDLE;
                        uint32_t out_phys = udc_offset_phys(ctx, ctx->ifram->ep_stage[BAO_UDC_MSC_PEI_OUT]);
                        (void)bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_MSC_PEI_OUT, out_phys, 31u);
                    }
                }
            } else if (pei == BAO_UDC_CDC_PEI_OUT) {
                uint32_t rem = ev->dw2 & 0x1FFFFu;
                uint32_t got = (BAO_UDC_HS_BULK_MPS > rem) ? (BAO_UDC_HS_BULK_MPS - rem) : 0u;
                const uint8_t *rx_buf = ctx->ifram->ep_stage[BAO_UDC_CDC_PEI_OUT];
                for (uint32_t i = 0u; i < got && ctx->cdc_rx_count < BAO_USB_CDC_RING_SIZE; ++i) {
                    ctx->cdc_rx_ring[ctx->cdc_rx_tail] = rx_buf[i];
                    ctx->cdc_rx_tail = (uint16_t)((ctx->cdc_rx_tail + 1u) % BAO_USB_CDC_RING_SIZE);
                    ctx->cdc_rx_count++;
                }
                /* Re-prime EP2-OUT (PEI 5) for next incoming CDC console packet */
                uint32_t cdc_out_phys = udc_offset_phys(ctx, ctx->ifram->ep_stage[BAO_UDC_CDC_PEI_OUT]);
                (void)bao_udc_enqueue_bulk_trb(ctx, BAO_UDC_CDC_PEI_OUT, cdc_out_phys, BAO_UDC_HS_BULK_MPS);
            } else if (pei == BAO_UDC_CDC_PEI_IN) {
                ctx->cdc_tx_inflight = false;
                (void)cdc_kick_tx_if_idle(ctx);
            }
        }

        ctx->ev_dequeue++;
        if (ctx->ev_dequeue >= BAO_UDC_EV_RING_LEN) {
            ctx->ev_dequeue = 0u;
            ctx->ev_ccs ^= 1u;
        }
        processed++;
        ctx->irq_events_processed++;
    }

    uint32_t dq_phys = udc_offset_phys(ctx, &ctx->ifram->event_ring[ctx->ev_dequeue]);
    bao_mmio_write32(BAO_UDC_ERDPLO, (dq_phys & ~0xFu) | BAO_UDC_ERDP_EHB);
    bao_mmio_write32(BAO_UDC_ERDPHI, 0u);
    return (int)processed;
}

int dcd_corigine_poll_pending_events(bao_usb_msc_ctx_t *ctx) {
    if (!ctx || !ctx->initialized) {
        return BAO_ERR_INVAL;
    }
    /*
     * Corigine IRQ-propagation wedge workaround (dcd_corigine_udc.c):
     * If USBSTS.EINT == 1 while IMAN.IP == 0 (or IRQ_ARRAY1 missed the edge),
     * invoke the IRQ handler directly from main-loop context!
     */
    uint32_t sts  = bao_mmio_read32(BAO_UDC_USBSTS);
    uint32_t iman = bao_mmio_read32(BAO_UDC_IMAN);
    if ((sts & BAO_UDC_STS_EINT) != 0u && (iman & BAO_UDC_IMAN_IP) == 0u) {
        ctx->wedge_recoveries++;
        return bao_udc_irq_handler(ctx);
    }
    return 0;
}
