/*
 * bao_boot0_rom.c — Two-Hop Signed Stage-A Boot Verifier (`bao_boot0_rom.elf` @ `0x6006_0000`)
 */

#include "bao_boot0_rom.h"

static bao_usb_msc_ctx_t s_boot0_dfu_udc;

#if defined(BAO_HOST_MOCK)
static bao_boot0_app_entry_fn_t     s_mock_jump_hook     = NULL;
static bao_boot0_dfu_host_pump_fn_t s_mock_dfu_pump_hook = NULL;

void bao_boot0_set_mock_jump_hook(bao_boot0_app_entry_fn_t hook) {
    s_mock_jump_hook = hook;
}

void bao_boot0_set_mock_dfu_pump_hook(bao_boot0_dfu_host_pump_fn_t hook) {
    s_mock_dfu_pump_hook = hook;
}
#endif

int bao_boot0_program_stage_b_rram(uint32_t dst_rram_addr,
                                   const uint8_t *src_sram,
                                   uint32_t total_len) {
    if (!src_sram || total_len <= BAO_SIGBLOCK_LEN ||
        ((dst_rram_addr & (BAO_RRAM_ALIGNMENT - 1u)) != 0u)) {
        return BAO_ERR_INVAL;
    }
    /*
     * Hard Stage-A & Tamper Boundary Guard:
     *   Strictly reject ANY RRAM write below Stage-B slot `0x6006_8000` (protects
     *   `0x6000_0000..0x6005_FFFF` vendor boot0/boot1 AND `0x6006_0000..0x6006_7FFF` Stage-A!)
     *   or above `0x6016_0000`!
     */
    if (dst_rram_addr < BAO_APP_SLOT_BASE ||
        total_len > BAO_STAGE_B_MAX_BYTES ||
        dst_rram_addr > (BAO_RRAM_DFU_LIMIT - total_len) ||
        bao_addr_is_tamper_write_forbidden(dst_rram_addr, total_len)) {
        return BAO_ERR_TAMPER_ADDR;
    }

    /* Program Stage-B RRAM exclusively via 32-byte (`8 x u32`) interrupt-masked staged commits! */
    uint32_t full_blocks = total_len / BAO_RRAM_ALIGNMENT;
    for (uint32_t b = 0u; b < full_blocks; ++b) {
        uint32_t off = b * BAO_RRAM_ALIGNMENT;
        uint32_t words[BAO_RRAM_STAGE_WORDS];
        memcpy(words, src_sram + off, BAO_RRAM_ALIGNMENT);
        int wrc = bao_rram_write_32b_staged((uintptr_t)(dst_rram_addr + off), words);
        if (wrc != BAO_OK) {
            return wrc;
        }
        if ((off & 0xFFFu) == 0u) {
            bao_wdt_pet();
        }
    }
    uint32_t rem = total_len & (BAO_RRAM_ALIGNMENT - 1u);
    if (rem != 0u) {
        uint32_t tail_off = full_blocks * BAO_RRAM_ALIGNMENT;
        uint8_t  tail_buf[BAO_RRAM_ALIGNMENT];
        uint32_t words[BAO_RRAM_STAGE_WORDS];
        memset(tail_buf, 0xFF, sizeof(tail_buf));
        memcpy(tail_buf, src_sram + tail_off, rem);
        memcpy(words, tail_buf, sizeof(words));
        int wrc = bao_rram_write_32b_staged((uintptr_t)(dst_rram_addr + tail_off), words);
        if (wrc != BAO_OK) {
            return wrc;
        }
    }

    /* Cryptographically re-verify programmed Stage-B `SignatureInFlash` (`Ed25519ph`) in RRAM! */
#if defined(BAO_HOST_MOCK)
    const uint8_t *rb_ptr = bao_mock_rram_read_ptr(dst_rram_addr, total_len);
    if (!rb_ptr) {
        return BAO_ERR_IO;
    }
#else
    const uint8_t *rb_ptr = (const uint8_t *)(uintptr_t)dst_rram_addr;
#endif
    uint32_t rb_masked_entry = 0u;
    uint32_t rb_tag_le       = 0u;
    int vrc = bao_boot_verify_stage_b_image(rb_ptr, total_len, NULL, &rb_masked_entry, &rb_tag_le);
    if (vrc != BAO_OK) {
        return vrc;
    }
    return ((rb_masked_entry ^ rb_tag_le) == BAO_APP_ENTRY_ADDR) ? BAO_OK : BAO_ERR_BAD_HEADER;
}

static int boot0_finalize_and_jump(bao_boot0_handoff_t *st,
                                   const bao_sig_in_flash_t *sig,
                                   uint32_t masked_entry,
                                   uint32_t tag_le) {
    /*
     * 1. Commit & read-back-verify dual-copy A/B 32-byte staged anti-rollback journal
     *    at `0x6016_0000..0x6016_003F` (`R2K-L2 (1)` & `R1-L23r`).
     *    NOTE (`R1-M30` & `R2K-H1 (a)`): Taped-out Baochip-1x `VexRiscvAxi4` implements
     *    37 CSRs (`CsrId.all`) and ZERO PMP CSRs (`0x3A0..0x3BF`). Stage-A executes zero
     *    PMP instructions; Stage-A integrity is enforced by factory `boot1` cryptographic
     *    re-verification on reset, `[0x6006_8000, 0x603D_A000)` bounds in
     *    `bao_rram_write_32b_staged()`, and 0 RRAM writers linked into Stage-B!
     */
    int rc = bao_boot0_commit_anti_rollback(sig->sealed.anti_rollback);
    if (rc != BAO_OK) {
        st->fail_closed_halted = true;
        st->result_code        = rc;
        bao_boot_fail_closed_halt();
        return rc;
    }

    st->stage_a_rram_bounds_guarded = true;

    uint32_t unmasked_entry          = masked_entry ^ tag_le;
    st->boot_ctx.header_verified     = true;
    st->boot_ctx.ed25519_verified    = true;
    st->boot_ctx.anti_rollback_ok    = true;
    st->boot_ctx.verified_entry_addr = unmasked_entry;
    st->anti_rollback_committed      = true;
    st->committed_monotonic_ver      = bao_otp_read_monotonic_version();

    /* 3. Arm CMSDK Watchdog (5000 ms via M8 Kernel 7) & stamp 'BHND' handoff mailbox */
    rc = bao_wdt_arm(BAO_BOOT_DEFAULT_WDT_MS);
    if (rc != BAO_OK) {
        st->nonsec_retry_armed = true;
        st->result_code        = bao_boot_nonsec_fault_retry_or_sleep(&st->boot_ctx, rc);
        return st->result_code;
    }
    st->boot_ctx.wdt_armed      = true;
    st->boot_ctx.wdt_timeout_ms = BAO_BOOT_DEFAULT_WDT_MS;

    bao_mmio_write32(BAO_AORAM_HANDOFF_VER_ADDR,   sig->sealed.anti_rollback);
    bao_mmio_write32(BAO_AORAM_HANDOFF_ENTRY_ADDR, unmasked_entry);
    bao_mmio_write32(BAO_AORAM_HANDOFF_BASE,       BAO_AORAM_HANDOFF_MAGIC);
    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE,      BAO_BOOT_COOKIE_BOOT0_HANDOFF);
    bao_fence();

    st->jumped_to_app    = true;
    st->jump_target_addr = unmasked_entry;
    st->result_code      = BAO_OK;

#if !defined(BAO_HOST_MOCK)
    __asm__ volatile("fence rw, rw\n\tfence.i" ::: "memory");
    ((bao_boot0_app_entry_fn_t)(uintptr_t)(masked_entry ^ tag_le))();
#else
    if (s_mock_jump_hook != NULL) {
        s_mock_jump_hook();
    }
#endif
    return BAO_OK;
}

int bao_boot0_run_usb_dfu_loop(bao_boot0_handoff_t *st, uint32_t max_poll_iters) {
    bao_boot0_handoff_t local;
    if (!st) {
        memset(&local, 0, sizeof(local));
        st = &local;
    }

    st->dfu_recovery_entered = true;
    bao_mmio_write32(BAO_AORAM_SAFE_CTX_BASE, BAO_BOOT_COOKIE_RECOVERY);

    /* 1. Arm CMSDK Watchdog so USB DFU remains watchdog-supervised */
    (void)bao_wdt_arm(BAO_BOOT_DEFAULT_WDT_MS);

    /* 2. Stage uploaded signed Stage-B image into Main SRAM `0x6102_0000` */
    uint8_t *sram_stage = (uint8_t *)bao_sram_ptr(BAO_SRAM_DFU_STAGE_BASE);
    if (!sram_stage) {
        st->result_code = BAO_ERR_DMA_UNSAFE;
        return st->result_code;
    }
    int rc = bao_udc_init_dfu(&s_boot0_dfu_udc, sram_stage, BAO_DFU_MAX_IMAGE_BYTES);
    if (rc != BAO_OK) {
        st->result_code = rc;
        return rc;
    }

    uint32_t iter = 0u;
    for (;;) {
        bao_wdt_pet();
#if defined(BAO_HOST_MOCK)
        if (s_mock_dfu_pump_hook != NULL) {
            s_mock_dfu_pump_hook(&s_boot0_dfu_udc, iter);
        }
#endif
        (void)bao_udc_irq_handler(&s_boot0_dfu_udc);
        (void)dcd_corigine_poll_pending_events(&s_boot0_dfu_udc);

        if (s_boot0_dfu_udc.dfu_manifest_ready) {
            s_boot0_dfu_udc.dfu_manifest_ready = false;
            s_boot0_dfu_udc.dfu_state          = BAO_DFU_STATE_MANIFEST;

            uint32_t staged_len = s_boot0_dfu_udc.dfu_bytes_staged;
            if (staged_len <= BAO_SIGBLOCK_LEN || staged_len > BAO_DFU_MAX_IMAGE_BYTES) {
                s_boot0_dfu_udc.dfu_status = BAO_DFU_ERR_FIRMWARE;
                s_boot0_dfu_udc.dfu_state  = BAO_DFU_STATE_ERROR;
            } else {
                /*
                 * Cryptographically verify `SignatureInFlash` (`Ed25519ph`) + NV anti-rollback +
                 * `entry_addr == 0x6006_8300` IN MAIN SRAM FIRST before writing RRAM `0x6006_8000`!
                 */
                uint32_t masked_entry = 0u;
                uint32_t tag_le       = 0u;
                int vrc = bao_boot_verify_stage_b_image(
                    sram_stage, staged_len, NULL, &masked_entry, &tag_le);
                if (vrc == BAO_OK && (masked_entry ^ tag_le) != BAO_APP_ENTRY_ADDR) {
                    vrc = BAO_ERR_BAD_HEADER;
                }
                if (vrc != BAO_OK) {
                    s_boot0_dfu_udc.dfu_status = BAO_DFU_ERR_VERIFY;
                    s_boot0_dfu_udc.dfu_state  = BAO_DFU_STATE_ERROR;
                    st->result_code            = vrc;
                } else {
                    bao_sig_in_flash_t sram_sig;
                    memcpy(&sram_sig, sram_stage, sizeof(sram_sig));
                    uint32_t prog_len = BAO_SIG_UNSIGNED_LEN + sram_sig.sealed.signed_len;
                    int prc = bao_boot0_program_stage_b_rram(BAO_APP_SLOT_BASE, sram_stage, prog_len);
                    if (prc != BAO_OK) {
                        s_boot0_dfu_udc.dfu_status = BAO_DFU_ERR_WRITE;
                        s_boot0_dfu_udc.dfu_state  = BAO_DFU_STATE_ERROR;
                        st->result_code            = prc;
                    } else {
                        s_boot0_dfu_udc.dfu_status = BAO_DFU_STATUS_OK;
                        s_boot0_dfu_udc.dfu_state  = BAO_DFU_STATE_MANIFEST_WAIT_RESET;
                        st->dfu_image_programmed   = true;
                        st->dfu_programmed_bytes   = prog_len;
                        tud_disconnect_bao(&s_boot0_dfu_udc);

#if defined(BAO_HOST_MOCK)
                        const bao_sig_in_flash_t *rram_sig =
                            (const bao_sig_in_flash_t *)(const void *)bao_mock_rram_read_ptr(
                                BAO_APP_SLOT_BASE, sizeof(bao_sig_in_flash_t));
                        return boot0_finalize_and_jump(
                            st, rram_sig ? rram_sig : &sram_sig, masked_entry, tag_le);
#else
                        const bao_sig_in_flash_t *rram_sig =
                            (const bao_sig_in_flash_t *)(uintptr_t)BAO_APP_SLOT_BASE;
                        return boot0_finalize_and_jump(st, rram_sig, masked_entry, tag_le);
#endif
                    }
                }
            }
        }

        iter++;
        if (max_poll_iters > 0u && iter >= max_poll_iters) {
            break;
        }
    }
    return st->result_code;
}

int bao_boot0_verify_and_handoff(const uint8_t *stage_b_image_opt,
                                 size_t stage_b_len,
                                 bao_boot0_handoff_t *out_handoff_opt) {
    bao_boot0_handoff_t local;
    bao_boot0_handoff_t *st = out_handoff_opt ? out_handoff_opt : &local;
    memset(st, 0, sizeof(*st));
    st->boot_ctx.action                  = BAO_BOOT_ACTION_NORMAL;
    st->boot_ctx.monotonic_version_floor = bao_otp_read_monotonic_version();

    /* 0. Classify RCU_RST_STAT ONCE into AORAM 'BHND' (`0x5030_0020`) BEFORE W1C clear! */
    (void)bao_boot_classify_reset(&st->boot_ctx);

    /* 1. Bring up clocks & 1 ms TickTimer; on transient clock fault, arm bounded WDT retry */
    int rc = bao_boot_clocks_init(&st->boot_ctx.clocks);
    if (rc != BAO_OK) {
        st->nonsec_retry_armed = true;
        st->result_code        = bao_boot_nonsec_fault_retry_or_sleep(&st->boot_ctx, rc);
        return st->result_code;
    }

    /* 2. Tamper-guard audit, BIO BDMA filter init, zero-backfeed pin isolation & IFRAM zero */
    rc = bao_boot_tamper_audit_and_zero_ifram(&st->boot_ctx.ifram_audit);
    if (rc != BAO_OK) {
        st->fail_closed_halted = true;
        st->result_code        = rc;
        bao_boot_fail_closed_halt();
        return rc;
    }

    /* 3. Check PC13 / SW_PROG Stage-A DFU recovery pin FIRST BEFORE Stage-B signature check! */
    bool enter_dfu = false;
    rc = bao_boot_check_pc13_recovery(&st->boot_ctx, &enter_dfu);
    if (rc != BAO_OK) {
        st->nonsec_retry_armed = true;
        st->result_code        = bao_boot_nonsec_fault_retry_or_sleep(&st->boot_ctx, rc);
        return st->result_code;
    }
    if (enter_dfu) {
        st->result_code = BAO_OK;
#if defined(BAO_HOST_MOCK)
        return bao_boot0_run_usb_dfu_loop(st, 32u);
#else
        return bao_boot0_run_usb_dfu_loop(st, 0u);
#endif
    }

    /* 4. Non-security battery readiness check (brownout -> 0.5 mA PD; OVP -> bounded WDT retry) */
    rc = bao_boot_battery_gate(&st->boot_ctx, NULL, NULL);
    if (rc == BAO_ERR_LOW_BATTERY) {
        st->result_code = rc;
        return rc;
    }
    if (rc != BAO_OK) {
        st->nonsec_retry_armed = true;
        st->result_code        = bao_boot_nonsec_fault_retry_or_sleep(&st->boot_ctx, rc);
        return st->result_code;
    }

    /* 5. Locate Stage-B `SignatureInFlash` image at `0x6006_8000` */
    const uint8_t *img_ptr = stage_b_image_opt;
    size_t         img_cap = stage_b_len;
#if !defined(BAO_HOST_MOCK)
    if (img_ptr == NULL) {
        img_ptr = (const uint8_t *)(uintptr_t)BAO_APP_SLOT_BASE;
        img_cap = BAO_STAGE_B_MAX_BYTES;
    }
#else
    if (img_ptr == NULL) {
        const uint8_t *slot_hdr = bao_mock_rram_read_ptr(BAO_APP_SLOT_BASE, BAO_SIGBLOCK_LEN);
        if (slot_hdr != NULL) {
            bao_sig_in_flash_t tmp_sig;
            memcpy(&tmp_sig, slot_hdr, sizeof(tmp_sig));
            uint32_t total_want = BAO_SIG_UNSIGNED_LEN + tmp_sig.sealed.signed_len;
            if (tmp_sig.sealed.signed_len >= (BAO_SIGBLOCK_LEN - BAO_SIG_UNSIGNED_LEN) &&
                total_want <= BAO_STAGE_B_MAX_BYTES) {
                img_ptr = bao_mock_rram_read_ptr(BAO_APP_SLOT_BASE, total_want);
                img_cap = img_ptr ? (size_t)total_want : 0u;
            }
            if (img_ptr == NULL) {
                img_ptr = slot_hdr;
                img_cap = BAO_SIGBLOCK_LEN;
            }
        }
    }
#endif

    uint32_t masked_entry = 0u;
    uint32_t tag_le       = 0u;
    if (img_ptr == NULL) {
        rc = BAO_ERR_BAD_HEADER;
    } else {
        /* 6. Validate Stage-B `SignatureInFlash` (`Ed25519ph`) using Stage-A's pubkeys @ 0x6006_0000 */
        rc = bao_boot_verify_stage_b_image(img_ptr, img_cap, NULL, &masked_entry, &tag_le);
        if (rc == BAO_OK && (masked_entry ^ tag_le) != BAO_APP_ENTRY_ADDR) {
            rc = BAO_ERR_BAD_HEADER;
        }
    }

    if (rc != BAO_OK) {
        st->fail_closed_halted = true;
        st->result_code        = rc;
#if defined(BAO_HOST_MOCK)
        int dfu_rc = bao_boot0_run_usb_dfu_loop(st, 32u);
        if (st->jumped_to_app) {
            st->fail_closed_halted = false;
            return dfu_rc;
        }
        return rc;
#else
        return bao_boot0_run_usb_dfu_loop(st, 0u);
#endif
    }

    const bao_sig_in_flash_t *verified_sig = (const bao_sig_in_flash_t *)(const void *)img_ptr;
    return boot0_finalize_and_jump(st, verified_sig, masked_entry, tag_le);
}

#if defined(BAO_BUILDING_BOOT0_ROM)
/* Link-time references keeping all 7 silicon-verified RV32IM kernels live & callable in Stage-A */
uint32_t bao_boot0_verified_kernels_selftest(void) {
    uint32_t mv = bao_verified_cw2017_mv(13920u);
    uint32_t fl = bao_verified_fl_warm_cool_split(325u, 40u);
    uint32_t lb = bao_verified_msc_lba_bounds(0u, 8u, 512u);
    uint32_t gt = bao_verified_gt911_transform(650u, 100u);
    return (mv == 4350u && fl != 0u && lb == 1u && gt == ((379u << 16) | 650u)) ? 1u : 0u;
}
#endif

int bao_boot0_rom_main(void) {
#if defined(BAO_BUILDING_BOOT0_ROM)
    if (bao_boot0_verified_kernels_selftest() != 1u) {
        bao_boot_fail_closed_halt();
        return BAO_ERR_CORRUPT;
    }
#endif
    return bao_boot0_verify_and_handoff(NULL, 0u, NULL);
}

int bao_boot0_entry(void) {
    return bao_boot0_rom_main();
}
