/*
 * test_bao_x4p_drivers.c — Comprehensive Host C Mock-Hardware Verification Suite
 *
 * Exercises EVERY Baochip-1x bare-metal driver module against register-level
 * hardware behavioral models, including an executable RV32I+BIO PicoRV32
 * interpreter running the REAL assembled BIO Core 0 (ESP32-C5 SPI) and
 * BIO Core 3 (700 MHz Mem2Mem DMA) machine-code words!
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <libgen.h>
#include "bao_x4p_board.h"
#include "bao_verified_kernels.h"
#include "bao_boot_stage.h"
#include "bao_boot0_rom.h"
#include "bao_epd_driver.h"
#include "bao_i2c_sensors.h"
#include "bao_sd_spi_bio_dma.h"
#include "bao_usb_msc_udc.h"
#include "bao_fat32.h"
#include "bao_frontlight_wifi_companion.h"
#include "bao_ereader_policy.h"

/* =========================================================================
 * 1. Simulated Baochip-1x SoC + External X4 Pro + TTIHP27a + ESP32-C5 State
 * ========================================================================= */

#define MOCK_SRAM_SIZE  (64u * 1024u) /* 64 KiB slice of 0x6100_0000..0x6100_FFFF */
#define MOCK_SD_SECTORS 512u          /* 256 KiB SD card for multi-cluster FAT32 + 48KB books */
#define EPD_LOG_MAX     256u

typedef struct {
    uint8_t  cmd;
    uint32_t data_len;
    uint8_t  first_bytes[16];
    uint8_t  last_bytes[4];
} epd_cmd_record_t;

typedef struct {
    uint32_t words[16];
    uint32_t head;
    uint32_t tail;
    uint32_t count;
} mock_fifo_t;

typedef struct {
    /* Clocks / Counters */
    uint32_t now_ms;
    uint32_t delay_us_total;
    uint32_t dcache_flush_count;
    uint32_t fence_count;
    uint32_t tamper_violations;
    uint32_t sdio_access_violations;
    uint32_t spi_eot_evt_violations;
    uint32_t spi_clk_violations;
    uint32_t aoram_erratum_violations;

    /* Simulated Memory Spaces */
    uint8_t  ifram0[128u * 1024u]; /* 0x5000_0000..0x5001_FFFF */
    uint8_t  ifram1[128u * 1024u]; /* 0x5002_0000..0x5003_FFFF */
    uint8_t  sram[MOCK_SRAM_SIZE]; /* 0x6100_0000..0x6100_FFFF */
    uint8_t  dfu_sram_stage[96u * 1024u]; /* 0x6102_0000..0x6103_7FFF Stage-A DFU staging */
    uint8_t  stage_a_rram[32u * 1024u];   /* 0x6006_0000..0x6006_7FFF Stage-A RRAM slot */
    uint8_t  stage_b_rram[96u * 1024u];   /* 0x6006_8000..0x6007_FFFF Stage-B RRAM slot */
    uint8_t  runtime_storage_rram[4096];  /* 0x6016_0000..0x6016_0FFF Runtime Storage (0x6016_0000..3F A/B ARB) */
    bool     rram_mock_write_fail;        /* Fault-injection toggle for RRAM read-back failure tests */
    uint32_t rram_staged_32b_commits;
    uint32_t aoram[4096];          /* 0x5030_0000..0x5030_3FFF */

    /* IOX / GPIO / INTCR / INTFR */
    uint32_t crafsel[12];
    uint32_t intcr[8];
    uint32_t intfr;
    uint32_t gpio_out[6];
    uint32_t gpio_oe[6];
    uint32_t gpio_pu[6];
    uint32_t gpio_ext_in[6];
    uint32_t biosel;
    uint32_t schmitt[6];

    /* UDMA & IRQ Arrays */
    uint32_t udma_cg;
    uint32_t irq_ev_pending[20];
    uint32_t irq_ev_enable[20];
    uint32_t spim1_regs[16];
    uint32_t spim2_regs[16];
    uint32_t i2c0_regs[16];
    uint32_t uart0_regs[16];

    /* PWM1 */
    uint32_t pwm_cg;
    uint32_t pwm1_cmd;
    uint32_t pwm1_cfg;
    uint32_t pwm1_threshold;
    uint32_t pwm1_th_ch[4];
    uint32_t pwm1_updates;

    /* AON / PMU / Internal RTC / CGU / RCU / WDT / KPC / AOBUREG / ADC */
    uint32_t cgu_osc_ctrl;
    uint32_t cgu_pll_ctrl;
    uint32_t cgu_pll_mn;
    uint32_t cgu_fd_fclk;
    uint32_t cgu_fd_aclk;
    uint32_t cgu_fd_pclk;
    uint32_t cgu_fd_perclk;
    uint32_t cgu_set;
    uint32_t rcu_rst_stat;
    uint32_t wdt_load;
    uint32_t wdt_control;
    uint32_t wdt_intclr_count;
    bool     wdt_unlocked;
    uint32_t kpc_ctrl;
    uint32_t aobureg[8];
    uint32_t uart2_setup;
    uint32_t adc_cr_cfg;
    uint32_t adc_data_raw;
    uint32_t adc_status;
    uint32_t adc_sample_count;
    uint32_t adc_pc5_low_samples;
    uint32_t ticktimer_control;
    uint32_t ticktimer_clks_per_tick;
    uint32_t ticktimer_ev_pending;
    uint32_t ticktimer_ev_enable;
    uint32_t public_uuid[16]; /* 64-byte RO public UUID 0x603E_0000..0x603E_003F */
    uint32_t aon_clk32k_sel;
    uint32_t aon_clk1hz_fd;
    uint32_t pmu_wkupmask;
    uint32_t pmu_wkupstat;
    uint32_t pmu_crpd;
    uint32_t pmu_pdar;
    uint32_t rtc_dr;
    uint32_t rtc_mr;
    uint32_t rtc_lr;
    uint32_t rtc_cr;
    uint32_t rtc_imsc;

    /* BIO_BDMA (Core 0 WiFi SPI + Core 3 Mem2Mem DMA) */
    uint32_t    bio_ctrl;
    uint32_t    bio_config;
    uint32_t    bio_mem_gutter;
    uint32_t    bio_peri_gutter;
    uint32_t    bio_ebreak_parks[4];
    uint32_t    bio_event_status;
    uint32_t    bio_qdiv[4];
    uint32_t    bio_imem[4][1024];
    uint32_t    bio_filter_base[4];
    uint32_t    bio_filter_bounds[4];
    mock_fifo_t bio_fifo[4];

    /* Corigine UDC */
    uint32_t udc_phy_writes;
    uint32_t udc_phy_regs[128];
    uint32_t udc_devconfig;
    uint32_t udc_eventconfig;
    uint32_t udc_usbcmd;
    uint32_t udc_usbsts;
    uint32_t udc_dcbaplo;
    uint32_t udc_portsc;
    uint32_t udc_epenable;
    uint32_t udc_cmdpara0;
    uint32_t udc_cmdpara1;
    uint32_t udc_cmdctrl;
    uint32_t udc_iman;
    uint32_t udc_erstsz;
    uint32_t udc_erstbalo;
    uint32_t udc_erdplo;
    uint32_t udc_soft_resets;
    uint32_t udc_dummy_reads;
    uint32_t udc_doorbell_count;
    uint32_t udc_last_doorbell;
    uint32_t udc_last_cmd_type;
    uint32_t udc_last_cmd_para0;
    uint32_t udc_upd_ep0_mps_calls;

    /* EPD Panel Simulation (bit-bang probe + SPIM2 command recorder) */
    bao_epd_controller_t epd_sim_type;
    bool                 epd_sim_blank_ver_rmtp;
    uint8_t              epd_sim_flg;
    uint8_t              epd_sim_ver[5];
    uint8_t              epd_sim_rmtp[48];
    bool                 epd_bb_prev_sclk;
    bool                 epd_bb_prev_cs;
    int                  epd_bb_bit;
    uint8_t              epd_bb_shift;
    bool                 epd_bb_in_read;
    uint8_t              epd_bb_cmd;
    uint32_t             epd_bb_read_idx;
    uint8_t              epd_bb_read_buf[64];
    uint32_t             epd_bb_read_len;
    epd_cmd_record_t     epd_log[EPD_LOG_MAX];
    uint32_t             epd_log_count;
    uint32_t             epd_spim2_transfers;
    bool                 epd_sim_temp_valid;
    int8_t               epd_sim_temp_c;

    /* GT911 Touch Model */
    bool     gt_prev_rst;
    uint8_t  gt_latched_addr;
    bool     gt_force_alt_addr_only;
    uint8_t  gt_cfg[185];  /* 0x8047..0x80FF */
    uint8_t  gt_fresh;     /* 0x8100 */
    uint8_t  gt_status;    /* 0x814E */
    uint8_t  gt_coords[32];/* 0x8150..0x816F */
    uint32_t gt_clear_writes;

    /* CW2017 Fuel Gauge Model */
    uint8_t  cw_regs[0x60];
    uint8_t  cw_reset_seq[3];
    uint32_t cw_reset_step;
    bool     cw_force_nack;

    /* Legacy BM8563 (0x51) probe detector — Rev G P14 drops U_RTC so 0x51 must NEVER be probed! */
    uint8_t  bm_regs[16];
    uint32_t i2c_0x51_probes;

    /* microSD SPI Model */
    uint8_t  sd_sectors[MOCK_SD_SECTORS][512];
    uint32_t sd_pwr_cycles;
    bool     sd_prev_pwr_on;
    uint32_t sd_fail_first_n_mounts;
    uint32_t sd_cur_mount_seen;
    uint8_t  sd_resp_queue[600];
    uint32_t sd_resp_pos;
    uint32_t sd_resp_len;
    uint8_t  sd_cmd_buf[6];
    uint32_t sd_cmd_pos;
    bool     sd_in_write_block;
    bool     sd_in_multi_read;
    bool     sd_in_multi_write;
    uint32_t sd_multi_read_lba;
    uint32_t sd_write_lba;
    uint8_t  sd_write_buf[520];
    uint32_t sd_write_pos;
    bool     sd_acmd_next;
    uint32_t sd_acmd41_polls;
    uint32_t sd_cmd18_count;
    uint32_t sd_cmd12_count;
    uint32_t sd_acmd23_count;
    uint32_t sd_cmd25_count;
    uint32_t sd_stop_tran_0xfd_count;
    bool     sd_inject_cmd25_data_crc_err;
    bool     sd_use_csd_v1;
    bool     sd_corrupt_next_read_crc;
    uint32_t sd_sector_reads_count;

    /* ESP32-C5 ESP-Hosted 2-Phase Split-Transaction SPI Slave Model (+ Multi-Frame RPC Queue) */
    uint8_t  wifi_rx_captured[300];
    uint32_t wifi_rx_len;
    uint8_t  wifi_req_saved[300];
    uint32_t wifi_req_saved_len;
    uint8_t  wifi_tx_reply[300];
    uint32_t wifi_tx_len;
    uint32_t wifi_rx_bit_pos;
    uint32_t wifi_tx_bit_pos;
    uint8_t  wifi_cur_in;
    uint8_t  wifi_cur_out;
    uint8_t  wifi_slave_phase; /* 0 = awaiting Phase-1 REQ on MOSI; 1 = staged Phase-2 RSP on MISO */
    uint32_t wifi_split_txns_completed;
    bool     wifi_prev_clk;
    bool     wifi_prev_cs;
    uint8_t  wifi_rpc_replies[8][300];
    uint32_t wifi_rpc_reply_lens[8];
    uint8_t  wifi_rpc_captured[8][300];
    uint32_t wifi_rpc_captured_lens[8];
    uint32_t wifi_rpc_queue_count;
    uint32_t wifi_rpc_queue_idx;

    /* Rev E Standalone Open-Drain Input-Only Contention Monitor (PA5/PA6/PF4/PF5) */
    uint32_t rev_e_pin_contention_violations;
    uint32_t esp_uart_tx_bytes;
} mock_hw_t;

static mock_hw_t g_hw;

static void fifo_push(mock_fifo_t *f, uint32_t v) {
    if (f->count < 9u) {
        f->words[f->tail] = v;
        f->tail = (f->tail + 1u) % 9u;
        f->count++;
    }
}
static bool fifo_pop(mock_fifo_t *f, uint32_t *out) {
    if (f->count == 0u) return false;
    *out = f->words[f->head];
    f->head = (f->head + 1u) % 9u;
    f->count--;
    return true;
}

static uint32_t mock_gpio_pin_level(bao_pin_t p) {
    uint32_t mask = 1u << p.pin;
    if ((g_hw.gpio_oe[p.port] & mask) != 0u) {
        return (g_hw.gpio_out[p.port] & mask) ? 1u : 0u;
    }
    return (g_hw.gpio_ext_in[p.port] & mask) ? 1u : 0u;
}

static void mock_set_ext_pin(bao_pin_t p, bool high) {
    if (high) g_hw.gpio_ext_in[p.port] |=  (1u << p.pin);
    else      g_hw.gpio_ext_in[p.port] &= ~(1u << p.pin);
}

/* =========================================================================
 * 2. Executable RV32I + BIO PicoRV32 Interpreter (Runs Real Core 0 & Core 3 Code!)
 * ========================================================================= */

static bool bio_filter_allows(uint32_t addr) {
    uint32_t page = addr >> 12;
    for (uint32_t w = 0u; w < 4u; ++w) {
        uint32_t base   = g_hw.bio_filter_base[w];
        uint32_t bounds = g_hw.bio_filter_bounds[w];
        if (bounds > 0u && page >= base && page < (base + bounds)) {
            return true;
        }
    }
    return false;
}

static uint32_t bio_ext_read32(uint32_t addr) {
    assert(bio_filter_allows(addr) && "BIO BDMA load blocked by hardware filter!");
    uint32_t v = 0u;
    if (addr >= BAO_IFRAM0_BASE && addr <= BAO_IFRAM0_USABLE_END - 3u) {
        memcpy(&v, &g_hw.ifram0[addr - BAO_IFRAM0_BASE], 4u);
    } else if (addr >= BAO_IFRAM1_BASE && addr <= BAO_IFRAM1_END - 3u) {
        memcpy(&v, &g_hw.ifram1[addr - BAO_IFRAM1_BASE], 4u);
    } else if (addr >= BAO_SRAM_BASE && addr < BAO_SRAM_BASE + MOCK_SRAM_SIZE - 3u) {
        memcpy(&v, &g_hw.sram[addr - BAO_SRAM_BASE], 4u);
    }
    return v;
}

static void bio_ext_write32(uint32_t addr, uint32_t val) {
    assert(bio_filter_allows(addr) && "BIO BDMA store blocked by hardware filter!");
    if (addr >= BAO_IFRAM0_BASE && addr <= BAO_IFRAM0_USABLE_END - 3u) {
        memcpy(&g_hw.ifram0[addr - BAO_IFRAM0_BASE], &val, 4u);
    } else if (addr >= BAO_IFRAM1_BASE && addr <= BAO_IFRAM1_END - 3u) {
        memcpy(&g_hw.ifram1[addr - BAO_IFRAM1_BASE], &val, 4u);
    } else if (addr >= BAO_SRAM_BASE && addr < BAO_SRAM_BASE + MOCK_SRAM_SIZE - 3u) {
        memcpy(&g_hw.sram[addr - BAO_SRAM_BASE], &val, 4u);
    }
}

/* Mode 0 2-Phase Split-Transaction SPI2 slave wired to BIO4(CLK)/BIO5(MOSI)/BIO6(MISO)/BIO7(CS#) */
static uint32_t wifi_spi_slave_step(uint32_t gpio_out) {
    bool clk  = ((gpio_out >> 4) & 1u) != 0u;
    bool mosi = ((gpio_out >> 5) & 1u) != 0u;
    bool cs_n = ((gpio_out >> 7) & 1u) != 0u;

    if (cs_n) {
        if (!g_hw.wifi_prev_cs) {
            if (g_hw.wifi_slave_phase == 0u) {
                /* Phase-1 REQ complete: parse REQ asynchronously, stage RSP TX DMA, assert DATA_READY! */
                memcpy(g_hw.wifi_req_saved, g_hw.wifi_rx_captured, g_hw.wifi_rx_len);
                g_hw.wifi_req_saved_len = g_hw.wifi_rx_len;
                if (g_hw.wifi_rpc_queue_count > 0u &&
                    g_hw.wifi_rpc_queue_idx < g_hw.wifi_rpc_queue_count &&
                    g_hw.wifi_rpc_queue_idx < 8u) {
                    uint32_t slot = g_hw.wifi_rpc_queue_idx++;
                    memcpy(g_hw.wifi_rpc_captured[slot], g_hw.wifi_rx_captured, g_hw.wifi_rx_len);
                    g_hw.wifi_rpc_captured_lens[slot] = g_hw.wifi_rx_len;
                    g_hw.wifi_tx_len = g_hw.wifi_rpc_reply_lens[slot];
                    memcpy(g_hw.wifi_tx_reply, g_hw.wifi_rpc_replies[slot], g_hw.wifi_tx_len);
                }
                mock_set_ext_pin(PIN_WIFI_HANDSHAKE, false);
                mock_set_ext_pin(PIN_WIFI_DATA_READY, true);
                g_hw.wifi_slave_phase = 1u;
            } else {
                /* Phase-2 RSP readout complete: drop DATA_READY, re-assert HANDSHAKE, restore REQ record */
                memcpy(g_hw.wifi_rx_captured, g_hw.wifi_req_saved, g_hw.wifi_req_saved_len);
                g_hw.wifi_rx_len = g_hw.wifi_req_saved_len;
                mock_set_ext_pin(PIN_WIFI_DATA_READY, false);
                mock_set_ext_pin(PIN_WIFI_HANDSHAKE, true);
                g_hw.wifi_slave_phase = 0u;
                g_hw.wifi_split_txns_completed++;
            }
        }
        g_hw.wifi_rx_bit_pos = 0u;
        g_hw.wifi_tx_bit_pos = 0u;
        g_hw.wifi_cur_in     = 0u;
        g_hw.wifi_prev_cs    = true;
        g_hw.wifi_prev_clk   = clk;
        return 0u;
    }
    if (g_hw.wifi_prev_cs && !cs_n) {
        g_hw.wifi_rx_len     = 0u;
        g_hw.wifi_rx_bit_pos = 0u;
        g_hw.wifi_tx_bit_pos = 0u;
        g_hw.wifi_cur_in     = 0u;
        if (g_hw.wifi_slave_phase == 0u) {
            /* Phase 1: Slave has NOT processed REQ yet -> MISO stays 0x00 idle, DATA_READY=0! */
            mock_set_ext_pin(PIN_WIFI_DATA_READY, false);
            g_hw.wifi_cur_out = 0u;
        } else {
            /* Phase 2: Slave shifts staged RSP TX DMA buffer onto MISO */
            g_hw.wifi_cur_out = (g_hw.wifi_tx_len > 0u) ? g_hw.wifi_tx_reply[0] : 0u;
        }
    }
    g_hw.wifi_prev_cs = false;

    /* Mode 0: sample MOSI on SCLK rising edge (MISO stays steady while SCLK HIGH) */
    if (!g_hw.wifi_prev_clk && clk) {
        g_hw.wifi_cur_in = (uint8_t)(((uint32_t)g_hw.wifi_cur_in << 1) | (mosi ? 1u : 0u));
        g_hw.wifi_rx_bit_pos++;
        if ((g_hw.wifi_rx_bit_pos & 7u) == 0u) {
            uint32_t byte_idx = (g_hw.wifi_rx_bit_pos >> 3) - 1u;
            if (byte_idx < sizeof(g_hw.wifi_rx_captured)) {
                g_hw.wifi_rx_captured[byte_idx] = g_hw.wifi_cur_in;
                g_hw.wifi_rx_len = byte_idx + 1u;
            }
            g_hw.wifi_cur_in = 0u;
        }
    }
    /* Mode 0: shift next MISO bit on SCLK falling edge (only during Phase-2 RSP!) */
    if (g_hw.wifi_prev_clk && !clk) {
        g_hw.wifi_tx_bit_pos++;
        if (g_hw.wifi_slave_phase == 1u) {
            uint32_t tx_idx = g_hw.wifi_tx_bit_pos >> 3;
            g_hw.wifi_cur_out = (tx_idx < g_hw.wifi_tx_len) ? g_hw.wifi_tx_reply[tx_idx] : 0u;
        } else {
            g_hw.wifi_cur_out = 0u;
        }
    }
    g_hw.wifi_prev_clk = clk;

    uint32_t miso_bit = (g_hw.wifi_cur_out >> (7u - (g_hw.wifi_tx_bit_pos & 7u))) & 1u;
    return miso_bit << 6; /* BIO6 = MISO */
}

typedef struct {
    uint32_t pc;
    uint32_t regs[16];
    uint32_t gpio_mask;
    uint32_t gpio_out;
    uint32_t gpio_dir;
} bio_sim_core_t;

static bio_sim_core_t g_bio_cores[4];

static void bio_sim_reset_core(uint32_t cid) {
    memset(&g_bio_cores[cid], 0, sizeof(g_bio_cores[cid]));
    g_bio_cores[cid].gpio_mask = 0xFFFFFFFFu;
}

static void bio_sim_run_core(uint32_t cid, uint32_t max_steps) {
    if ((g_hw.bio_ctrl & BAO_BIO_CTRL_EN(cid)) == 0u) {
        return;
    }
    bio_sim_core_t *c = &g_bio_cores[cid];
    for (uint32_t step = 0u; step < max_steps; ++step) {
        uint32_t insn = g_hw.bio_imem[cid][(c->pc >> 2) & 0x3FFu];
        uint32_t op   = insn & 0x7Fu;
        uint32_t rd   = (insn >> 7) & 0x1Fu;
        uint32_t f3   = (insn >> 12) & 0x7Fu & 7u;
        uint32_t rs1  = (insn >> 15) & 0x1Fu;
        uint32_t rs2  = (insn >> 20) & 0x1Fu;

        /* Check blocking FIFO read on rs1 */
        uint32_t v1 = 0u;
        if (rs1 < 16u) {
            v1 = (rs1 == 0u) ? 0u : c->regs[rs1];
        } else if (rs1 >= 16u && rs1 <= 19u) {
            if (g_hw.bio_fifo[rs1 - 16u].count == 0u) {
                break; /* Blocked waiting for host FIFO push */
            }
            (void)fifo_pop(&g_hw.bio_fifo[rs1 - 16u], &v1);
        } else if (rs1 == 21u) {
            /* Visible input pins (wired to ESP32-C5 slave MISO on BIO6!) */
            v1 = (c->gpio_out & c->gpio_dir) | wifi_spi_slave_step(c->gpio_out);
        }

        uint32_t v2 = (rs2 < 16u) ? ((rs2 == 0u) ? 0u : c->regs[rs2]) : 0u;
        uint32_t next_pc = c->pc + 4u;
        bool has_wb = false;
        uint32_t wb = 0u;

        if (op == 0x13u) { /* OP-IMM */
            int32_t imm = (int32_t)insn >> 20;
            uint32_t sh = (insn >> 20) & 0x1Fu;
            has_wb = true;
            switch (f3) {
                case 0u: wb = v1 + (uint32_t)imm; break;
                case 1u: wb = v1 << sh; break;
                case 5u: wb = (insn & 0x40000000u) ? (uint32_t)((int32_t)v1 >> sh) : (v1 >> sh); break;
                case 6u: wb = v1 | (uint32_t)imm; break;
                case 7u: wb = v1 & (uint32_t)imm; break;
                default: assert(0 && "Unsupported OP-IMM funct3 in BIO sim");
            }
        } else if (op == 0x33u) { /* OP */
            has_wb = true;
            if (f3 == 6u) wb = v1 | v2;
            else if (f3 == 0u) wb = (insn & 0x40000000u) ? (v1 - v2) : (v1 + v2);
            else assert(0 && "Unsupported OP funct3 in BIO sim");
        } else if (op == 0x03u) { /* LW */
            int32_t imm = (int32_t)insn >> 20;
            has_wb = true;
            wb = bio_ext_read32(v1 + (uint32_t)imm);
        } else if (op == 0x23u) { /* SW */
            int32_t imm = (((int32_t)insn >> 25) << 5) | (int32_t)((insn >> 7) & 0x1Fu);
            bio_ext_write32(v1 + (uint32_t)imm, v2);
        } else if (op == 0x63u) { /* BRANCH */
            int32_t imm = (((int32_t)(insn & 0x80000000u)) >> 19) |
                          (int32_t)((insn & 0x80u) << 4) |
                          (int32_t)((insn >> 20) & 0x7E0u) |
                          (int32_t)((insn >> 7) & 0x1Eu);
            bool take = (f3 == 0u) ? (v1 == v2) : (f3 == 1u) ? (v1 != v2) : false;
            if (take) next_pc = c->pc + (uint32_t)imm;
        } else if (op == 0x6Fu) { /* JAL */
            int32_t imm = (((int32_t)(insn & 0x80000000u)) >> 11) |
                          (int32_t)(insn & 0xFF000u) |
                          (int32_t)((insn >> 9) & 0x800u) |
                          (int32_t)((insn >> 20) & 0x7FEu);
            if (rd != 0u) { has_wb = true; wb = next_pc; }
            next_pc = c->pc + (uint32_t)imm;
        } else if (op == 0x73u) { /* SYSTEM: EBREAK park sentinel (BIO Erratum E15!) */
            g_hw.bio_ebreak_parks[cid]++;
            break;
        } else {
            assert(0 && "Unsupported opcode in BIO sim");
        }

        if (has_wb && rd != 0u) {
            if (rd < 16u) {
                c->regs[rd] = wb;
            } else if (rd >= 16u && rd <= 19u) {
                fifo_push(&g_hw.bio_fifo[rd - 16u], wb);
            } else if (rd == 20u) {
                /* Quantum barrier: tick SPI slave clock phase */
            } else if (rd == 21u) {
                c->gpio_out = (c->gpio_out & ~c->gpio_mask) | (wb & c->gpio_mask);
                (void)wifi_spi_slave_step(c->gpio_out);
            } else if (rd == 22u) {
                c->gpio_out |= (c->gpio_mask & wb);
                (void)wifi_spi_slave_step(c->gpio_out);
            } else if (rd == 23u) {
                uint32_t clr = c->gpio_mask & ~wb;
                c->gpio_out &= ~clr;
                (void)wifi_spi_slave_step(c->gpio_out);
            } else if (rd == 24u) {
                c->gpio_dir |= (c->gpio_mask & wb);
            } else if (rd == 25u) {
                c->gpio_dir &= ~(c->gpio_mask & wb);
            } else if (rd == 26u) {
                c->gpio_mask = wb;
            } else if (rd == 28u) {
                g_hw.bio_event_status |= (wb & 0x00FFFFFFu);
            } else if (rd == 29u) {
                g_hw.bio_event_status &= ~(wb & 0x00FFFFFFu);
            }
        }
        c->pc = next_pc;
    }
}

/* =========================================================================
 * 3. Peripheral Hardware Engines (EPD, I2C0, SPIM1, SPIM2, UART0, UDC)
 * ========================================================================= */

static void mock_epd_bitbang_snoop(void) {
    bool cs   = (mock_gpio_pin_level(PIN_BAO_EPD_CS_N) != 0u);
    bool sclk = (mock_gpio_pin_level(PIN_BAO_EPD_SCLK) != 0u);
    bool dc   = (mock_gpio_pin_level(PIN_BAO_EPD_DC_N) != 0u);
    bool mosi = (mock_gpio_pin_level(PIN_BAO_EPD_MOSI) != 0u);
    bool mosi_out = ((g_hw.gpio_oe[BAO_PORT_C] & (1u << 1)) != 0u);

    if (cs) {
        g_hw.epd_bb_prev_cs = true;
        g_hw.epd_bb_in_read = false;
        g_hw.epd_bb_bit     = 0;
        g_hw.epd_bb_shift   = 0u;
        return;
    }
    if (g_hw.epd_bb_prev_cs && !cs) {
        g_hw.epd_bb_prev_cs = false;
        g_hw.epd_bb_in_read = false;
        g_hw.epd_bb_bit     = 0;
        g_hw.epd_bb_shift   = 0u;
    }

    if (!dc && mosi_out) {
        if (!g_hw.epd_bb_prev_sclk && sclk) {
            g_hw.epd_bb_shift = (uint8_t)(((uint32_t)g_hw.epd_bb_shift << 1) | (mosi ? 1u : 0u));
            g_hw.epd_bb_bit++;
            if (g_hw.epd_bb_bit == 8) {
                g_hw.epd_bb_cmd      = g_hw.epd_bb_shift;
                g_hw.epd_bb_in_read  = true;
                g_hw.epd_bb_read_idx = 0u;
                g_hw.epd_bb_bit      = 0;
                memset(g_hw.epd_bb_read_buf, 0xFFu, sizeof(g_hw.epd_bb_read_buf));
                if (g_hw.epd_sim_type != BAO_EPD_CTRL_SSD1677) {
                    if (g_hw.epd_bb_cmd == 0x71u) {
                        g_hw.epd_bb_read_buf[0] = g_hw.epd_sim_flg;
                        g_hw.epd_bb_read_len    = 1u;
                    } else if (g_hw.epd_bb_cmd == 0x70u) {
                        memcpy(g_hw.epd_bb_read_buf, g_hw.epd_sim_ver, 5u);
                        g_hw.epd_bb_read_len = 5u;
                    } else if (g_hw.epd_bb_cmd == 0xA2u) {
                        g_hw.epd_bb_read_buf[0] = 0x00u; /* dummy byte */
                        memcpy(&g_hw.epd_bb_read_buf[1], g_hw.epd_sim_rmtp, 48u);
                        g_hw.epd_bb_read_len = 49u;
                    } else if (g_hw.epd_bb_cmd == 0x40u && g_hw.epd_sim_temp_valid) {
                        g_hw.epd_bb_read_buf[0] = (uint8_t)g_hw.epd_sim_temp_c;
                        g_hw.epd_bb_read_buf[1] = 0x00u;
                        g_hw.epd_bb_read_len    = 2u;
                    }
                } else {
                    if (g_hw.epd_bb_cmd == 0x1Bu && g_hw.epd_sim_temp_valid) {
                        g_hw.epd_bb_read_buf[0] = (uint8_t)g_hw.epd_sim_temp_c;
                        g_hw.epd_bb_read_buf[1] = 0x00u;
                        g_hw.epd_bb_read_len    = 2u;
                    } else {
                        g_hw.epd_bb_read_len = 0u;
                    }
                }
            }
        }
    } else if (dc && !mosi_out && g_hw.epd_bb_in_read) {
        /* Present current bit onto PC1 external input while SCLK=LOW */
        uint8_t cur_byte = (g_hw.epd_bb_read_idx < g_hw.epd_bb_read_len)
                               ? g_hw.epd_bb_read_buf[g_hw.epd_bb_read_idx]
                               : 0xFFu;
        bool bit_val = ((cur_byte >> (7 - g_hw.epd_bb_bit)) & 1u) != 0u;
        mock_set_ext_pin(PIN_BAO_EPD_MOSI, bit_val);
        if (g_hw.epd_bb_prev_sclk && !sclk) {
            g_hw.epd_bb_bit++;
            if (g_hw.epd_bb_bit == 8) {
                g_hw.epd_bb_bit = 0;
                g_hw.epd_bb_read_idx++;
            }
            uint8_t next_b = (g_hw.epd_bb_read_idx < g_hw.epd_bb_read_len)
                                 ? g_hw.epd_bb_read_buf[g_hw.epd_bb_read_idx]
                                 : 0xFFu;
            mock_set_ext_pin(PIN_BAO_EPD_MOSI, ((next_b >> (7 - g_hw.epd_bb_bit)) & 1u) != 0u);
        }
    }
    g_hw.epd_bb_prev_sclk = sclk;
}

static void mock_spim2_execute(void) {
    uint32_t cmd_addr = g_hw.spim2_regs[BAO_UDMA_CMD_SADDR / 4u];
    uint32_t cmd_size = g_hw.spim2_regs[BAO_UDMA_CMD_SIZE / 4u];
    uint32_t tx_addr  = g_hw.spim2_regs[BAO_UDMA_TX_SADDR / 4u];
    uint32_t tx_size  = g_hw.spim2_regs[BAO_UDMA_TX_SIZE / 4u];

    assert(bao_addr_is_safe_dma(cmd_addr, cmd_size));
    assert(bao_addr_is_safe_dma(tx_addr, tx_size));

    const uint32_t *cmds = (const uint32_t *)bao_mock_ifram_phys_to_host(cmd_addr);
    const uint8_t  *tx   = (const uint8_t *)bao_mock_ifram_phys_to_host(tx_addr);

    for (uint32_t i = 0u; i < cmd_size / 4u; ++i) {
        uint32_t op = cmds[i] >> 28;
        if (op == 0x0u) {
            uint32_t div = cmds[i] & 0xFFu;
            if (div < 2u) g_hw.spi_clk_violations++;
        } else if (op == 0x9u) {
            if ((cmds[i] & 1u) != 0u) g_hw.spi_eot_evt_violations++;
        }
    }

    bool dc = (mock_gpio_pin_level(PIN_BAO_EPD_DC_N) != 0u);
    if (!dc && tx_size == 1u) {
        if (g_hw.epd_log_count < EPD_LOG_MAX) {
            epd_cmd_record_t *rec = &g_hw.epd_log[g_hw.epd_log_count++];
            memset(rec, 0, sizeof(*rec));
            rec->cmd = tx[0];
        }
        /* Simulate BUSY pulse + INTCR0 flag on activation commands */
        if (tx[0] == 0x12u || tx[0] == 0x20u || tx[0] == 0x04u || tx[0] == 0x02u) {
            bool idle_lvl = (g_hw.epd_sim_type == BAO_EPD_CTRL_SSD1677) ? false : true;
            mock_set_ext_pin(PIN_EPD_BUSY, idle_lvl);
            g_hw.intfr |= BAO_INTFR_BIT(BAO_INTCR_EPD_BUSY);
        }
    } else if (dc && g_hw.epd_log_count > 0u) {
        epd_cmd_record_t *rec = &g_hw.epd_log[g_hw.epd_log_count - 1u];
        for (uint32_t i = 0u; i < tx_size; ++i) {
            uint32_t idx = rec->data_len + i;
            if (idx < sizeof(rec->first_bytes)) {
                rec->first_bytes[idx] = tx[i];
            }
            rec->last_bytes[0] = rec->last_bytes[1];
            rec->last_bytes[1] = rec->last_bytes[2];
            rec->last_bytes[2] = rec->last_bytes[3];
            rec->last_bytes[3] = tx[i];
        }
        rec->data_len += tx_size;
    }

    g_hw.epd_spim2_transfers++;
    g_hw.spim2_regs[BAO_UDMA_CMD_SIZE / 4u] = 0u;
    g_hw.spim2_regs[BAO_UDMA_TX_SIZE / 4u]  = 0u;
}

static uint8_t mock_sd_spi_byte(uint8_t tx, bool cs_low) {
    if (!cs_low) {
        g_hw.sd_cmd_pos = 0u;
        return 0xFFu;
    }
    if (g_hw.sd_resp_pos < g_hw.sd_resp_len) {
        return g_hw.sd_resp_queue[g_hw.sd_resp_pos++];
    }
    if (g_hw.sd_in_write_block) {
        g_hw.sd_write_buf[g_hw.sd_write_pos++] = tx;
        if (g_hw.sd_write_pos == 516u) {
            /* 0xFE (1) + 512B data + 2B CRC = 515B; 516th byte clocks out 0x05 data response */
            if (g_hw.sd_write_buf[0] == 0xFEu && g_hw.sd_write_lba < MOCK_SD_SECTORS) {
                memcpy(g_hw.sd_sectors[g_hw.sd_write_lba], &g_hw.sd_write_buf[1], 512u);
            }
            g_hw.sd_in_write_block = false;
            g_hw.sd_write_pos      = 0u;
            return 0x05u; /* Data accepted */
        }
        return 0xFFu;
    }
    if (g_hw.sd_in_multi_write) {
        if (g_hw.sd_write_pos == 0u) {
            if (tx == 0xFFu) {
                return 0xFFu;
            }
            if (tx == 0xFDu) { /* CMD25 STOP_TRAN token */
                g_hw.sd_in_multi_write = false;
                g_hw.sd_stop_tran_0xfd_count++;
                return 0xFFu;
            }
            if (tx == 0xFCu) { /* CMD25 multi-block data token */
                g_hw.sd_write_buf[g_hw.sd_write_pos++] = 0xFCu;
                return 0xFFu;
            }
            return 0xFFu;
        }
        g_hw.sd_write_buf[g_hw.sd_write_pos++] = tx;
        if (g_hw.sd_write_pos == 516u) {
            if (g_hw.sd_inject_cmd25_data_crc_err) {
                g_hw.sd_inject_cmd25_data_crc_err = false;
                g_hw.sd_write_pos = 0u;
                return 0x0Bu; /* Data rejected due to CRC error -> triggers CMD25 error path! */
            }
            if (g_hw.sd_write_buf[0] == 0xFCu && g_hw.sd_write_lba < MOCK_SD_SECTORS) {
                memcpy(g_hw.sd_sectors[g_hw.sd_write_lba], &g_hw.sd_write_buf[1], 512u);
            }
            g_hw.sd_write_lba++;
            g_hw.sd_write_pos = 0u;
            return 0x05u; /* Data accepted */
        }
        return 0xFFu;
    }
    /* CMD18 continuous multi-block stream: emit next 0xFE+512B+CRC unless CMD12 (0x4C) arrives */
    if (g_hw.sd_in_multi_read && g_hw.sd_cmd_pos == 0u && tx == 0xFFu) {
        g_hw.sd_resp_pos = 0u;
        g_hw.sd_resp_len = 0u;
        g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xFEu;
        uint8_t *blk_p = &g_hw.sd_resp_queue[g_hw.sd_resp_len];
        if (g_hw.sd_multi_read_lba < MOCK_SD_SECTORS) {
            memcpy(blk_p, g_hw.sd_sectors[g_hw.sd_multi_read_lba], 512u);
        } else {
            memset(blk_p, 0, 512u);
        }
        uint16_t crc16 = bao_sd_crc16_ccitt(blk_p, 512u);
        if (g_hw.sd_corrupt_next_read_crc) {
            g_hw.sd_corrupt_next_read_crc = false;
            crc16 ^= 0x0001u;
        }
        g_hw.sd_resp_len += 512u;
        g_hw.sd_resp_queue[g_hw.sd_resp_len++] = (uint8_t)(crc16 >> 8);
        g_hw.sd_resp_queue[g_hw.sd_resp_len++] = (uint8_t)(crc16 & 0xFFu);
        g_hw.sd_multi_read_lba++;
        return g_hw.sd_resp_queue[g_hw.sd_resp_pos++];
    }

    if (g_hw.sd_cmd_pos == 0u) {
        if ((tx & 0xC0u) == 0x40u) {
            g_hw.sd_cmd_buf[g_hw.sd_cmd_pos++] = tx;
        }
        return 0xFFu;
    }

    g_hw.sd_cmd_buf[g_hw.sd_cmd_pos++] = tx;
    if (g_hw.sd_cmd_pos == 6u) {
        uint8_t  cmd = g_hw.sd_cmd_buf[0] & 0x3Fu;
        uint32_t arg = ((uint32_t)g_hw.sd_cmd_buf[1] << 24) |
                       ((uint32_t)g_hw.sd_cmd_buf[2] << 16) |
                       ((uint32_t)g_hw.sd_cmd_buf[3] << 8)  |
                       (uint32_t)g_hw.sd_cmd_buf[4];
        g_hw.sd_cmd_pos  = 0u;
        g_hw.sd_resp_pos = 0u;
        g_hw.sd_resp_len = 0u;

        /* Rev K K5: Require SD power rail ON (PC9 U_SD_SW TPS22919DCKR active-HIGH == 1) */
        if (mock_gpio_pin_level(PIN_SD_PWR_EN) != 1u) {
            return 0xFFu;
        }
        /* Fail first N mount attempts on CMD0 to test 4-attempt power-cycle retry! */
        if (cmd == 0u && g_hw.sd_cur_mount_seen <= g_hw.sd_fail_first_n_mounts) {
            return 0xFFu;
        }

        if (cmd == 0u) {
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x01u;
            g_hw.sd_acmd41_polls = 0u;
        } else if (cmd == 8u) {
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x01u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x01u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xAAu;
        } else if (cmd == 55u) {
            g_hw.sd_acmd_next = true;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x01u;
        } else if (cmd == 41u && g_hw.sd_acmd_next) {
            g_hw.sd_acmd_next = false;
            g_hw.sd_acmd41_polls++;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = (g_hw.sd_acmd41_polls >= 2u) ? 0x00u : 0x01u;
        } else if (cmd == 23u && g_hw.sd_acmd_next) {
            g_hw.sd_acmd_next = false;
            g_hw.sd_acmd23_count++;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
        } else if (cmd == 58u) {
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xC0u; /* Power up + CCS=1 (SDHC) */
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xFFu;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x80u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
        } else if (cmd == 9u) {
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xFEu;
            uint8_t csd[18];
            memset(csd, 0, sizeof(csd));
            if (g_hw.sd_use_csd_v1) {
                /* CSD v1.0 (CSD_STRUCTURE=0): READ_BL_LEN=9 (512B), C_SIZE=511, C_SIZE_MULT=2 -> 512*16 = 8192 secs */
                csd[0]  = 0x00u;
                csd[5]  = 0x09u;
                csd[6]  = 0x00u;
                csd[7]  = 0x7Fu;
                csd[8]  = 0xC0u; /* C_SIZE = (0x7F << 2) | 3 = 511 */
                csd[9]  = 0x01u;
                csd[10] = 0x00u; /* C_SIZE_MULT = (1 << 1) | 0 = 2 */
            } else {
                csd[0] = 0x40u; /* CSD_STRUCTURE = 1 (v2.0), C_SIZE=0 -> 1024 sectors */
            }
            uint16_t csd_crc = bao_sd_crc16_ccitt(csd, 16u);
            csd[16] = (uint8_t)(csd_crc >> 8);
            csd[17] = (uint8_t)(csd_crc & 0xFFu);
            memcpy(&g_hw.sd_resp_queue[g_hw.sd_resp_len], csd, 18u);
            g_hw.sd_resp_len += 18u;
        } else if (cmd == 17u) {
            g_hw.sd_sector_reads_count++;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xFEu;
            uint32_t sec_idx = g_hw.sd_use_csd_v1 ? (arg / 512u) : arg;
            uint8_t *blk_p = &g_hw.sd_resp_queue[g_hw.sd_resp_len];
            if (sec_idx < MOCK_SD_SECTORS) {
                memcpy(blk_p, g_hw.sd_sectors[sec_idx], 512u);
            } else {
                memset(blk_p, 0, 512u);
            }
            uint16_t crc16 = bao_sd_crc16_ccitt(blk_p, 512u);
            if (g_hw.sd_corrupt_next_read_crc) {
                g_hw.sd_corrupt_next_read_crc = false;
                crc16 ^= 0x8000u;
            }
            g_hw.sd_resp_len += 512u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = (uint8_t)(crc16 >> 8);
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = (uint8_t)(crc16 & 0xFFu);
        } else if (cmd == 24u) {
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
            g_hw.sd_in_write_block = true;
            g_hw.sd_write_lba      = arg;
            g_hw.sd_write_pos      = 0u;
        } else if (cmd == 18u) {
            g_hw.sd_cmd18_count++;
            g_hw.sd_in_multi_read  = true;
            g_hw.sd_multi_read_lba = arg;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
        } else if (cmd == 12u) {
            g_hw.sd_cmd12_count++;
            g_hw.sd_in_multi_read = false;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xFFu; /* Stuff byte */
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u; /* R1 */
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0xFFu; /* Ready */
        } else if (cmd == 25u) {
            g_hw.sd_cmd25_count++;
            g_hw.sd_in_multi_write = true;
            g_hw.sd_write_lba      = arg;
            g_hw.sd_write_pos      = 0u;
            g_hw.sd_resp_queue[g_hw.sd_resp_len++] = 0x00u;
        }
    }
    return 0xFFu;
}

static void mock_spim1_execute(void) {
    uint32_t cmd_addr = g_hw.spim1_regs[BAO_UDMA_CMD_SADDR / 4u];
    uint32_t cmd_size = g_hw.spim1_regs[BAO_UDMA_CMD_SIZE / 4u];
    uint32_t tx_addr  = g_hw.spim1_regs[BAO_UDMA_TX_SADDR / 4u];
    uint32_t rx_addr  = g_hw.spim1_regs[BAO_UDMA_RX_SADDR / 4u];
    uint32_t xfer_len = g_hw.spim1_regs[BAO_UDMA_TX_SIZE / 4u];

    assert(bao_addr_is_safe_dma(cmd_addr, cmd_size));
    assert(bao_addr_is_safe_dma(tx_addr, xfer_len));
    assert(bao_addr_is_safe_dma(rx_addr, xfer_len));

    const uint32_t *cmds = (const uint32_t *)bao_mock_ifram_phys_to_host(cmd_addr);
    const uint8_t  *tx   = (const uint8_t *)bao_mock_ifram_phys_to_host(tx_addr);
    uint8_t        *rx   = (uint8_t *)bao_mock_ifram_phys_to_host(rx_addr);

    bool cs_asserted = false;
    bool saw_fulldup = false;
    for (uint32_t i = 0u; i < cmd_size / 4u; ++i) {
        uint32_t op = cmds[i] >> 28;
        if (op == 0x0u) {
            if ((cmds[i] & 0xFFu) < 2u) g_hw.spi_clk_violations++;
        } else if (op == 0x1u) {
            cs_asserted = true;
        } else if (op == 0xCu) {
            saw_fulldup = true;
        } else if (op == 0x9u) {
            if ((cmds[i] & 1u) != 0u) g_hw.spi_eot_evt_violations++;
        }
    }
    assert(saw_fulldup && "SPIM1 must use FULL_DUPLEX opcode 0xC!");

    for (uint32_t i = 0u; i < xfer_len; ++i) {
        rx[i] = mock_sd_spi_byte(tx[i], cs_asserted);
    }

    g_hw.spim1_regs[BAO_UDMA_CMD_SIZE / 4u] = 0u;
    g_hw.spim1_regs[BAO_UDMA_TX_SIZE / 4u]  = 0u;
    g_hw.spim1_regs[BAO_UDMA_RX_SIZE / 4u]  = 0u;
}

static bool mock_i2c_device_xfer(uint8_t addr7, const uint8_t *tx, uint32_t tx_len,
                                 uint8_t *rx, uint32_t rx_len) {
    /* Rev K K5: GT911 requires BOTH U_PERIPH_SW (PA2==1) AND U_TOUCH_SW (PB0==1) active-HIGH ON! */
    bool gt_powered = (mock_gpio_pin_level(PIN_PERIPH_PWR_EN) == 1u) &&
                      (mock_gpio_pin_level(PIN_TOUCH_PWR_EN) == 1u);
    if (gt_powered && addr7 == g_hw.gt_latched_addr && addr7 != 0u) {
        if (tx_len >= 2u) {
            uint16_t reg = (uint16_t)(((uint16_t)tx[0] << 8) | (uint16_t)tx[1]);
            if (tx_len > 2u && rx_len == 0u) {
                for (uint32_t i = 0u; i < tx_len - 2u; ++i) {
                    uint16_t r = (uint16_t)(reg + i);
                    uint8_t  v = tx[2u + i];
                    if (r >= 0x8047u && r <= 0x80FFu) g_hw.gt_cfg[r - 0x8047u] = v;
                    else if (r == 0x8100u)            g_hw.gt_fresh = (v == 1u) ? 0u : v; /* auto-clears */
                    else if (r == 0x814Eu) {          g_hw.gt_status = v; if (v == 0u) g_hw.gt_clear_writes++; }
                }
            }
            if (rx_len > 0u) {
                for (uint32_t i = 0u; i < rx_len; ++i) {
                    uint16_t r = (uint16_t)(reg + i);
                    if (r >= 0x8047u && r <= 0x80FFu)      rx[i] = g_hw.gt_cfg[r - 0x8047u];
                    else if (r == 0x8100u)                 rx[i] = g_hw.gt_fresh;
                    else if (r == 0x8140u)                 rx[i] = '9';
                    else if (r == 0x8141u)                 rx[i] = '1';
                    else if (r == 0x8142u)                 rx[i] = '1';
                    else if (r == 0x8143u)                 rx[i] = '\0';
                    else if (r == 0x8144u)                 rx[i] = 0x60u;
                    else if (r == 0x8145u)                 rx[i] = 0x10u;
                    else if (r == 0x814Eu)                 rx[i] = g_hw.gt_status;
                    else if (r >= 0x8150u && r < 0x8170u)  rx[i] = g_hw.gt_coords[r - 0x8150u];
                    else                                   rx[i] = 0u;
                }
            }
        }
        return true;
    }

    /* CW2017BAAD (0x63) — Independent Authentic CellWise CW2017 Behavioral Model (`common_cw2017_regs.h`) */
    if (addr7 == CW2017_I2C_ADDR7 && !g_hw.cw_force_nack) {
        if (tx_len >= 1u) {
            uint8_t reg = tx[0];
            if (tx_len > 1u && rx_len == 0u) {
                for (uint32_t i = 0u; i < tx_len - 1u; ++i) {
                    uint8_t r = (uint8_t)(reg + i);
                    uint8_t v = tx[1u + i];
                    if (r < sizeof(g_hw.cw_regs)) {
                        g_hw.cw_regs[r] = v;
                        if (r == CW2017_REG_MODE_CONFIG && g_hw.cw_reset_step < 3u) {
                            g_hw.cw_reset_seq[g_hw.cw_reset_step++] = v;
                            if (g_hw.cw_reset_step == 3u &&
                                g_hw.cw_reset_seq[0] == CW2017_MODE_DEFAULT &&
                                g_hw.cw_reset_seq[1] == CW2017_MODE_RESTART &&
                                g_hw.cw_reset_seq[2] == CW2017_MODE_NORMAL &&
                                (g_hw.cw_regs[CW2017_REG_SOC_ALERT] & CW2017_CONFIG_UPDATE_FLG) != 0u &&
                                g_hw.cw_regs[CW2017_REG_BATINFO] == 0x50u &&
                                g_hw.cw_regs[CW2017_REG_BATINFO_END] == 0x23u) {
                                g_hw.cw_regs[CW2017_REG_VERSION] = 0x0Du; /* Running engine */
                                g_hw.cw_regs[CW2017_REG_SOC_INT] = 84u;   /* 84% SOC */
                            }
                        }
                    }
                }
            }
            if (rx_len > 0u) {
                for (uint32_t i = 0u; i < rx_len; ++i) {
                    uint8_t r = (uint8_t)(reg + i);
                    rx[i] = (r < sizeof(g_hw.cw_regs)) ? g_hw.cw_regs[r] : 0u;
                }
            }
        }
        return true;
    }

    /* BM8563 / PCF8563BS (0x51) — NOT POPULATED on BaoInk-X4P Rev G (P14)! */
    if (addr7 == BAO_BM8563_ADDR) {
        g_hw.i2c_0x51_probes++;
        return false; /* NACK: U_RTC removed on Board 1 Rev G */
    }

    return false; /* NACK */
}

static void mock_i2c0_execute(void) {
    uint32_t cmd_addr = g_hw.i2c0_regs[BAO_UDMA_CMD_SADDR / 4u];
    uint32_t cmd_size = g_hw.i2c0_regs[BAO_UDMA_CMD_SIZE / 4u];
    uint32_t tx_addr  = g_hw.i2c0_regs[BAO_UDMA_TX_SADDR / 4u];
    uint32_t tx_size  = g_hw.i2c0_regs[BAO_UDMA_TX_SIZE / 4u];
    uint32_t rx_addr  = g_hw.i2c0_regs[BAO_UDMA_RX_SADDR / 4u];
    uint32_t rx_size  = g_hw.i2c0_regs[BAO_UDMA_RX_SIZE / 4u];

    assert(bao_addr_is_safe_dma(cmd_addr, cmd_size));
    const uint32_t *cmds = (const uint32_t *)bao_mock_ifram_phys_to_host(cmd_addr);
    const uint8_t  *tx   = (tx_size > 0u) ? (const uint8_t *)bao_mock_ifram_phys_to_host(tx_addr) : NULL;
    uint8_t        *rx   = (rx_size > 0u) ? (uint8_t *)bao_mock_ifram_phys_to_host(rx_addr) : NULL;

    uint8_t addr7 = 0u;
    for (uint32_t i = 0u; i < cmd_size / 4u; ++i) {
        if ((cmds[i] >> 28) == 0x7u) { /* First WRB is 7-bit address + R/W */
            addr7 = (uint8_t)((cmds[i] & 0xFFu) >> 1);
            break;
        }
    }

    bool acked = mock_i2c_device_xfer(addr7, tx, tx_size, rx, rx_size);
    if (!acked && rx && rx_size > 0u) {
        memset(rx, 0xFFu, rx_size); /* Silicon behavior on NACK */
    }

    /* Latch IRQ_ARRAY12 BUSY_RISE (bit 12) + optional NACK (bit 8) */
    g_hw.irq_ev_pending[12] |= BAO_IRQ12_I2C_BUSY(0u);
    if (!acked) {
        g_hw.irq_ev_pending[12] |= BAO_IRQ12_I2C_NACK(0u);
    }
    g_hw.i2c0_regs[BAO_I2C_STATUS / 4u]     = 0u;
    g_hw.i2c0_regs[BAO_UDMA_CMD_SIZE / 4u]  = 0u;
    g_hw.i2c0_regs[BAO_UDMA_TX_SIZE / 4u]   = 0u;
    g_hw.i2c0_regs[BAO_UDMA_RX_SIZE / 4u]   = 0u;
}

static void mock_uart0_tx_execute(void) {
    uint32_t tx_addr = g_hw.uart0_regs[BAO_UDMA_TX_SADDR / 4u];
    uint32_t tx_size = g_hw.uart0_regs[BAO_UDMA_TX_SIZE / 4u];
    assert(bao_addr_is_safe_dma(tx_addr, tx_size));
    g_hw.esp_uart_tx_bytes += tx_size;
    g_hw.uart0_regs[BAO_UDMA_TX_SIZE / 4u] = 0u;
    g_hw.uart0_regs[BAO_UART_STATUS / 4u]  = 0u;
}

static void mock_uart0_rx_execute(void) {
    uint32_t rx_addr = g_hw.uart0_regs[BAO_UDMA_RX_SADDR / 4u];
    uint32_t rx_size = g_hw.uart0_regs[BAO_UDMA_RX_SIZE / 4u];
    assert(bao_addr_is_safe_dma(rx_addr, rx_size));
    memset(bao_mock_ifram_phys_to_host(rx_addr), 0, rx_size);
    g_hw.uart0_regs[BAO_UDMA_RX_SIZE / 4u] = 0u;
}

/* =========================================================================
 * 4. MMIO Bus Dispatch (bao_mock_*)
 * ========================================================================= */

void *bao_mock_ifram_phys_to_host(uint32_t phys_addr) {
    if (phys_addr >= BAO_IFRAM0_BASE && phys_addr <= BAO_IFRAM0_BOOT1_END) {
        return &g_hw.ifram0[phys_addr - BAO_IFRAM0_BASE];
    }
    if (phys_addr >= BAO_IFRAM1_BASE && phys_addr <= BAO_IFRAM1_END) {
        return &g_hw.ifram1[phys_addr - BAO_IFRAM1_BASE];
    }
    assert(0 && "Invalid IFRAM physical address in host mock");
    return NULL;
}

void *bao_mock_sram_phys_to_host(uint32_t phys_addr) {
    if (phys_addr >= BAO_SRAM_BASE && phys_addr < (BAO_SRAM_BASE + MOCK_SRAM_SIZE)) {
        return &g_hw.sram[phys_addr - BAO_SRAM_BASE];
    }
    if (phys_addr >= BAO_SRAM_DFU_STAGE_BASE &&
        phys_addr < (BAO_SRAM_DFU_STAGE_BASE + sizeof(g_hw.dfu_sram_stage))) {
        return &g_hw.dfu_sram_stage[phys_addr - BAO_SRAM_DFU_STAGE_BASE];
    }
    return NULL;
}

void bao_rram_set_mock_write_fail(bool enable_fail) {
    g_hw.rram_mock_write_fail = enable_fail;
}

int bao_mock_rram_stage_commit_32b(uint32_t dst_addr, const uint32_t words[8]) {
    if (!words || ((dst_addr & (BAO_RRAM_ALIGNMENT - 1u)) != 0u)) {
        return BAO_ERR_INVAL;
    }
    if (dst_addr < BAO_APP_SLOT_BASE ||
        dst_addr > (BAO_RRAM_WRITABLE_LIMIT - BAO_RRAM_ALIGNMENT)) {
        return BAO_ERR_TAMPER_ADDR;
    }
    /* When fault injection is enabled, simulate an RRAM array commit fault (array retains old bytes)
     * so `bao_rram_write_32b_staged()`'s real 8-word read-back verification catches the mismatch! */
    if (g_hw.rram_mock_write_fail) {
        return BAO_OK;
    }
    if (dst_addr >= BAO_APP_SLOT_BASE &&
        dst_addr <= (BAO_APP_SLOT_BASE + sizeof(g_hw.stage_b_rram) - BAO_RRAM_ALIGNMENT)) {
        memcpy(&g_hw.stage_b_rram[dst_addr - BAO_APP_SLOT_BASE], words, BAO_RRAM_ALIGNMENT);
        g_hw.rram_staged_32b_commits++;
        return BAO_OK;
    }
    if (dst_addr >= BAO_RRAM_STORAGE_BASE &&
        dst_addr <= (BAO_RRAM_STORAGE_BASE + sizeof(g_hw.runtime_storage_rram) - BAO_RRAM_ALIGNMENT)) {
        memcpy(&g_hw.runtime_storage_rram[dst_addr - BAO_RRAM_STORAGE_BASE], words, BAO_RRAM_ALIGNMENT);
        g_hw.rram_staged_32b_commits++;
        return BAO_OK;
    }
    return BAO_ERR_NOSPC;
}

const uint8_t *bao_mock_rram_read_ptr(uint32_t addr, uint32_t len) {
    if (len == 0u) {
        return NULL;
    }
    if (addr >= BAO_RRAM_STAGE_A_BASE && addr <= BAO_RRAM_STAGE_A_END) {
        uint32_t off = addr - BAO_RRAM_STAGE_A_BASE;
        if (len <= (sizeof(g_hw.stage_a_rram) - off)) {
            return &g_hw.stage_a_rram[off];
        }
        return NULL;
    }
    if (addr >= BAO_APP_SLOT_BASE && addr < (BAO_APP_SLOT_BASE + sizeof(g_hw.stage_b_rram))) {
        uint32_t off = addr - BAO_APP_SLOT_BASE;
        if (len <= (sizeof(g_hw.stage_b_rram) - off)) {
            return &g_hw.stage_b_rram[off];
        }
        return NULL;
    }
    if (addr >= BAO_RRAM_STORAGE_BASE &&
        addr < (BAO_RRAM_STORAGE_BASE + sizeof(g_hw.runtime_storage_rram))) {
        uint32_t off = addr - BAO_RRAM_STORAGE_BASE;
        if (len <= (sizeof(g_hw.runtime_storage_rram) - off)) {
            return &g_hw.runtime_storage_rram[off];
        }
        return NULL;
    }
    return NULL;
}

void bao_mock_dcache_flush(void) { g_hw.dcache_flush_count++; }
void bao_mock_fence(void)        { g_hw.fence_count++; }
void bao_mock_delay_us(uint32_t us) { g_hw.delay_us_total += us; }
void bao_mock_delay_ms(uint32_t ms) { g_hw.now_ms += ms; g_hw.delay_us_total += ms * 1000u; }
uint32_t bao_mock_millis(void)   { return g_hw.now_ms; }

static void mock_check_gpio_side_effects(uint32_t port) {
    /* Rev E/F Standalone Safety Monitor:
     *   - PA5/PA6/PA7 & PF0/PF1/PF4/PF5 must NEVER be push-pull OUT (R3-CRIT-04)
     *   - PC6 (Rev F spare/NC, Q_B086_SLEEP removed) must NEVER be driven OUT (R3-R2-CRIT-01)
     *   - PC13 (USB_SE0_PROG_N) must NEVER be driven push-pull HIGH (REV2-C04) */
    if (port == BAO_PORT_A && (g_hw.gpio_oe[BAO_PORT_A] & ((1u << 5) | (1u << 6) | (1u << 7))) != 0u) {
        g_hw.rev_e_pin_contention_violations++;
    }
    if (port == BAO_PORT_F && (g_hw.gpio_oe[BAO_PORT_F] & ((1u << 0) | (1u << 1) | (1u << 4) | (1u << 5))) != 0u) {
        g_hw.rev_e_pin_contention_violations++;
    }
    if (port == BAO_PORT_C && (g_hw.gpio_oe[BAO_PORT_C] & (1u << 6)) != 0u) {
        g_hw.rev_e_pin_contention_violations++;
    }
    if (port == BAO_PORT_C &&
        (g_hw.gpio_oe[BAO_PORT_C] & (1u << 13)) != 0u &&
        (g_hw.gpio_out[BAO_PORT_C] & (1u << 13)) != 0u) {
        g_hw.rev_e_pin_contention_violations++;
    }

    /* 1. GT911 RST rising edge latches INT strap (0->0x5D, 1->0x14) */
    if (port == BAO_PORT_A) {
        bool rst = (mock_gpio_pin_level(PIN_TOUCH_RST_N) != 0u);
        bool it  = (mock_gpio_pin_level(PIN_TOUCH_INT_N) != 0u);
        if (!g_hw.gt_prev_rst && rst) {
            if (g_hw.gt_force_alt_addr_only) {
                g_hw.gt_latched_addr = it ? BAO_GT911_ADDR_ALT : 0u;
            } else {
                g_hw.gt_latched_addr = it ? BAO_GT911_ADDR_ALT : BAO_GT911_ADDR_DEFAULT;
            }
        }
        g_hw.gt_prev_rst = rst;
    }

    if (port == BAO_PORT_C) {
        /* 2. EPD bit-bang probe snooper */
        mock_epd_bitbang_snoop();

        /* 3. Rev K K5 SD power-cycle counter (PC9 active-HIGH LOW->HIGH turn-on transition) */
        bool sd_on = (mock_gpio_pin_level(PIN_SD_PWR_EN) != 0u);
        if (!g_hw.sd_prev_pwr_on && sd_on) {
            g_hw.sd_pwr_cycles++;
            g_hw.sd_cur_mount_seen++;
        }
        g_hw.sd_prev_pwr_on = sd_on;
    }
}

uint32_t bao_mock_mmio_read32(uint32_t addr) {
    if (bao_addr_is_tamper_forbidden(addr, 4u)) {
        g_hw.tamper_violations++;
        if (addr >= BAO_UDMA_SDIO_BASE && addr <= BAO_UDMA_SDIO_END) {
            g_hw.sdio_access_violations++;
        }
        return 0u;
    }
    /* IOX */
    if (addr >= BAO_IOX_BASE && addr < BAO_IOX_BASE + 0x1000u) {
        uint32_t off = addr - BAO_IOX_BASE;
        if (off < 0x30u) return g_hw.crafsel[off / 4u];
        if (off >= 0x100u && off < 0x120u) return g_hw.intcr[(off - 0x100u) / 4u];
        if (off == 0x120u) return g_hw.intfr;
        if (off >= 0x130u && off < 0x148u) return g_hw.gpio_out[(off - 0x130u) / 4u];
        if (off >= 0x148u && off < 0x160u) return g_hw.gpio_oe[(off - 0x148u) / 4u];
        if (off >= 0x160u && off < 0x178u) return g_hw.gpio_pu[(off - 0x160u) / 4u];
        if (off >= 0x178u && off < 0x190u) {
            uint32_t p = (off - 0x178u) / 4u;
            return (g_hw.gpio_out[p] & g_hw.gpio_oe[p]) | (g_hw.gpio_ext_in[p] & ~g_hw.gpio_oe[p]);
        }
        if (off == 0x200u) return g_hw.biosel;
        if (off >= 0x230u && off < 0x248u) return g_hw.schmitt[(off - 0x230u) / 4u];
        return 0u;
    }
    /* UDMA */
    if (addr == BAO_UDMA_CTRL_CG) return g_hw.udma_cg;
    if (addr >= BAO_UDMA_SPIM1_BASE && addr < BAO_UDMA_SPIM1_BASE + 0x40u) {
        return g_hw.spim1_regs[(addr - BAO_UDMA_SPIM1_BASE) / 4u];
    }
    if (addr >= BAO_UDMA_SPIM2_BASE && addr < BAO_UDMA_SPIM2_BASE + 0x40u) {
        return g_hw.spim2_regs[(addr - BAO_UDMA_SPIM2_BASE) / 4u];
    }
    if (addr >= BAO_UDMA_I2C0_BASE && addr < BAO_UDMA_I2C0_BASE + 0x40u) {
        return g_hw.i2c0_regs[(addr - BAO_UDMA_I2C0_BASE) / 4u];
    }
    if (addr >= BAO_UDMA_UART0_BASE && addr < BAO_UDMA_UART0_BASE + 0x40u) {
        return g_hw.uart0_regs[(addr - BAO_UDMA_UART0_BASE) / 4u];
    }
    /* PWM */
    if (addr == BAO_PWM_CG) return g_hw.pwm_cg;
    if (addr == BAO_PWM1_BASE + BAO_PWM_THRESHOLD) return g_hw.pwm1_threshold;
    /* BIO_BDMA */
    if (addr == BAO_BIO_CTRL) return g_hw.bio_ctrl & 0x0Fu;
    if (addr == BAO_BIO_CONFIG) return g_hw.bio_config;
    if (addr == BAO_BIO_FLEVEL) {
        bio_sim_run_core(0u, 200u);
        bio_sim_run_core(3u, 5000u);
        return (g_hw.bio_fifo[0].count & 0xFu) |
               ((g_hw.bio_fifo[1].count & 0xFu) << 4) |
               ((g_hw.bio_fifo[2].count & 0xFu) << 8) |
               ((g_hw.bio_fifo[3].count & 0xFu) << 12);
    }
    if (addr >= BAO_BIO_RXF(0u) && addr <= BAO_BIO_RXF(3u)) {
        uint32_t f = (addr - BAO_BIO_RXF(0u)) / 4u;
        bio_sim_run_core(0u, 200u);
        bio_sim_run_core(3u, 5000u);
        uint32_t v = 0u;
        (void)fifo_pop(&g_hw.bio_fifo[f], &v);
        return v;
    }
    if (addr == BAO_BIO_EVENT_STATUS) {
        bio_sim_run_core(3u, 5000u);
        return g_hw.bio_event_status;
    }
    if (addr >= BAO_BIO_IMEM0_BASE && addr < BAO_BIO_IMEM0_BASE + 0x4000u) {
        uint32_t c = (addr - BAO_BIO_IMEM0_BASE) / 0x1000u;
        uint32_t w = ((addr - BAO_BIO_IMEM0_BASE) & 0xFFFu) / 4u;
        return g_hw.bio_imem[c][w];
    }
    /* Corigine UDC */
    if (addr >= BAO_UDC_BASE && addr < BAO_UDC_DEV_BASE) {
        g_hw.udc_dummy_reads++;
        return g_hw.udc_phy_regs[((addr - BAO_UDC_BASE) / 4u) & 0x7Fu];
    }
    if (addr == BAO_UDC_DEVCONFIG)   return g_hw.udc_devconfig;
    if (addr == BAO_UDC_EVENTCONFIG) return g_hw.udc_eventconfig;
    if (addr == BAO_UDC_USBCMD)      return g_hw.udc_usbcmd;
    if (addr == BAO_UDC_USBSTS)      return g_hw.udc_usbsts;
    if (addr == BAO_UDC_PORTSC)      return g_hw.udc_portsc;
    if (addr == BAO_UDC_EPENABLE)    return g_hw.udc_epenable;
    if (addr == BAO_UDC_CMDCTRL)     return g_hw.udc_cmdctrl;
    if (addr == BAO_UDC_IMAN)        return g_hw.udc_iman;
    /* CGU / RCU / WDT / KPC / AOBUREG / UART2 / ADC */
    if (addr == BAO_CGU_OSC_CTRL)   return g_hw.cgu_osc_ctrl;
    if (addr == BAO_CGU_PLL_CTRL)   return g_hw.cgu_pll_ctrl;
    if (addr == BAO_CGU_PLL_MN)     return g_hw.cgu_pll_mn;
    if (addr == BAO_CGU_FD_FCLK)    return g_hw.cgu_fd_fclk;
    if (addr == BAO_CGU_FD_ACLK)    return g_hw.cgu_fd_aclk;
    if (addr == BAO_CGU_FD_PCLK)    return g_hw.cgu_fd_pclk;
    if (addr == BAO_CGU_FD_PERCLK)  return g_hw.cgu_fd_perclk;
    if (addr == BAO_CGU_SET)        return g_hw.cgu_set;
    if (addr == BAO_RCU_RST_STAT)   return g_hw.rcu_rst_stat;
    if (addr == BAO_WDT_LOAD)       return g_hw.wdt_load;
    if (addr == BAO_WDT_VALUE)      return g_hw.wdt_load;
    if (addr == BAO_WDT_CONTROL)    return g_hw.wdt_control;
    if (addr == BAO_WDT_LOCKCR)     return g_hw.wdt_unlocked ? 0u : 1u;
    if (addr == BAO_KPC_CTRL)       return g_hw.kpc_ctrl;
    if (addr >= BAO_AOBUREG_BASE && addr < BAO_AOBUREG_BASE + 32u) {
        return g_hw.aobureg[(addr - BAO_AOBUREG_BASE) / 4u];
    }
    if (addr == BAO_UDMA_UART2_BASE + BAO_UART_SETUP) return g_hw.uart2_setup;
    if (addr == BAO_ADC_CR_CFG)     return g_hw.adc_cr_cfg;
    if (addr == BAO_ADC_STATUS)     return g_hw.adc_status;
    if (addr == BAO_ADC_DATA_RAW)   return g_hw.adc_data_raw;
    /* TickTimer */
    if (addr == BAO_TICKTIMER_CONTROL)         return g_hw.ticktimer_control;
    if (addr == BAO_TICKTIMER_TIME0)           return g_hw.now_ms;
    if (addr == BAO_TICKTIMER_EV_PENDING)      return g_hw.ticktimer_ev_pending;
    if (addr == BAO_TICKTIMER_EV_ENABLE)       return g_hw.ticktimer_ev_enable;
    if (addr == BAO_TICKTIMER_CLOCKS_PER_TICK) return g_hw.ticktimer_clks_per_tick;
    /* Stage-A & Runtime Storage RRAM read-only MMIO inspection */
    if (addr >= BAO_RRAM_STAGE_A_BASE && addr <= (BAO_RRAM_STAGE_A_END - 3u)) {
        uint32_t v = 0u;
        memcpy(&v, &g_hw.stage_a_rram[addr - BAO_RRAM_STAGE_A_BASE], 4u);
        return v;
    }
    if (addr >= BAO_RRAM_STORAGE_BASE &&
        addr <= (BAO_RRAM_STORAGE_BASE + sizeof(g_hw.runtime_storage_rram) - 4u)) {
        uint32_t v = 0u;
        memcpy(&v, &g_hw.runtime_storage_rram[addr - BAO_RRAM_STORAGE_BASE], 4u);
        return v;
    }
    /* Public RO UUID slot 0x603E_0000..0x603E_003F */
    if (bao_addr_is_public_uuid(addr, 4u)) {
        return g_hw.public_uuid[(addr - BAO_RRAM_UUID_BASE) / 4u];
    }
    /* AON / RTC / AORAM */
    if (addr == BAO_AON_CLK32K_SEL) return g_hw.aon_clk32k_sel;
    if (addr == BAO_AON_CLK1HZ_FD)  return g_hw.aon_clk1hz_fd;
    if (addr == BAO_PMU_WKUPMASK)   return g_hw.pmu_wkupmask;
    if (addr == BAO_PMU_WKUPSTAT)   return g_hw.pmu_wkupstat;
    if (addr == BAO_RTC_DR)         return g_hw.rtc_dr;
    if (addr >= BAO_AORAM_BASE && addr < BAO_AORAM_BASE + BAO_AORAM_SIZE) {
        return g_hw.aoram[(addr - BAO_AORAM_BASE) / 4u];
    }
    /* IRQARRAY0..19 */
    for (uint32_t i = 0u; i < 20u; ++i) {
        uint32_t b = bao_irqarray_base(i);
        if (addr == b + BAO_IRQARRAY_EV_PENDING) return g_hw.irq_ev_pending[i];
        if (addr == b + BAO_IRQARRAY_EV_ENABLE)  return g_hw.irq_ev_enable[i];
    }
    return 0u;
}

void bao_mock_mmio_write32(uint32_t addr, uint32_t val) {
    if (bao_addr_is_tamper_write_forbidden(addr, 4u)) {
        g_hw.tamper_violations++;
        if (addr >= BAO_UDMA_SDIO_BASE && addr <= BAO_UDMA_SDIO_END) {
            g_hw.sdio_access_violations++;
        }
        return;
    }
    /* IOX */
    if (addr >= BAO_IOX_BASE && addr < BAO_IOX_BASE + 0x1000u) {
        uint32_t off = addr - BAO_IOX_BASE;
        if (off < 0x30u) g_hw.crafsel[off / 4u] = val;
        else if (off >= 0x100u && off < 0x120u) g_hw.intcr[(off - 0x100u) / 4u] = val;
        else if (off == 0x120u) g_hw.intfr &= ~val; /* W1C */
        else if (off >= 0x130u && off < 0x148u) {
            uint32_t p = (off - 0x130u) / 4u;
            g_hw.gpio_out[p] = val & 0xFFFFu;
            mock_check_gpio_side_effects(p);
        } else if (off >= 0x148u && off < 0x160u) {
            uint32_t p = (off - 0x148u) / 4u;
            g_hw.gpio_oe[p] = val & 0xFFFFu;
            mock_check_gpio_side_effects(p);
        } else if (off >= 0x160u && off < 0x178u) g_hw.gpio_pu[(off - 0x160u) / 4u] = val & 0xFFFFu;
        else if (off == 0x200u) g_hw.biosel = val;
        else if (off >= 0x230u && off < 0x248u) g_hw.schmitt[(off - 0x230u) / 4u] = val;
        return;
    }
    /* UDMA */
    if (addr == BAO_UDMA_CTRL_CG) { g_hw.udma_cg = val; return; }
    if (addr >= BAO_UDMA_SPIM1_BASE && addr < BAO_UDMA_SPIM1_BASE + 0x40u) {
        uint32_t idx = (addr - BAO_UDMA_SPIM1_BASE) / 4u;
        g_hw.spim1_regs[idx] = val;
        if (idx == BAO_UDMA_CMD_CFG / 4u && (val & BAO_UDMA_CFG_EN) != 0u) {
            mock_spim1_execute();
        }
        return;
    }
    if (addr >= BAO_UDMA_SPIM2_BASE && addr < BAO_UDMA_SPIM2_BASE + 0x40u) {
        uint32_t idx = (addr - BAO_UDMA_SPIM2_BASE) / 4u;
        g_hw.spim2_regs[idx] = val;
        if (idx == BAO_UDMA_CMD_CFG / 4u && (val & BAO_UDMA_CFG_EN) != 0u) {
            mock_spim2_execute();
        }
        return;
    }
    if (addr >= BAO_UDMA_I2C0_BASE && addr < BAO_UDMA_I2C0_BASE + 0x40u) {
        uint32_t idx = (addr - BAO_UDMA_I2C0_BASE) / 4u;
        g_hw.i2c0_regs[idx] = val;
        if (idx == BAO_UDMA_CMD_CFG / 4u && (val & BAO_UDMA_CFG_EN) != 0u) {
            mock_i2c0_execute();
        }
        return;
    }
    if (addr >= BAO_UDMA_UART0_BASE && addr < BAO_UDMA_UART0_BASE + 0x40u) {
        uint32_t idx = (addr - BAO_UDMA_UART0_BASE) / 4u;
        g_hw.uart0_regs[idx] = val;
        if (idx == BAO_UDMA_TX_CFG / 4u && (val & BAO_UDMA_CFG_EN) != 0u) mock_uart0_tx_execute();
        if (idx == BAO_UDMA_RX_CFG / 4u && (val & BAO_UDMA_CFG_EN) != 0u) mock_uart0_rx_execute();
        return;
    }
    /* PWM */
    if (addr == BAO_PWM_CG) { g_hw.pwm_cg = val; return; }
    if (addr == BAO_PWM1_BASE + BAO_PWM_CMD) {
        g_hw.pwm1_cmd = val;
        if (val & BAO_PWM_CMD_UPDATE) g_hw.pwm1_updates++;
        return;
    }
    if (addr == BAO_PWM1_BASE + BAO_PWM_CONFIG)    { g_hw.pwm1_cfg = val; return; }
    if (addr == BAO_PWM1_BASE + BAO_PWM_THRESHOLD) { g_hw.pwm1_threshold = val; return; }
    if (addr >= BAO_PWM1_BASE + BAO_PWM_TH_CH(0u) && addr <= BAO_PWM1_BASE + BAO_PWM_TH_CH(3u)) {
        g_hw.pwm1_th_ch[(addr - (BAO_PWM1_BASE + BAO_PWM_TH_CH(0u))) / 4u] = val;
        return;
    }
    /* BIO_BDMA */
    if (addr == BAO_BIO_CONFIG) {
        g_hw.bio_config = val & 0x3FFu;
        return;
    }
    if (addr == BAO_BIO_MEM_GUTTER)  { g_hw.bio_mem_gutter  = val; return; }
    if (addr == BAO_BIO_PERI_GUTTER) { g_hw.bio_peri_gutter = val; return; }
    if (addr == BAO_BIO_CTRL) {
        g_hw.bio_ctrl = val & 0x0Fu;
        for (uint32_t c = 0u; c < 4u; ++c) {
            if (val & BAO_BIO_CTRL_RESTART(c)) {
                bio_sim_reset_core(c);
                bio_sim_run_core(c, 32u);
            }
        }
        return;
    }
    if (addr == BAO_BIO_FIFO_CLR) {
        for (uint32_t f = 0u; f < 4u; ++f) {
            if (val & (1u << f)) memset(&g_hw.bio_fifo[f], 0, sizeof(g_hw.bio_fifo[f]));
        }
        return;
    }
    if (addr == BAO_BIO_EVENT_CLR) { g_hw.bio_event_status &= ~val; return; }
    if (addr == BAO_BIO_EVENT_SET) { g_hw.bio_event_status |= (val & 0x00FFFFFFu); return; }
    if (addr >= BAO_BIO_TXF(0u) && addr <= BAO_BIO_TXF(3u)) {
        uint32_t f = (addr - BAO_BIO_TXF(0u)) / 4u;
        fifo_push(&g_hw.bio_fifo[f], val);
        if (f == 0u) bio_sim_run_core(0u, 500u);
        if (f == 3u) bio_sim_run_core(3u, 50000u);
        return;
    }
    if (addr >= BAO_BIO_QDIV(0u) && addr <= BAO_BIO_QDIV(3u)) {
        g_hw.bio_qdiv[(addr - BAO_BIO_QDIV(0u)) / 4u] = val;
        return;
    }
    if (addr >= BAO_BIO_FILTER_BASE(0u) && addr <= BAO_BIO_FILTER_BOUNDS(3u)) {
        uint32_t off = addr - BAO_BIO_FILTER_BASE(0u);
        uint32_t w   = off / 8u;
        if ((off & 4u) == 0u) g_hw.bio_filter_base[w] = val;
        else                  g_hw.bio_filter_bounds[w] = val;
        return;
    }
    if (addr >= BAO_BIO_IMEM0_BASE && addr < BAO_BIO_IMEM0_BASE + 0x4000u) {
        uint32_t c = (addr - BAO_BIO_IMEM0_BASE) / 0x1000u;
        uint32_t w = ((addr - BAO_BIO_IMEM0_BASE) & 0xFFFu) / 4u;
        g_hw.bio_imem[c][w] = val;
        return;
    }
    /* Corigine UDC */
    if (addr >= BAO_UDC_BASE && addr < BAO_UDC_DEV_BASE) {
        g_hw.udc_phy_writes++;
        g_hw.udc_phy_regs[((addr - BAO_UDC_BASE) / 4u) & 0x7Fu] = val;
        return;
    }
    if (addr == BAO_UDC_DEVCONFIG)   { g_hw.udc_devconfig = val; return; }
    if (addr == BAO_UDC_EVENTCONFIG) { g_hw.udc_eventconfig = val; return; }
    if (addr == BAO_UDC_USBCMD) {
        if (val & BAO_UDC_CMD_SOFT_RESET) {
            g_hw.udc_soft_resets++;
            g_hw.udc_usbcmd = val & ~BAO_UDC_CMD_SOFT_RESET;
        } else {
            g_hw.udc_usbcmd = val;
        }
        g_hw.udc_usbsts = (g_hw.udc_usbcmd & BAO_UDC_CMD_RUN_STOP)
                              ? (g_hw.udc_usbsts & ~BAO_UDC_STS_HALTED)
                              : (g_hw.udc_usbsts | BAO_UDC_STS_HALTED);
        return;
    }
    if (addr == BAO_UDC_USBSTS)      { g_hw.udc_usbsts &= ~val; return; }
    if (addr == BAO_UDC_DCBAPLO)     { g_hw.udc_dcbaplo = val; return; }
    if (addr == BAO_UDC_PORTSC)      { g_hw.udc_portsc &= ~(val & BAO_UDC_PORTSC_W1C_MASK); return; }
    if (addr == BAO_UDC_DOORBELL)    { g_hw.udc_doorbell_count++; g_hw.udc_last_doorbell = val; return; }
    if (addr == BAO_UDC_CMDPARA0)    { g_hw.udc_cmdpara0 = val; return; }
    if (addr == BAO_UDC_CMDPARA1)    { g_hw.udc_cmdpara1 = val; return; }
    if (addr == BAO_UDC_CMDCTRL) {
        uint32_t t = (val >> 4) & 0xFu;
        g_hw.udc_last_cmd_type  = t;
        g_hw.udc_last_cmd_para0 = g_hw.udc_cmdpara0;
        if (t == BAO_UDC_CMD_CONFIG_EP) {
            g_hw.udc_epenable |= g_hw.udc_cmdpara0;
        } else if (t == BAO_UDC_CMD_UPD_EP0_MPS) {
            g_hw.udc_upd_ep0_mps_calls++;
        }
        g_hw.udc_cmdctrl = val & ~BAO_UDC_CMDCTRL_ACTIVE;
        return;
    }
    if (addr == BAO_UDC_IMAN) {
        g_hw.udc_iman = (val & BAO_UDC_IMAN_IE) | ((g_hw.udc_iman & ~val) & BAO_UDC_IMAN_IP);
        return;
    }
    if (addr == BAO_UDC_ERSTSZ)   { g_hw.udc_erstsz = val; return; }
    if (addr == BAO_UDC_ERSTBALO) { g_hw.udc_erstbalo = val; return; }
    if (addr == BAO_UDC_ERDPLO)   { g_hw.udc_erdplo = val; return; }
    /* CGU / RCU / WDT / KPC / AOBUREG / ADC */
    if (addr == BAO_CGU_OSC_CTRL) {
        g_hw.cgu_osc_ctrl = val | ((val & BAO_CGU_XOSC_EN) ? BAO_CGU_XOSC_RDY : 0u);
        return;
    }
    if (addr == BAO_CGU_PLL_CTRL) {
        g_hw.cgu_pll_ctrl = val | ((val & BAO_CGU_PLL_EN) ? BAO_CGU_PLL_LOCK : 0u);
        return;
    }
    if (addr == BAO_CGU_PLL_MN)     { g_hw.cgu_pll_mn    = val; return; }
    if (addr == BAO_CGU_FD_FCLK)    { g_hw.cgu_fd_fclk   = val; return; }
    if (addr == BAO_CGU_FD_ACLK)    { g_hw.cgu_fd_aclk   = val; return; }
    if (addr == BAO_CGU_FD_PCLK)    { g_hw.cgu_fd_pclk   = val; return; }
    if (addr == BAO_CGU_FD_PERCLK)  { g_hw.cgu_fd_perclk = val; return; }
    if (addr == BAO_CGU_SET)        { g_hw.cgu_set       = val; return; }
    if (addr == BAO_RCU_RST_STAT)   { g_hw.rcu_rst_stat &= ~val; return; }
    if (addr == BAO_WDT_LOCKCR) {
        g_hw.wdt_unlocked = (val == BAO_WDT_UNLOCK_KEY);
        return;
    }
    if (addr == BAO_WDT_LOAD) {
        if (g_hw.wdt_unlocked) g_hw.wdt_load = val;
        return;
    }
    if (addr == BAO_WDT_CONTROL) {
        if (g_hw.wdt_unlocked) g_hw.wdt_control = val;
        return;
    }
    if (addr == BAO_WDT_INTCLR) {
        if (g_hw.wdt_unlocked) g_hw.wdt_intclr_count++;
        return;
    }
    if (addr == BAO_KPC_CTRL) { g_hw.kpc_ctrl = val; return; }
    if (addr >= BAO_RRAM_STAGE_A_BASE && addr <= BAO_RRAM_STAGE_A_END) {
        /* Unstaged direct MMIO store to RRAM has no effect (RRAM requires 32B RRC staged commit) */
        return;
    }
    if (addr >= BAO_AOBUREG_BASE && addr < BAO_AOBUREG_BASE + 32u) {
        g_hw.aobureg[(addr - BAO_AOBUREG_BASE) / 4u] = val;
        return;
    }
    if (addr == BAO_ADC_CR_CFG) {
        g_hw.adc_cr_cfg = val;
        if ((val & BAO_ADC_CR_START) != 0u) {
            g_hw.adc_sample_count++;
            if (mock_gpio_pin_level(PIN_VBAT_SENSE_EN_N) == 0u) {
                g_hw.adc_pc5_low_samples++;
            }
            g_hw.adc_status = BAO_ADC_STATUS_EOC;
        }
        return;
    }
    /* TickTimer */
    if (addr == BAO_TICKTIMER_CONTROL)         { g_hw.ticktimer_control = val; return; }
    if (addr == BAO_TICKTIMER_EV_PENDING)      { g_hw.ticktimer_ev_pending &= ~val; return; }
    if (addr == BAO_TICKTIMER_EV_ENABLE)       { g_hw.ticktimer_ev_enable = val; return; }
    if (addr == BAO_TICKTIMER_CLOCKS_PER_TICK) { g_hw.ticktimer_clks_per_tick = val; return; }
    /* AON / PMU / RTC / AORAM */
    if (addr == BAO_AON_CLK32K_SEL) { g_hw.aon_clk32k_sel = val; return; }
    if (addr == BAO_AON_CLK1HZ_FD)  { g_hw.aon_clk1hz_fd  = val; return; }
    if (addr == BAO_PMU_WKUPMASK)   { g_hw.pmu_wkupmask   = val; return; }
    if (addr == BAO_PMU_CRPD)       { g_hw.pmu_crpd       = val; return; }
    if (addr == BAO_PMU_PDAR)       { g_hw.pmu_pdar       = val; return; }
    if (addr == BAO_RTC_LR)         { g_hw.rtc_lr = val; g_hw.rtc_dr = val; return; }
    if (addr == BAO_RTC_MR)         { g_hw.rtc_mr = val; return; }
    if (addr == BAO_RTC_CR)         { g_hw.rtc_cr = val; return; }
    if (addr == BAO_RTC_IMSC)       { g_hw.rtc_imsc = val; return; }
    if (addr >= BAO_AORAM_BASE && addr < BAO_AORAM_BASE + BAO_AORAM_SIZE) {
        if (addr == BAO_AORAM_ERRATUM_WORD0 || addr == BAO_AORAM_ERRATUM_WORD1) {
            g_hw.aoram_erratum_violations++;
        }
        g_hw.aoram[(addr - BAO_AORAM_BASE) / 4u] = val;
        return;
    }
    /* IRQARRAY0..19 */
    for (uint32_t i = 0u; i < 20u; ++i) {
        uint32_t b = bao_irqarray_base(i);
        if (addr == b + BAO_IRQARRAY_EV_PENDING) { g_hw.irq_ev_pending[i] &= ~val; return; }
        if (addr == b + BAO_IRQARRAY_EV_ENABLE)  { g_hw.irq_ev_enable[i] = val; return; }
    }
}

/* =========================================================================
 * 5. Test Cases (Every Driver Module & Silicon Guard Verified!)
 * ========================================================================= */

static int g_tests_passed = 0;
static int g_tests_failed = 0;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "  [FAIL] %s (line %d)\n", (msg), __LINE__); \
        g_tests_failed++; \
        return; \
    } \
} while (0)

static void hw_reset_all(void) {
    memset(&g_hw, 0, sizeof(g_hw));
    for (int p = 0; p < 6; ++p) g_hw.gpio_pu[p] = 0xFFFFu; /* Reset default */
    g_hw.bio_config = BAO_BIO_CFG_DISABLE_FILTER_MEM; /* Worst-case POR/boot1 dirty state! */
    g_hw.udc_usbsts     = BAO_UDC_STS_HALTED;
    g_hw.sd_prev_pwr_on = false;
    g_hw.wifi_prev_cs   = true;
    /* PC5 VBAT_SENSE_EN_N is active-LOW OFF (external pull-up) */
    g_hw.gpio_out[BAO_PORT_C] |= (1u << 5);
    mock_set_ext_pin(PIN_VBAT_SENSE_EN_N, true);
    /* Rev F REV2-C04: External R_PROG_PU = 100 kOhm pulls USB_SE0_PROG_N (PC13) HIGH when Hi-Z */
    mock_set_ext_pin(PIN_USB_SE0_PROG_N, true);
    /* Open-drain active-LOW alert/wake lines default idle HIGH via external pull-ups; PA6 spare/NC LOW */
    mock_set_ext_pin(PIN_AO_WAKE_N,          true);
    mock_set_ext_pin(PIN_USB_VBUS_WAKE_N,    true);
    mock_set_ext_pin(PIN_CHG_STAT1_N,        true);
    mock_set_ext_pin(PIN_CHG_STAT2_N,        true);
    mock_set_ext_pin(PIN_PA6_SPARE_NC,       false);
    mock_set_ext_pin(PIN_CW_ALRT_N,          true);
    /* Rev K K5: All 4x TI TPS22919DCKR ON pins (PA2/PC9/PB0/PB15) have 1.0 kOhm POR pulldowns
     * (R_PERIPH_EN_PD, R_SD_EN_PD, R_TOUCH_EN_PD, R_WIFI_EN_PD) holding <=0.198 V < 0.35 V V_IL at POR! */
    mock_set_ext_pin(PIN_PERIPH_PWR_EN, false);
    mock_set_ext_pin(PIN_SD_PWR_EN,     false);
    mock_set_ext_pin(PIN_TOUCH_PWR_EN,  false);
    mock_set_ext_pin(PIN_WIFI_PWR_EN,   false);
    g_hw.public_uuid[0] = 0xBA01000Eu;
    g_hw.public_uuid[1] = 0x58345045u;
    /* Populate simulated Stage-A SignatureInFlash at 0x6006_0000 (`pubkey_ptr = LOADER_START`) */
    {
        bao_sig_in_flash_t stage_a_hdr;
        memset(&stage_a_hdr, 0, sizeof(stage_a_hdr));
        stage_a_hdr.jal_instruction      = BAO_SIG_JAL_OVER_SIGBLOCK;
        stage_a_hdr.sealed.version       = BAO_SIG_VERSION;
        stage_a_hdr.sealed.magic[0]      = BAO_SIG_MAGIC_0;
        stage_a_hdr.sealed.magic[1]      = BAO_SIG_MAGIC_1;
        stage_a_hdr.sealed.signed_len    = (uint32_t)(sizeof(g_hw.stage_a_rram) - BAO_SIG_UNSIGNED_LEN);
        stage_a_hdr.sealed.function_code = (uint32_t)BAO_FUNC_LOADER;
        stage_a_hdr.sealed.anti_rollback = 1u;
        memcpy(stage_a_hdr.sealed.pubkeys[0].pk, BAO_BOOT0_OTP_ROOT_PUBKEY, BAO_ED25519_PUBKEY_LEN);
        memcpy(stage_a_hdr.sealed.pubkeys[0].tag, "x4p1", 4u);
        memcpy(g_hw.stage_a_rram, &stage_a_hdr, sizeof(stage_a_hdr));
    }
    for (uint32_t c = 0u; c < 4u; ++c) bio_sim_reset_core(c);
}

static bool epd_log_has_cmd(uint8_t cmd, int *out_idx) {
    for (uint32_t i = 0u; i < g_hw.epd_log_count; ++i) {
        if (g_hw.epd_log[i].cmd == cmd) {
            if (out_idx) *out_idx = (int)i;
            return true;
        }
    }
    return false;
}

static void test_01_tamper_and_dma_guards(void) {
    hw_reset_all();
    /* Safe IFRAM0 & IFRAM1 */
    CHECK(bao_addr_is_safe_dma(0x50000000u, 4096u), "IFRAM0 start safe");
    CHECK(bao_addr_is_safe_dma(0x5001E000u, 4096u), "IFRAM0 last usable page safe");
    CHECK(bao_addr_is_safe_dma(0x50020000u, 20480u), "IFRAM1 20KiB UDC safe");

    /* Reject boot1 reserved top 4 KiB of IFRAM0 */
    CHECK(!bao_addr_is_safe_dma(0x5001F000u, 4u), "Reject boot1 IFRAM0 0x5001F000");
    CHECK(!bao_addr_is_safe_dma(0x5001EFC0u, 128u), "Reject crossing into boot1 IFRAM0");

    /* Reject Main SRAM for UDMA/UDC */
    CHECK(!bao_addr_is_safe_dma(0x61000000u, 512u), "Reject Main SRAM for UDMA");

    /* Reject board-bricking tamper regions, while allowing RO public UUID 0x603E_0000..0x603E_003F! */
    CHECK(bao_addr_is_tamper_forbidden(0x40000000u, 4u), "Flag RRC 0x40000000");
    CHECK(bao_addr_is_tamper_forbidden(0x40044000u, 4u), "Flag EVC 0x40044000");
    CHECK(bao_addr_is_tamper_forbidden(0x5010D000u, 4u), "Flag broken SDIO 0x5010D000");
    CHECK(bao_addr_is_tamper_forbidden(0x60000000u, 4u), "Flag boot0 RRAM");
    CHECK(bao_addr_is_tamper_forbidden(0x60020000u, 4u), "Flag boot1 RRAM");
    CHECK(bao_addr_is_tamper_forbidden(0x603DB000u, 4u), "Flag security RRAM one-way counter");
    CHECK(!bao_addr_is_tamper_forbidden(BAO_RRAM_UUID_BASE, 64u), "R3-MED-04: Allow RO public UUID read");
    CHECK(bao_addr_is_tamper_write_forbidden(BAO_RRAM_UUID_BASE, 4u), "R3-MED-04: Forbid UUID write");
    CHECK(bao_addr_is_tamper_forbidden(BAO_RRAM_UUID_END + 1u, 4u), "Forbid past UUID window");
    CHECK(bao_mmio_read32(BAO_RRAM_UUID_BASE) == 0xBA01000Eu && g_hw.tamper_violations == 0u,
          "Public UUID word 0 reads cleanly with 0 tamper violations");
    CHECK(!bao_addr_is_safe_bio_dma(0x60060000u, 64u, true),  "Reject BIO DMA write to RRAM");
    CHECK(bao_addr_is_safe_bio_dma(0x60060000u, 64u, false),  "Allow BIO DMA read from user RRAM");
    CHECK(!bao_addr_is_safe_bio_dma(0x61000002u, 64u, true),  "Reject unaligned BIO DMA");

    /* Verify non-contiguous IRQARRAY addresses & reversed INTFR */
    CHECK(bao_irqarray_base(1u)  == 0xE0005000u, "IRQ_ARRAY1 USB UDC base");
    CHECK(bao_irqarray_base(2u)  == 0xE0010000u, "IRQ_ARRAY2 non-contiguous base");
    CHECK(bao_irqarray_base(10u) == 0xE0006000u, "IRQ_ARRAY10 IOX base");
    CHECK(bao_irqarray_base(12u) == 0xE0008000u, "IRQ_ARRAY12 I2C ERR base");
    CHECK(BAO_INTFR_BIT(0u) == 0x80u && BAO_INTFR_BIT(7u) == 0x01u, "Reversed INTFR bit order");
    CHECK(bao_pin_to_intsel(PIN_EPD_BUSY) == 39u, "PC15 intsel == 39");
    CHECK(bao_pin_to_intsel(PIN_BTN_PWR_SENSE_N) == 78u, "PF6 intsel == 78");

    /* Verify exact 47 WLCSP-71 Rev E standalone GPIO balls are 100% distinct */
    const bao_pin_t all47[BAO_WLCSP71_GPIO_BALL_COUNT] = {
        PIN_BAO_EPD_SCLK, PIN_BAO_EPD_MOSI, PIN_BAO_EPD_MISO, PIN_BAO_EPD_CS_N,
        PIN_BAO_EPD_DC_N, PIN_VBAT_SENSE_EN_N, PIN_BUCK0V86_SLEEP_EN, PIN_SD_MOSI,
        PIN_SD_MISO, PIN_SD_PWR_EN_N, PIN_SD_CD_N, PIN_SD_CLK,
        PIN_SD_CS_N, PIN_USB_SE0_PROG_N, PIN_BAO_EPD_RST_N, PIN_EPD_BUSY,
        PIN_TOUCH_PWR_EN_N, PIN_BAO_FL_COOL_PWM, PIN_BAO_FL_WARM_PWM, PIN_FL_BOOST_EN,
        PIN_WIFI_SPI_CLK, PIN_WIFI_SPI_MOSI, PIN_WIFI_SPI_MISO, PIN_WIFI_SPI_CS_N,
        PIN_WIFI_HANDSHAKE, PIN_WIFI_DATA_READY, PIN_WIFI_CHIP_PU, PIN_I2C0_SCL,
        PIN_I2C0_SDA, PIN_DBG_UART2_RX, PIN_DBG_UART2_TX, PIN_WIFI_PWR_EN,
        PIN_TOUCH_RST_N, PIN_TOUCH_INT_N, PIN_PERIPH_RAIL_LATCH, PIN_ESP_UART_RX,
        PIN_ESP_UART_TX, PIN_CHG_STAT2_N, PIN_PA6_SPARE_NC, PIN_VBAT_DIV_ADC,
        PIN_AO_WAKE_N, PIN_USB_VBUS_WAKE_N, PIN_BTN_UP_LEFT_N, PIN_BTN_DN_RIGHT_N,
        PIN_CHG_STAT1_N, PIN_CW_ALRT_N, PIN_BTN_PWR_SENSE_N
    };
    for (uint32_t i = 0u; i < BAO_WLCSP71_GPIO_BALL_COUNT; ++i) {
        for (uint32_t j = i + 1u; j < BAO_WLCSP71_GPIO_BALL_COUNT; ++j) {
            CHECK(!(all47[i].port == all47[j].port && all47[i].pin == all47[j].pin),
                  "47 WLCSP-71 Rev E GPIO balls must be 100% distinct");
        }
    }

    /* R3-CRIT-04 + R3-R2-CRIT-01 + REV2-C04 Hardware Contention Guards */
    bao_gpio_set_dir(PIN_CHG_STAT2_N, true);
    bao_gpio_set_dir(PIN_RTC_INT_N,   true);
    bao_gpio_set_dir(PIN_CHG_STAT1_N, true);
    bao_gpio_set_dir(PIN_CW_ALRT_N,   true);
    bao_gpio_set_dir(PIN_PC6_SPARE_NC, true);
    bao_gpio_write(PIN_PC6_SPARE_NC, true);
    bao_gpio_set_dir(PIN_USB_SE0_PROG_N, true);
    bao_gpio_write(PIN_USB_SE0_PROG_N, true); /* Must release to Hi-Z INPUT, never push-pull HIGH! */
    CHECK((g_hw.gpio_oe[BAO_PORT_C] & (1u << 6)) == 0u &&
          (g_hw.gpio_oe[BAO_PORT_C] & (1u << 13)) == 0u &&
          (g_hw.gpio_out[BAO_PORT_C] & (1u << 13)) == 0u,
          "Rev F guards block PC6 output and PC13 push-pull HIGH");
    CHECK(g_hw.rev_e_pin_contention_violations == 0u,
          "Rev E/F guards block push-pull drive on PA5/PA6/PF4/PF5/PC6 & PC13-HIGH");

    g_tests_passed++;
    printf("  [PASS] test_01_tamper_and_dma_guards\n");
}


#include "test_bao_x4p_drivers_part2.inc"
#include "test_bao_x4p_drivers_part3.inc"
#include "test_bao_x4p_drivers_part4.inc"
