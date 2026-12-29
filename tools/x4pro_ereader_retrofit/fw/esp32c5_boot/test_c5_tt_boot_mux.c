/*
 * test_c5_tt_boot_mux.c — Cycle-Accurate ASan + UBSan Host Verification Suite (18/18 Suites!)
 *                         for ESP32-C5HF4 TTInk-X4P & BaoInk-X4P Rev K Companion Firmware
 *
 * Verifies TTInk-X4P & BaoInk-X4P Rev K (S2 + K1..K6):
 *   1. Exact Rev K ESP32-C5HF4 QFN-48 pin map:
 *        GPIO0=C5_XTAL_32K_P (RX8130CE.FOUT / Y_C5_32K), GPIO1=SD_BUS_SEL_C5,
 *        GPIO6=C5_TT_SEL_INC, GPIO7=C5_UART0_CTS (<- TT_UART_RTS_N uo_out[6]),
 *        GPIO8/9=LEDC Cool/Warm PWM, GPIO10=C5_SD_CS_N, GPIO11/12=UART0 TX/RX (1.000 Mbps),
 *        GPIO15=C5_WAKE_TT_N (WPU=1, active-LOW -> PCAL6416A P1_7 -> INT# -> SN74LVC1G74 CLR#),
 *        GPIO23=C5_TT_SEL_RST (NO WPU!), GPIO24=C5_TT_LATCH_CLK,
 *        GPIO25=C5_SD_CLK_ENA_D, GPIO26=C5_SD_MOSI_RST_D, GPIO27=C5_SD_MISO, GPIO28=C5_BOOT_N
 *        (ZERO touches to GPIO2..5 JTAG or NC GPIO16..22!).
 *   2. Single-master I2C0 on Board 2 (TTIHP27a sole master of PCAL6416A 0x20, RX8130CE 0x32,
 *      GT911 0x5D, CW2017 0x63 — ZERO ESP32-C5 I2C0 contention!).
 *   3. Hardware UART0 CTS# (GPIO7) byte-level flow-control stall/resume & bounded timeout.
 *   4. C5_WAKE_TT_N (GPIO15) active-LOW wake pulse -> PCAL6416A latch -> 1G74 CLR# -> Y_TT 48 MHz,
 *      plus official ESP32-C5 LP_CLKRST (0x600B0400) 32.768 kHz OSC_SLOW_CLK / XTAL32K_CLK setup.
 *   5. Strict non-overlapping GPIO25/26 U_TTLATCH (SD_BUS_SEL_C5==0) vs SD SPI (SD_BUS_SEL_C5==1).
 *   6. Dedicated 1.75 MiB PSRAM Book Arena (0x00440000..0x00600000 <= SocHarvard 2 MiB isPsram).
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "c5_tt_boot_mux.h"

/* =========================================================================
 * 1. Cycle-Accurate TTInk-X4P Rev K Hardware Behavioral Model
 * ========================================================================= */

typedef struct {
    /* Clocks (exact 48 MHz TTIHP27a cycle counter) */
    uint64_t cyc_48m;
    uint32_t now_ms;
    uint32_t us_sub_accum;
    uint32_t uart_baud_configured;

    /* ESP32-C5HF4 GPIO output/dir/input state */
    uint32_t gpio_out;
    uint32_t gpio_oe;
    uint32_t gpio_ext_in;
    uint32_t jtag_or_flash_pin_violations; /* Must stay 0! */
    uint32_t i2c0_c5_bus_touches;          /* Must stay 0 on Rev K Board 2! */
    bool     prev_latch_clk;
    bool     prev_sel_inc;
    bool     prev_tt_sel_rst_n;
    bool     prev_wake_tt_n;
    bool     prev_sd_clk;

    /* Always-on SN74LVC74ABQAR dual D-FF (U_TTLATCH: 1D=GPIO25, 2D=GPIO26, CLK=GPIO24, CLR#=SYS_RST_N) */
    bool     latch_rst_n_q;
    bool     latch_ctrl_ena_q;
    uint64_t ena_rose_at_cyc_48m;
    bool     waiting_post_ena_rst_release;
    uint64_t measured_post_ena_hold_48m;
    uint32_t s4_vuln1_hw_violations;
    uint32_t latch_clk_while_sd_sel_violations;
    uint32_t spurious_latch_edges_during_off;

    /* Non-overlapping SD_BUS_SEL_C5 (GPIO1) & C5 SD SPI monitor */
    bool     sd_mux_owned_by_c5;
    uint8_t  sd_slave_tx_pattern;
    uint8_t  sd_slave_rx_last;
    uint32_t sd_c5_clk_edges;

    /* Rev K K1/K2/K6: PCAL6416A P1_7 input latch + INT# (TT_WAKE_INT_N) + SN74LVC1G74 Y_TT gate */
    bool     tt_y_oe_48m_running;
    bool     pcal_p1_7_latched_low;
    bool     pcal_int_n_low;
    uint32_t pcal_wake_events;
    uint64_t wake_low_start_cyc_48m;
    uint64_t last_wake_low_hold_cyc_48m;

    /* Tiny Tapeout QFN-64 Shuttle Mux Counter (GPIO6=SEL_INC, GPIO23=Q_SEL_RST) */
    bool     mux_reset_seen;
    uint32_t mux_counter;
    uint32_t mux_inc_edges_total;

    /* TTIHP27a Byte-Streaming UART0 (w/ uo_out[6] TT_UART_RTS_N -> GPIO7 CTS#) & SPI Responder */
    bool     tt_running;
    bool     tt_suppress_boot_ready;
    bool     tt_suppress_boot_ready_once;
    uint32_t tt_suppress_boot_ready_count;
    uint8_t  tt_rx_stream_buf[C5_BRIDGE_MAX_FRAME_BYTES];
    size_t   tt_rx_stream_pos;
    uint8_t  uart0_rx_fifo[128];
    uint32_t uart0_rx_head;
    uint32_t uart0_rx_tail;
    uint32_t uart0_rx_count;
    uint8_t  spi_rsp_buf[16];
    uint32_t spi_rsp_len;
    uint32_t tt_frames_rx;
    uint32_t tt_crc_errors_rx;
    uint32_t tt_inject_nak_once_cmd;
    bool     tt_corrupt_next_tx_crc;
    bool     tt_drop_next_ack_once;
    bool     tt_has_last_acked;
    uint8_t  tt_last_acked_cmd;
    uint8_t  tt_last_acked_seq;
    uint32_t tt_dup_seq_deduped;
    uint32_t uart0_tx_wire_bytes;
    bool     tt_prepare_off_seen;

    /* Hardware CTS# (GPIO7 <- TT_UART_RTS_N) flow-control simulation & overrun detector */
    bool     cts_high_active;
    uint32_t cts_auto_release_us;
    bool     cts_inject_mid_burst;
    uint32_t cts_stall_hold_us;
    uint32_t tx_bytes_while_cts_high; /* Must stay 0 (zero FIFO overruns)! */

    /* TTIHP27a PCAL6416A (0x20) Port-0 state driven by TTIHP27a (sole I2C0 master!) + C5 LEDC PWM */
    bool     pcal_fl_boost_en;      /* PCAL6416A P0_7 */
    bool     pcal_fl_mux_c5;        /* PCAL6416A P0_6 */
    bool     pcal_wifi_pwr_en;      /* PCAL6416A P0_3 -> U_WIFI_SW TPS22919DCKR */
    uint8_t  tt_fl_cool_pct;
    uint8_t  tt_fl_warm_pct;
    uint8_t  tt_fl_c5_mux_flag;
    uint32_t tt_fl_dual_cmds_rx;
    uint16_t ledc_duty10[2];
    uint8_t  ledc_gpio_pin[2];
    uint32_t ledc_freq_hz[2];
    uint32_t ledc_updates;
    bool     c5_vdd_wifi_on;
    uint32_t c5_rail_ua;

    /* Reassembled book stream inside TTIHP27a PSRAM Book Arena */
    uint32_t book_id;
    uint32_t book_expected_len;
    uint16_t book_expected_chunks;
    uint16_t book_chunks_rx;
    uint8_t  book_buf[4096];
    uint32_t book_bytes_rx;
    bool     book_committed;
    uint16_t book_commit_crc16;

    /* Wi-Fi 6 / BLE 5 Radio Mock */
    bool     wifi_connected;
    uint8_t  wifi_band;
    char     wifi_ssid[32];
    bool     ble_advertising;
    char     ble_name[32];

    /* USB-Serial/JTAG Console Log */
    char     console_log[512];
    size_t   console_len;
} mock_board_t;

static void uart0_push_rx(mock_board_t *b, uint8_t byte) {
    if (b->uart0_rx_count < sizeof(b->uart0_rx_fifo)) {
        b->uart0_rx_fifo[b->uart0_rx_tail] = byte;
        b->uart0_rx_tail = (b->uart0_rx_tail + 1u) % sizeof(b->uart0_rx_fifo);
        b->uart0_rx_count++;
    }
}

static bool uart0_pop_rx(mock_board_t *b, uint8_t *out) {
    if (b->uart0_rx_count == 0u) {
        return false;
    }
    *out = b->uart0_rx_fifo[b->uart0_rx_head];
    b->uart0_rx_head = (b->uart0_rx_head + 1u) % sizeof(b->uart0_rx_fifo);
    b->uart0_rx_count--;
    return true;
}

static void board_set_cts(mock_board_t *b, bool cts_high, uint32_t release_after_us) {
    b->cts_high_active     = cts_high;
    b->cts_auto_release_us = release_after_us;
    if (cts_high) {
        b->gpio_ext_in |= (1u << C5_GPIO_UART0_CTS);
    } else {
        b->gpio_ext_in &= ~(1u << C5_GPIO_UART0_CTS);
    }
}

static void board_reset(mock_board_t *b) {
    memset(b, 0, sizeof(*b));
    /* Shared SYS_RST_N RC on SN74LVC74ABQAR 1CLR#/2CLR# -> (ENA=0, RST_N=0) & 1G74 CLR# -> TT_Y_OE=1 */
    b->latch_ctrl_ena_q    = false;
    b->latch_rst_n_q       = false;
    b->tt_y_oe_48m_running = true;
    b->prev_tt_sel_rst_n   = true;
    b->prev_wake_tt_n      = true;
    b->sd_slave_tx_pattern = 0xA5u;
    /* GPIO7 (C5_UART0_CTS) = 0 (TT_UART_RTS_N ready), GPIO15 (C5_WAKE_TT_N) WPU=1, GPIO27 (SD_MISO)=1 */
    b->gpio_ext_in         = (1u << C5_GPIO_WAKE_TT_N) | (1u << C5_GPIO_SD_MISO);
    b->pcal_wifi_pwr_en    = true;
    b->c5_vdd_wifi_on      = true;
    b->c5_rail_ua          = 45000u;
}

static bool pin_level(const mock_board_t *b, uint8_t pin) {
    uint32_t mask = 1u << pin;
    if ((b->gpio_oe & mask) != 0u) {
        return (b->gpio_out & mask) != 0u;
    }
    return (b->gpio_ext_in & mask) != 0u;
}

/* Process an incoming framed command on TTIHP27a (sole I2C0 master of PCAL6416A 0x20!) */
static void tt_process_frame(mock_board_t *b, const uint8_t *frame, size_t len, bool via_spi) {
    if (len < C5_BRIDGE_HDR_LEN + C5_BRIDGE_CRC_LEN) {
        return;
    }
    if (frame[0] != C5_BRIDGE_MAGIC_0 || frame[1] != C5_BRIDGE_MAGIC_1) {
        return;
    }
    uint8_t  cmd = frame[2];
    uint8_t  seq = frame[3];
    uint16_t plen = (uint16_t)((uint16_t)frame[4] | ((uint16_t)frame[5] << 8));
    if ((size_t)plen + C5_BRIDGE_HDR_LEN + C5_BRIDGE_CRC_LEN != len) {
        return;
    }
    uint16_t rx_crc   = (uint16_t)((uint16_t)frame[C5_BRIDGE_HDR_LEN + plen] |
                                   ((uint16_t)frame[C5_BRIDGE_HDR_LEN + plen + 1u] << 8));
    uint16_t calc_crc = c5_crc16_hdlc(frame, C5_BRIDGE_HDR_LEN + plen);

    b->tt_frames_rx++;
    uint8_t rsp_code = C5_RSP_ACK;
    if (rx_crc != calc_crc) {
        b->tt_crc_errors_rx++;
        rsp_code = C5_RSP_NAK;
    } else if (b->tt_inject_nak_once_cmd == cmd) {
        b->tt_inject_nak_once_cmd = 0u;
        rsp_code = C5_RSP_NAK;
    } else if (b->tt_has_last_acked &&
               b->tt_last_acked_cmd == cmd &&
               b->tt_last_acked_seq == seq) {
        b->tt_dup_seq_deduped++;
        rsp_code = C5_RSP_ACK;
    } else {
        const uint8_t *pl = &frame[C5_BRIDGE_HDR_LEN];
        if (cmd == C5_CMD_BOOK_BEGIN && plen == 10u) {
            b->book_id              = (uint32_t)pl[0] | ((uint32_t)pl[1] << 8) |
                                      ((uint32_t)pl[2] << 16) | ((uint32_t)pl[3] << 24);
            b->book_expected_len    = (uint32_t)pl[4] | ((uint32_t)pl[5] << 8) |
                                      ((uint32_t)pl[6] << 16) | ((uint32_t)pl[7] << 24);
            b->book_expected_chunks = (uint16_t)((uint16_t)pl[8] | ((uint16_t)pl[9] << 8));
            b->book_chunks_rx       = 0u;
            b->book_bytes_rx        = 0u;
            b->book_committed       = false;
            memset(b->book_buf, 0, sizeof(b->book_buf));
        } else if (cmd == C5_CMD_BOOK_CHUNK && plen > 6u) {
            uint32_t off = (uint32_t)pl[2] | ((uint32_t)pl[3] << 8) |
                           ((uint32_t)pl[4] << 16) | ((uint32_t)pl[5] << 24);
            uint32_t n   = (uint32_t)(plen - 6u);
            uint32_t cap = b->book_expected_len;
            if (n == 0u || n > C5_BRIDGE_MAX_CHUNK_BYTES || cap > C5_TT_PSRAM_BOOK_ARENA_SIZE ||
                n > C5_TT_PSRAM_BOOK_ARENA_SIZE || off > (C5_TT_PSRAM_BOOK_ARENA_SIZE - n) ||
                n > cap || off > (cap - n) || (off + n) > sizeof(b->book_buf)) {
                rsp_code = C5_RSP_NAK;
            } else {
                memcpy(&b->book_buf[off], &pl[6], n);
                b->book_bytes_rx += n;
                b->book_chunks_rx++;
            }
        } else if (cmd == C5_CMD_SET_FL_DUAL && plen >= 2u) {
            if (pl[0] <= 100u && pl[1] <= 100u) {
                b->tt_fl_cool_pct    = pl[0];
                b->tt_fl_warm_pct    = pl[1];
                b->tt_fl_c5_mux_flag = (plen >= 3u) ? pl[2] : (pl[1] > 0u ? 1u : 0u);
                /* TTIHP27a updates PCAL6416A (0x20) P0_7 FL_BOOST_EN & P0_6 FL_MUX_SEL over I2C0! */
                b->pcal_fl_boost_en  = (pl[0] > 0u) || (pl[1] > 0u && b->tt_fl_c5_mux_flag != 0u);
                b->pcal_fl_mux_c5    = (b->tt_fl_c5_mux_flag != 0u) && (pl[1] > 0u);
                b->tt_fl_dual_cmds_rx++;
            } else {
                rsp_code = C5_RSP_NAK;
            }
        } else if (cmd == C5_CMD_BOOK_COMMIT && plen == 8u) {
            uint16_t exp_crc = (uint16_t)((uint16_t)pl[6] | ((uint16_t)pl[7] << 8));
            uint16_t got_crc = c5_crc16_hdlc(b->book_buf, b->book_expected_len);
            if (got_crc == exp_crc && b->book_chunks_rx == b->book_expected_chunks) {
                b->book_committed    = true;
                b->book_commit_crc16 = got_crc;
            } else {
                rsp_code = C5_RSP_NAK;
            }
        } else if (cmd == C5_CMD_PREPARE_C5_OFF) {
            /* TTIHP27a reclaims FL_MUX_SEL=0 (P0_6=0) & cuts WIFI_PWR_EN=0 (P0_3=0 -> TPS22919 OFF!) */
            b->tt_prepare_off_seen = true;
            b->pcal_fl_mux_c5      = false;
            b->pcal_wifi_pwr_en    = false;
            b->c5_vdd_wifi_on      = false;
            b->c5_rail_ua          = 0u;
        }
        if (rsp_code == C5_RSP_ACK) {
            b->tt_has_last_acked = true;
            b->tt_last_acked_cmd = cmd;
            b->tt_last_acked_seq = seq;
        }
    }

    if (rsp_code == C5_RSP_ACK && b->tt_drop_next_ack_once) {
        b->tt_drop_next_ack_once = false;
        return;
    }

    uint8_t rsp[5] = { C5_BRIDGE_MAGIC_0, C5_BRIDGE_MAGIC_1, rsp_code, cmd, seq };
    if (via_spi) {
        memcpy(b->spi_rsp_buf, rsp, sizeof(rsp));
        b->spi_rsp_len = sizeof(rsp);
    } else {
        for (size_t i = 0u; i < sizeof(rsp); ++i) {
            uart0_push_rx(b, rsp[i]);
        }
    }
}

/* =========================================================================
 * 2. Mock HAL Callbacks (Rev K Pin Map + JTAG/Flash/CTS/U_TTLATCH Monitors)
 * ========================================================================= */

static void check_reserved_pin(mock_board_t *b, uint8_t pin) {
    if ((pin >= 2u && pin <= 5u) || (pin >= 16u && pin <= 22u)) {
        b->jtag_or_flash_pin_violations++;
    }
}

static void mock_gpio_config(void *user, uint8_t pin, bool is_output, bool open_drain) {
    mock_board_t *b = (mock_board_t *)user;
    (void)open_drain;
    check_reserved_pin(b, pin);
    if (is_output) b->gpio_oe |=  (1u << pin);
    else           b->gpio_oe &= ~(1u << pin);
    b->sd_mux_owned_by_c5 = pin_level(b, C5_GPIO_SD_BUS_SEL) &&
                            ((b->gpio_oe & (1u << C5_GPIO_SD_BUS_SEL)) != 0u);
}

static void mock_gpio_write(void *user, uint8_t pin, bool high) {
    mock_board_t *b = (mock_board_t *)user;
    check_reserved_pin(b, pin);
    if (high) b->gpio_out |=  (1u << pin);
    else      b->gpio_out &= ~(1u << pin);

    /* Monitor SD_BUS_SEL_C5 on GPIO1 (Pin 10) */
    if (pin == C5_GPIO_SD_BUS_SEL) {
        b->sd_mux_owned_by_c5 = high;
    }

    /* Monitor C5_WAKE_TT_N on GPIO15 -> U_WIFI_LVL Ch4 -> PCAL6416A P1_7 latched IRQ -> 1G74 CLR#! */
    if (pin == C5_GPIO_WAKE_TT_N) {
        if (b->prev_wake_tt_n && !high) {
            b->wake_low_start_cyc_48m = b->cyc_48m;
            b->pcal_p1_7_latched_low  = true;
            b->pcal_int_n_low         = true;
            b->tt_y_oe_48m_running    = true; /* SN74LVC1G74 async CLR#=0 restarts Y_TT 48 MHz! */
            b->pcal_wake_events++;
        } else if (!b->prev_wake_tt_n && high) {
            b->last_wake_low_hold_cyc_48m = b->cyc_48m - b->wake_low_start_cyc_48m;
        }
        b->prev_wake_tt_n = high;
    }

    /* Monitor Q_SEL_RST NFET inverter on GPIO23: GPIO23=1 -> TT_SEL_RST_N=0 (active reset!) */
    if (pin == C5_GPIO_TT_SEL_RST) {
        bool tt_sel_rst_n = !high;
        if (!tt_sel_rst_n) {
            b->mux_counter    = 0u;
            b->mux_reset_seen = true;
        }
        b->prev_tt_sel_rst_n = tt_sel_rst_n;
    }

    /* Monitor C5_TT_SEL_INC rising edges on GPIO6 (Pin 15 -> U_TT.2) */
    if (pin == C5_GPIO_TT_SEL_INC) {
        if (!b->prev_sel_inc && high && b->prev_tt_sel_rst_n) {
            b->mux_counter++;
            b->mux_inc_edges_total++;
        }
        b->prev_sel_inc = high;
    }

    /* Monitor SD SPI bit-bang on GPIO25 (SD_CLK) / GPIO26 (SD_MOSI) / GPIO27 (SD_MISO) when SD_BUS_SEL=1 */
    if (pin == C5_GPIO_SD_CLK_ENA_D && b->sd_mux_owned_by_c5 && !pin_level(b, C5_GPIO_SD_CS_N)) {
        if (!b->prev_sd_clk && high) {
            uint32_t bit_idx = b->sd_c5_clk_edges & 7u;
            bool miso_bit = ((b->sd_slave_tx_pattern & (0x80u >> bit_idx)) != 0u);
            if (miso_bit) b->gpio_ext_in |=  (1u << C5_GPIO_SD_MISO);
            else          b->gpio_ext_in &= ~(1u << C5_GPIO_SD_MISO);
            b->sd_slave_rx_last = (uint8_t)(((uint32_t)b->sd_slave_rx_last << 1) |
                                            (pin_level(b, C5_GPIO_SD_MOSI_RST_D) ? 1u : 0u));
            b->sd_c5_clk_edges++;
        }
        b->prev_sd_clk = high;
    }

    /* Monitor SN74LVC74ABQAR dual D-FF (1D=GPIO25, 2D=GPIO26, 1CLK/2CLK=GPIO24) + S4-VULN-1! */
    if (pin == C5_GPIO_TT_LATCH_CLK) {
        if (!b->prev_latch_clk && high) {
            if (!b->c5_vdd_wifi_on) {
                b->spurious_latch_edges_during_off++;
            }
            if (b->sd_mux_owned_by_c5) {
                b->latch_clk_while_sd_sel_violations++;
            }
            bool new_ena = pin_level(b, C5_GPIO_SD_CLK_ENA_D);
            bool new_rst = pin_level(b, C5_GPIO_SD_MOSI_RST_D);

            /* S4-VULN-1 Rule A: ENA MUST NEVER change while latched RST_N == 1! */
            if (new_ena != b->latch_ctrl_ena_q && (b->latch_rst_n_q || new_rst)) {
                b->s4_vuln1_hw_violations++;
            }

            /* S4-VULN-1 Rule B: When ENA rises 0->1, record timestamp (RST_N must stay 0 >= 4 cyc!) */
            if (!b->latch_ctrl_ena_q && new_ena) {
                b->ena_rose_at_cyc_48m          = b->cyc_48m;
                b->waiting_post_ena_rst_release = true;
            }

            /* S4-VULN-1 Rule C: When RST_N rises 0->1 while ENA==1, check elapsed >= 4 @ 48 MHz! */
            if (!b->latch_rst_n_q && new_rst && new_ena) {
                if (b->waiting_post_ena_rst_release) {
                    uint64_t hold = b->cyc_48m - b->ena_rose_at_cyc_48m;
                    b->measured_post_ena_hold_48m   = hold;
                    b->waiting_post_ena_rst_release = false;
                    if (hold < C5_TT_S4_HARD_MIN_48M_CYC) {
                        b->s4_vuln1_hw_violations++;
                    }
                }
                b->tt_running = true;
                if (b->tt_suppress_boot_ready_count > 0u) {
                    b->tt_suppress_boot_ready_count--;
                } else if (!b->tt_suppress_boot_ready) {
                    uart0_push_rx(b, C5_TT_BOOT_READY_BYTE);
                } else if (b->tt_suppress_boot_ready_once) {
                    b->tt_suppress_boot_ready      = false;
                    b->tt_suppress_boot_ready_once = false;
                }
            }
            if (!new_rst || !new_ena) {
                b->tt_running = false;
            }

            b->latch_rst_n_q    = new_rst;
            b->latch_ctrl_ena_q = new_ena;
        }
        b->prev_latch_clk = high;
    }
}

static bool mock_gpio_read(void *user, uint8_t pin) {
    mock_board_t *b = (mock_board_t *)user;
    return pin_level(b, pin);
}

static void mock_delay_48m_cycles(void *user, uint32_t cyc) {
    mock_board_t *b = (mock_board_t *)user;
    b->cyc_48m += cyc;
}

static void mock_delay_us(void *user, uint32_t us) {
    mock_board_t *b = (mock_board_t *)user;
    b->cyc_48m += (uint64_t)us * 48u;
    b->us_sub_accum += us;
    while (b->us_sub_accum >= 1000u) {
        b->us_sub_accum -= 1000u;
        b->now_ms++;
    }
    if (b->cts_high_active && b->cts_auto_release_us > 0u) {
        if (us >= b->cts_auto_release_us) {
            board_set_cts(b, false, 0u);
        } else {
            b->cts_auto_release_us -= us;
        }
    }
}

static void mock_delay_ms(void *user, uint32_t ms) {
    mock_board_t *b = (mock_board_t *)user;
    for (uint32_t i = 0u; i < ms; ++i) {
        mock_delay_us(b, 1000u);
    }
}

static uint32_t mock_millis(void *user) {
    return ((mock_board_t *)user)->now_ms;
}

static int mock_uart0_init(void *user, uint32_t baud) {
    mock_board_t *b = (mock_board_t *)user;
    b->uart_baud_configured = baud;
    return C5_OK;
}

/* Byte-streaming UART0 wire receiver with hardware CTS# overrun check & mid-burst RTS# stall injection */
static int mock_uart0_write(void *user, const uint8_t *buf, size_t len) {
    mock_board_t *b = (mock_board_t *)user;
    for (size_t i = 0u; i < len; ++i) {
        if (pin_level(b, C5_GPIO_UART0_CTS)) {
            b->tx_bytes_while_cts_high++;
        }
        b->uart0_tx_wire_bytes++;
        uint8_t rx_b = buf[i];

        if (b->tt_rx_stream_pos == 0u && rx_b != C5_BRIDGE_MAGIC_0) {
            continue;
        }
        if (b->tt_rx_stream_pos == 1u && rx_b != C5_BRIDGE_MAGIC_1) {
            b->tt_rx_stream_pos = 0u;
            continue;
        }
        if (b->tt_rx_stream_pos < sizeof(b->tt_rx_stream_buf)) {
            b->tt_rx_stream_buf[b->tt_rx_stream_pos++] = rx_b;
        } else {
            b->tt_rx_stream_pos = 0u;
            continue;
        }

        /* Optional mid-burst TTIHP27a TT_UART_RTS_N=1 assertion at byte 64 & 192 of BOOK_BURST256! */
        if (b->cts_inject_mid_burst &&
            b->tt_rx_stream_pos >= 6u &&
            b->tt_rx_stream_buf[2] == C5_CMD_BOOK_BURST256 &&
            (b->tt_rx_stream_pos == 64u || b->tt_rx_stream_pos == 192u)) {
            board_set_cts(b, true, b->cts_stall_hold_us);
        }

        if (b->tt_rx_stream_pos >= C5_BRIDGE_HDR_LEN) {
            uint16_t plen = (uint16_t)((uint16_t)b->tt_rx_stream_buf[4] |
                                       ((uint16_t)b->tt_rx_stream_buf[5] << 8));
            size_t need = (size_t)C5_BRIDGE_HDR_LEN + (size_t)plen + (size_t)C5_BRIDGE_CRC_LEN;
            if (plen > C5_BRIDGE_MAX_PAYLOAD) {
                b->tt_rx_stream_pos = 0u;
            } else if (b->tt_rx_stream_pos == need) {
                if (b->tt_corrupt_next_tx_crc) {
                    b->tt_rx_stream_buf[need - 1u] ^= 0x40u;
                    b->tt_corrupt_next_tx_crc = false;
                }
                b->tt_rx_stream_pos = 0u;
                tt_process_frame(b, b->tt_rx_stream_buf, need, false);
            }
        }
    }
    return C5_OK;
}

static int mock_uart0_read_byte(void *user, uint8_t *out_byte, uint32_t timeout_ms) {
    mock_board_t *b = (mock_board_t *)user;
    if (uart0_pop_rx(b, out_byte)) {
        return C5_OK;
    }
    b->now_ms += timeout_ms;
    return C5_ERR_TIMEOUT;
}

static void mock_uart0_flush(void *user) { (void)user; }

static int mock_spi_xfer(void *user, const uint8_t *tx, uint8_t *rx, size_t len) {
    mock_board_t *b = (mock_board_t *)user;
    if (rx == NULL && tx != NULL) {
        tt_process_frame(b, tx, len, true);
        return C5_OK;
    }
    if (rx != NULL) {
        for (size_t i = 0u; i < len; ++i) {
            rx[i] = (i < b->spi_rsp_len) ? b->spi_rsp_buf[i] : 0xFFu;
        }
        b->spi_rsp_len = 0u;
    }
    return C5_OK;
}

static int mock_i2c_forbidden_write(void *user, uint8_t addr7, const uint8_t *tx, size_t len) {
    mock_board_t *b = (mock_board_t *)user;
    (void)addr7; (void)tx; (void)len;
    b->i2c0_c5_bus_touches++;
    return C5_ERR_ARB_BUSY;
}

static int mock_i2c_forbidden_write_read(void *user, uint8_t addr7, const uint8_t *tx, size_t tx_len,
                                         uint8_t *rx, size_t rx_len) {
    mock_board_t *b = (mock_board_t *)user;
    (void)addr7; (void)tx; (void)tx_len; (void)rx; (void)rx_len;
    b->i2c0_c5_bus_touches++;
    return C5_ERR_ARB_BUSY;
}

static int mock_wifi_connect(void *user, const char *ssid, const char *pass, uint8_t band_ghz) {
    mock_board_t *b = (mock_board_t *)user;
    (void)pass;
    b->wifi_connected = true;
    b->wifi_band      = band_ghz;
    snprintf(b->wifi_ssid, sizeof(b->wifi_ssid), "%s", ssid);
    return C5_OK;
}

static int mock_wifi_disconnect(void *user) {
    mock_board_t *b = (mock_board_t *)user;
    b->wifi_connected = false;
    return C5_OK;
}

static int mock_wifi_get_ipv4(void *user, uint8_t out_ipv4[4]) {
    mock_board_t *b = (mock_board_t *)user;
    if (!b->wifi_connected) {
        memset(out_ipv4, 0, 4u);
        return C5_ERR_IO;
    }
    out_ipv4[0] = 192u;
    out_ipv4[1] = 168u;
    out_ipv4[2] = 4u;
    out_ipv4[3] = 24u;
    return C5_OK;
}

static int mock_ble_adv_start(void *user, const char *name) {
    mock_board_t *b = (mock_board_t *)user;
    b->ble_advertising = true;
    snprintf(b->ble_name, sizeof(b->ble_name), "%s", name);
    return C5_OK;
}

static int mock_ble_adv_stop(void *user) {
    mock_board_t *b = (mock_board_t *)user;
    b->ble_advertising = false;
    return C5_OK;
}

static void mock_console_write(void *user, const char *str, size_t len) {
    mock_board_t *b = (mock_board_t *)user;
    size_t copy = len;
    if (b->console_len + copy >= sizeof(b->console_log)) {
        copy = sizeof(b->console_log) - 1u - b->console_len;
    }
    if (copy > 0u) {
        memcpy(&b->console_log[b->console_len], str, copy);
        b->console_len += copy;
        b->console_log[b->console_len] = '\0';
    }
}

static void mock_ledc_set_duty10(void *user, uint8_t ch, uint8_t gpio_pin,
                                 uint16_t duty10, uint32_t freq_hz) {
    mock_board_t *b = (mock_board_t *)user;
    check_reserved_pin(b, gpio_pin);
    if (ch < 2u) {
        b->ledc_duty10[ch]   = duty10;
        b->ledc_gpio_pin[ch] = gpio_pin;
        b->ledc_freq_hz[ch]  = freq_hz;
        b->ledc_updates++;
    }
}

static c5_hal_t make_mock_hal(mock_board_t *b) {
    c5_hal_t h;
    memset(&h, 0, sizeof(h));
    h.user             = b;
    h.gpio_config      = mock_gpio_config;
    h.gpio_write       = mock_gpio_write;
    h.gpio_read        = mock_gpio_read;
    h.delay_48m_cycles = mock_delay_48m_cycles;
    h.delay_us         = mock_delay_us;
    h.delay_ms         = mock_delay_ms;
    h.millis           = mock_millis;
    h.uart1_init       = mock_uart0_init;
    h.uart1_write      = mock_uart0_write;
    h.uart1_read_byte  = mock_uart0_read_byte;
    h.uart1_flush      = mock_uart0_flush;
    h.spi_xfer         = mock_spi_xfer;
    h.i2c_write        = mock_i2c_forbidden_write;
    h.i2c_write_read   = mock_i2c_forbidden_write_read;
    h.wifi_connect     = mock_wifi_connect;
    h.wifi_disconnect  = mock_wifi_disconnect;
    h.wifi_get_ipv4    = mock_wifi_get_ipv4;
    h.ble_adv_start    = mock_ble_adv_start;
    h.ble_adv_stop     = mock_ble_adv_stop;
    h.console_write    = mock_console_write;
    h.ledc_set_duty10  = mock_ledc_set_duty10;
    return h;
}

/* =========================================================================
 * 3. Test Harness & 18 Rev K Verification Suites
 * ========================================================================= */

static int g_passed = 0;
static int g_failed = 0;

#define CHECK(cond, msg) do { \
    if (!(cond)) { \
        fprintf(stderr, "  [FAIL] %s (line %d)\n", (msg), __LINE__); \
        g_failed++; \
        return; \
    } \
} while (0)

static void test_01_rev_k_pin_contract_and_unified_crc16(void) {
    /* Verify exact docs/rev_e_pin_contracts.json Rev K ESP32-C5HF4 QFN-48 GPIOs */
    CHECK(C5_GPIO_XTAL_32K_P == 0u && C5_GPIO_SD_BUS_SEL == 1u,
          "GPIO0=C5_XTAL_32K_P (Pin 9), GPIO1=SD_BUS_SEL_C5 (Pin 10)");
    CHECK(C5_GPIO_TT_SEL_INC == 6u && C5_GPIO_UART0_CTS == 7u,
          "GPIO6=C5_TT_SEL_INC (Pin 15), GPIO7=C5_UART0_CTS (Pin 16)");
    CHECK(C5_GPIO_FL_COOL_PWM == 8u && C5_GPIO_FL_WARM_PWM == 9u && C5_GPIO_SD_CS_N == 10u,
          "GPIO8/9=LEDC Cool/Warm PWM, GPIO10=C5_SD_CS_N");
    CHECK(C5_GPIO_UART0_TX == 11u && C5_GPIO_UART0_RX == 12u,
          "UART0 TX=GPIO11 (Pin 20), RX=GPIO12 (Pin 21)");
    CHECK(C5_GPIO_WAKE_TT_N == 15u && C5_GPIO_TT_SEL_RST == 23u && C5_GPIO_TT_LATCH_CLK == 24u,
          "GPIO15=C5_WAKE_TT_N (WPU=1), GPIO23=C5_TT_SEL_RST (NO WPU!), GPIO24=C5_TT_LATCH_CLK");
    CHECK(C5_GPIO_SD_CLK_ENA_D == 25u && C5_GPIO_SD_MOSI_RST_D == 26u &&
          C5_GPIO_TT_ENA_D == 25u && C5_GPIO_TT_RST_D == 26u &&
          C5_GPIO_SD_MISO == 27u && C5_GPIO_BOOT_N == 28u,
          "GPIO25=SD_CLK_ENA_D (1D), GPIO26=SD_MOSI_RST_D (2D), GPIO27=SD_MISO, GPIO28=BOOT_N");
    CHECK(C5_XTAL_HZ == 48000000u && C5_LP_SLOW_32K_HZ == 32768u &&
          C5_TT_UART_DEFAULT_BAUD == 1000000u && C5_CPU_CYC_PER_US == 240u,
          "48 MHz XTAL, 32.768 kHz LP slow clk, 1.000 Mbps UART0, 240 cyc/us @ 240 MHz");

    /* Verify unified 0x8408 reflected HDLC/X-25 CRC-16 matches TTIHP27a Zbkc CLMUL bit-for-bit! */
    const uint8_t check_str[9] = { '1','2','3','4','5','6','7','8','9' };
    CHECK(c5_crc16_hdlc(check_str, 9u) == 0x906Eu, "CRC-16/X-25('123456789') == 0x906E exact!");
    CHECK(c5_crc16_ccitt(check_str, 9u) == 0x906Eu, "c5_crc16_ccitt alias == 0x906E exact!");

    g_passed++;
    printf("  [PASS] test_01_rev_k_pin_contract_and_unified_crc16\n");
}

static void test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch(void) {
    const uint16_t tiles[] = { 0u, 1u, 7u, 42u, 317u, 1023u };
    for (size_t i = 0u; i < sizeof(tiles) / sizeof(tiles[0]); ++i) {
        mock_board_t board;
        board_reset(&board);
        c5_hal_t hal = make_mock_hal(&board);
        c5_boot_ctx_t ctx;
        CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");
        CHECK(board.uart_baud_configured == 1000000u, "UART0 configured to 1.000 Mbps");
        CHECK(!board.sd_mux_owned_by_c5 && board.pcal_wake_events == 0u,
              "SD_BUS_SEL_C5=0 and C5_WAKE_TT_N pre-loaded HIGH without false wake glitch!");

        CHECK(c5_tt_cold_boot_select_tile(&ctx, tiles[i], C5_TT_S4_DEFAULT_48M_CYC, 250u) == C5_OK,
              "Cold-boot select tile succeeds");
        CHECK(board.mux_reset_seen && board.mux_counter == tiles[i] &&
              ctx.last_inc_pulses == tiles[i],
              "Q_SEL_RST (GPIO23) reset + exact N pulses on GPIO6 (C5_TT_SEL_INC)");
        CHECK(board.latch_rst_n_q && board.latch_ctrl_ena_q &&
              ctx.latched_rst_n_high && ctx.latched_ctrl_ena_high,
              "SN74LVC74ABQAR captured (ENA=1 on GPIO25, RST_N=1 on GPIO26)");
        CHECK(board.measured_post_ena_hold_48m >= C5_TT_S4_DEFAULT_48M_CYC &&
              ctx.post_ena_rst_hold_48m >= C5_TT_S4_DEFAULT_48M_CYC,
              "Post-ENA RST_N=0 hold >= 8 cycles @ 48 MHz");
        CHECK(ctx.tt_boot_ready && board.tt_running, "TTIHP27a emitted 0xAA boot-ready");
        CHECK(board.s4_vuln1_hw_violations == 0u &&
              board.latch_clk_while_sd_sel_violations == 0u &&
              board.jtag_or_flash_pin_violations == 0u &&
              board.i2c0_c5_bus_touches == 0u,
              "Zero S4-VULN-1, zero SD/latch overlap, zero JTAG & zero I2C0 contention!");
    }
    g_passed++;
    printf("  [PASS] test_02_cold_boot_q_sel_rst_and_sn74lvc74_ttlatch\n");
}

static void test_03_s4_vuln1_negative_reject_and_safe_deselect(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");

    for (uint32_t bad_cyc = 1u; bad_cyc < C5_TT_S4_HARD_MIN_48M_CYC; ++bad_cyc) {
        CHECK(c5_tt_cold_boot_select_tile(&ctx, 12u, bad_cyc, 250u) == C5_ERR_S4_VULN_1,
              "Reject < 4-cycle S4-VULN-1 reset hold");
        CHECK(!board.latch_ctrl_ena_q && board.mux_inc_edges_total == 0u &&
              board.s4_vuln1_hw_violations == 0u,
              "Blocked S4-VULN-1 request leaves mux & latch untouched");
    }

    CHECK(c5_tt_cold_boot_select_tile(&ctx, 12u, 4u, 250u) == C5_OK, "4-cycle hard floor accepted");
    CHECK(board.measured_post_ena_hold_48m >= 4u && board.s4_vuln1_hw_violations == 0u,
          "4-cycle floor satisfies HW S4-VULN-1 monitor");
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 1024u, 8u, 250u) == C5_ERR_INVAL, "Reject tile > 1023");

    CHECK(c5_tt_cold_boot_select_tile(&ctx, 77u, 8u, 250u) == C5_OK, "Hot re-select tile 12 -> 77");
    CHECK(board.mux_counter == 77u && board.s4_vuln1_hw_violations == 0u, "Zero S4-VULN-1 on hot re-select");

    CHECK(c5_tt_safe_deselect_tile(&ctx) == C5_OK, "Safe deselect succeeds");
    CHECK(!board.latch_rst_n_q && !board.latch_ctrl_ena_q && board.s4_vuln1_hw_violations == 0u,
          "Safe deselect latches (1,0)->(0,0) with zero S4-VULN-1 violations");

    board.tt_suppress_boot_ready = true;
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 5u, 8u, 100u) == C5_ERR_BOOT_TIMEOUT,
          "Missing 0xAA returns C5_ERR_BOOT_TIMEOUT");
    CHECK(!ctx.tt_boot_ready && board.jtag_or_flash_pin_violations == 0u, "Clean timeout & 0 JTAG touches");

    g_passed++;
    printf("  [PASS] test_03_s4_vuln1_negative_reject_and_safe_deselect\n");
}

static void test_04_single_master_i2c0_and_zero_ua_shutdown(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");

    CHECK(c5_power_down_zero_ua(&ctx) == C5_ERR_NOT_LATCHED,
          "Refuse 0.1 uA shutdown before TTIHP27a is latched & booted");
    CHECK(board.c5_vdd_wifi_on && board.c5_rail_ua > 0u, "ESP32-C5 stayed powered");

    CHECK(c5_tt_cold_boot_select_tile(&ctx, 23u, 8u, 250u) == C5_OK, "Boot tile 23");
    CHECK(c5_bridge_set_frontlight_dual(&ctx, 45u, 30u) == C5_OK && board.pcal_fl_mux_c5,
          "Dual FL activated via UART0 RPC to TTIHP27a (sole I2C0 master!)");

    /* Execute clean 0.1 uA TPS22919DCKR power-down via C5_CMD_PREPARE_C5_OFF -> TTIHP27a PCAL6416A P0_3=0 */
    CHECK(c5_power_down_zero_ua(&ctx) == C5_OK, "c5_power_down_zero_ua succeeds");
    CHECK(board.tt_prepare_off_seen && ctx.self_powered_off, "TT notified & self_powered_off=true");
    CHECK(!board.pcal_fl_mux_c5 && !board.sd_mux_owned_by_c5 && !board.pcal_wifi_pwr_en,
          "FL_MUX_SEL=0, SD_BUS_SEL_C5=0, and PCAL6416A P0_3 WIFI_PWR_EN=0!");
    CHECK(!board.c5_vdd_wifi_on && board.c5_rail_ua == 0u, "ESP32-C5HF4 rail cut via TPS22919DCKR!");
    CHECK(board.i2c0_c5_bus_touches == 0u,
          "Rev K K6: ZERO ESP32-C5 I2C0 transactions (TTIHP27a is sole single-master on I2C0!)");
    CHECK(board.latch_rst_n_q && board.latch_ctrl_ena_q && board.tt_running &&
          board.spurious_latch_edges_during_off == 0u && board.s4_vuln1_hw_violations == 0u &&
          board.jtag_or_flash_pin_violations == 0u,
          "SN74LVC74ABQAR preserves TTIHP27a running state across C5 shutdown with 0 glitches!");

    g_passed++;
    printf("  [PASS] test_04_single_master_i2c0_and_zero_ua_shutdown\n");
}

static void test_05_uart0_and_spi_framed_0x8408_crc16_book_push(void) {
    uint8_t book_payload[1337];
    for (size_t i = 0u; i < sizeof(book_payload); ++i) {
        book_payload[i] = (uint8_t)((i * 31u + 7u) ^ 0xA5u);
    }
    uint16_t exp_crc = c5_crc16_hdlc(book_payload, sizeof(book_payload));

    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "Init UART0 bridge");
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 9u, 8u, 250u) == C5_OK, "Boot tile 9");

    board.tt_inject_nak_once_cmd = C5_CMD_BOOK_CHUNK;
    CHECK(c5_bridge_push_book_stream(&ctx, 0xB00C0001u, book_payload, sizeof(book_payload)) == C5_OK,
          "UART0 0x8408 CRC-16 multi-chunk book push passes with NAK retry");
    CHECK(ctx.frames_retried == 1u && ctx.chunks_pushed == 3u && ctx.bytes_pushed == sizeof(book_payload),
          "1 retry, 3 chunks (1337 B) pushed");
    CHECK(board.book_committed && board.book_commit_crc16 == exp_crc &&
          memcmp(board.book_buf, book_payload, sizeof(book_payload)) == 0,
          "TTIHP27a reassembled exact 1337 B book with matching 0x8408 CRC-16!");

    board_reset(&board);
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_SPI) == C5_OK, "Init SPI bridge");
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 9u, 8u, 250u) == C5_OK, "Boot tile 9 (SPI)");
    CHECK(c5_bridge_push_book_stream(&ctx, 0xB00C0002u, book_payload, sizeof(book_payload)) == C5_OK,
          "SPI 0x8408 CRC-16 multi-chunk book push passes");
    CHECK(board.book_committed && board.book_commit_crc16 == exp_crc &&
          memcmp(board.book_buf, book_payload, sizeof(book_payload)) == 0,
          "SPI transport bit-exact book delivery verified!");

    g_passed++;
    printf("  [PASS] test_05_uart0_and_spi_framed_0x8408_crc16_book_push\n");
}

static void test_06_wifi6_ble5_sync_fsm_and_auto_poweroff(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 3u, 8u, 250u) == C5_OK, "Boot tile 3");

    const uint8_t epub_hdr[64] = { 'P', 'K', 3, 4, 'T', 'T', '2', '7', 'a' };
    CHECK(c5_sync_push_book_and_finish(&ctx, 1u, epub_hdr, sizeof(epub_hdr), true) == C5_ERR_SYNC_STATE,
          "Reject book sync when FSM is IDLE");
    CHECK(c5_sync_start_wifi(&ctx, "Lab-WiFi6", "secret", 6u) == C5_ERR_INVAL,
          "Reject unsupported 6 GHz band");

    CHECK(c5_sync_start_ble(&ctx, "TTInk-X4P") == C5_OK &&
          ctx.sync_state == C5_SYNC_BLE_ADVERTISING && board.ble_advertising, "BLE 5 adv started");
    CHECK(c5_sync_abort(&ctx) == C5_OK && ctx.sync_state == C5_SYNC_IDLE && !board.ble_advertising,
          "BLE 5 aborted cleanly");

    CHECK(c5_sync_start_wifi(&ctx, "Lab-5G-AX", "wpa3-pass", 5u) == C5_OK &&
          ctx.sync_state == C5_SYNC_WIFI_CONNECTED && board.wifi_connected && board.wifi_band == 5u,
          "Wi-Fi 6 5 GHz STA connected");
    CHECK(c5_sync_push_book_and_finish(&ctx, 99u, epub_hdr, sizeof(epub_hdr), true) == C5_OK,
          "Wi-Fi 6 book push + automatic 0.1 uA power-down passes");
    CHECK(ctx.sync_books_done == 1u && !board.wifi_connected &&
          !board.c5_vdd_wifi_on && board.c5_rail_ua == 0u &&
          board.i2c0_c5_bus_touches == 0u &&
          ctx.sync_state == C5_SYNC_POWERING_OFF,
          "Radio disconnected & ESP32-C5HF4 rail cut with zero I2C0 contention!");

    g_passed++;
    printf("  [PASS] test_06_wifi6_ble5_sync_fsm_and_auto_poweroff\n");
}

static void test_07_usb_serial_jtag_console_commands(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");

    char reply[160];
    CHECK(c5_console_handle_line(&ctx, "help", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK cmds:") != NULL, "Console help");
    CHECK(c5_console_handle_line(&ctx, "boot 19", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK booted tile=19") != NULL && board.mux_counter == 19u, "Console boot 19");
    CHECK(c5_console_handle_line(&ctx, "status", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "tile=19 latch=1 ready=1 hold48m=8") != NULL, "Console status");
    CHECK(c5_console_handle_line(&ctx, "ping", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK pong") != NULL, "Console ping");
    CHECK(c5_console_handle_line(&ctx, "wake", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK wake_tt#") != NULL && board.pcal_wake_events == 1u, "Console wake");
    CHECK(c5_console_handle_line(&ctx, "sync wifi", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK wifi6 connected") != NULL, "Console sync wifi");
    CHECK(c5_console_handle_line(&ctx, "sync abort", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK sync idle") != NULL, "Console sync abort");
    CHECK(c5_console_handle_line(&ctx, "sync ble", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK ble5 adv") != NULL, "Console sync ble");
    CHECK(c5_console_handle_line(&ctx, "sleep", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "0.1 uA") != NULL && board.c5_rail_ua == 0u, "Console sleep cuts to 0.1 uA");
    CHECK(c5_console_handle_line(&ctx, "bogus", reply, sizeof(reply)) == C5_ERR_INVAL &&
          strstr(reply, "ERR unknown cmd") != NULL, "Console rejects unknown cmd");
    CHECK(board.console_len > 60u && board.s4_vuln1_hw_violations == 0u &&
          board.jtag_or_flash_pin_violations == 0u && board.i2c0_c5_bus_touches == 0u,
          "USB-Serial/JTAG output emitted & zero HW/JTAG/I2C0 violations");

    g_passed++;
    printf("  [PASS] test_07_usb_serial_jtag_console_commands\n");
}

static void test_08_book_burst256_streaming_and_4p5x_speedup(void) {
    uint8_t page_4k[4096];
    for (size_t i = 0u; i < sizeof(page_4k); ++i) {
        page_4k[i] = (uint8_t)((i * 73u + 19u) ^ (i >> 3) ^ 0x5Au);
    }
    uint16_t exp_crc = c5_crc16_hdlc(page_4k, sizeof(page_4k));

    mock_board_t board_leg;
    board_reset(&board_leg);
    c5_hal_t hal_leg = make_mock_hal(&board_leg);
    c5_boot_ctx_t ctx_leg;
    CHECK(c5_boot_init(&ctx_leg, &hal_leg, C5_XPORT_UART1) == C5_OK, "Init legacy56 UART0");
    CHECK(c5_tt_cold_boot_select_tile(&ctx_leg, 11u, 8u, 250u) == C5_OK, "Boot tile 11 (legacy56)");
    board_leg.uart0_tx_wire_bytes = 0u;
    CHECK(c5_bridge_push_book_legacy56(&ctx_leg, 0x56000001u, page_4k, sizeof(page_4k)) == C5_OK,
          "Legacy 56B C5_CMD_BOOK_CHUNK 100% compatible");
    CHECK(ctx_leg.chunks_pushed == 82u && ctx_leg.burst256_chunks_pushed == 0u &&
          board_leg.book_committed && board_leg.book_commit_crc16 == exp_crc &&
          memcmp(board_leg.book_buf, page_4k, sizeof(page_4k)) == 0,
          "Legacy 56B reassembled 4096B in 82 chunks");

    mock_board_t board_b256;
    board_reset(&board_b256);
    c5_hal_t hal_b256 = make_mock_hal(&board_b256);
    c5_boot_ctx_t ctx_b256;
    CHECK(c5_boot_init(&ctx_b256, &hal_b256, C5_XPORT_UART1) == C5_OK, "Init burst256 UART0");
    CHECK(c5_tt_cold_boot_select_tile(&ctx_b256, 11u, 8u, 250u) == C5_OK, "Boot tile 11 (burst256)");
    board_b256.uart0_tx_wire_bytes = 0u;
    CHECK(c5_bridge_push_book_burst256(&ctx_b256, 0x25600002u, page_4k, sizeof(page_4k)) == C5_OK,
          "C5_CMD_BOOK_BURST256 (0x11) 4096B stream succeeds");
    CHECK(ctx_b256.chunks_pushed == 16u && ctx_b256.burst256_chunks_pushed == 16u &&
          board_b256.book_committed && board_b256.book_commit_crc16 == exp_crc &&
          memcmp(board_b256.book_buf, page_4k, sizeof(page_4k)) == 0,
          "BURST256 reassembled exact 4096B in 16 x 256B PSRAM-staged bursts!");

    CHECK(ctx_leg.frames_sent * 10u >= ctx_b256.frames_sent * 45u,
          "BURST256 achieves >= 4.5x frame/turnaround reduction vs legacy 56B chunks!");
    CHECK(board_b256.uart0_tx_wire_bytes < board_leg.uart0_tx_wire_bytes,
          "BURST256 cuts UART framing & CRC byte overhead");

    g_passed++;
    printf("  [PASS] test_08_book_burst256_streaming_and_4p5x_speedup\n");
}

static void test_09_burst256_crc_corrupt_nak_retry_and_seq_dedup(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 17u, 8u, 250u) == C5_OK, "Boot tile 17");

    uint8_t book_data[768];
    for (size_t i = 0u; i < sizeof(book_data); ++i) {
        book_data[i] = (uint8_t)((i * 97u + 3u) ^ 0x3Cu);
    }
    uint16_t exp_crc = c5_crc16_hdlc(book_data, sizeof(book_data));

    uint8_t begin_pl[10] = {
        0x77u, 0x00u, 0x00u, 0x00u,
        0x00u, 0x03u, 0x00u, 0x00u,
        0x03u, 0x00u
    };
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_BOOK_BEGIN, begin_pl, sizeof(begin_pl)) == C5_OK,
          "BOOK_BEGIN succeeds");

    uint8_t c0[6u + C5_BRIDGE_BURST256_BYTES];
    c0[0] = 0u; c0[1] = 0u; c0[2] = 0u; c0[3] = 0u; c0[4] = 0u; c0[5] = 0u;
    memcpy(&c0[6], &book_data[0], 256u);
    board.tt_corrupt_next_tx_crc = true;
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_BOOK_BURST256, c0, sizeof(c0)) == C5_OK,
          "Chunk 0 recovers automatically from wire CRC corruption via NAK retry");
    CHECK(board.tt_crc_errors_rx == 1u && ctx.frames_retried == 1u && board.book_chunks_rx == 1u,
          "1 CRC error caught by 0x8408 check, 1 automatic retry, 1 chunk stored");

    uint8_t c1[6u + C5_BRIDGE_BURST256_BYTES];
    c1[0] = 1u; c1[1] = 0u; c1[2] = 0x00u; c1[3] = 0x01u; c1[4] = 0u; c1[5] = 0u;
    memcpy(&c1[6], &book_data[256], 256u);
    uint8_t seq_c1 = ctx.tx_seq++;
    board.tt_drop_next_ack_once = true;
    CHECK(c5_bridge_send_frame_seq(&ctx, C5_CMD_BOOK_BURST256, seq_c1, c1, sizeof(c1)) == C5_OK,
          "Chunk 1 recovers from dropped UART ACK via same-seq retransmission");
    CHECK(c5_bridge_send_frame_seq(&ctx, C5_CMD_BOOK_BURST256, seq_c1, c1, sizeof(c1)) == C5_OK,
          "Explicit duplicate seq replay ACKed idempotently");
    CHECK(board.tt_dup_seq_deduped == 2u && board.book_chunks_rx == 2u && board.book_bytes_rx == 512u,
          "Sequence-number deduplication prevented double-counting on both replays!");

    uint8_t c2[6u + C5_BRIDGE_BURST256_BYTES];
    c2[0] = 2u; c2[1] = 0u; c2[2] = 0x00u; c2[3] = 0x02u; c2[4] = 0u; c2[5] = 0u;
    memcpy(&c2[6], &book_data[512], 256u);
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_BOOK_BURST256, c2, sizeof(c2)) == C5_OK, "Chunk 2 OK");

    uint8_t commit_pl[8] = {
        0x77u, 0x00u, 0x00u, 0x00u,
        0x03u, 0x00u,
        (uint8_t)(exp_crc & 0xFFu), (uint8_t)(exp_crc >> 8)
    };
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_BOOK_COMMIT, commit_pl, sizeof(commit_pl)) == C5_OK,
          "BOOK_COMMIT succeeds after CRC-NAK retry + duplicate-seq deduplication");
    CHECK(board.book_committed && board.book_commit_crc16 == exp_crc &&
          memcmp(board.book_buf, book_data, sizeof(book_data)) == 0,
          "End-to-end 768B PSRAM image bit-exact!");

    g_passed++;
    printf("  [PASS] test_09_burst256_crc_corrupt_nak_retry_and_seq_dedup\n");
}

static void test_10_dual_channel_cool_warm_frontlight_mux_handoff(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 27u, 8u, 250u) == C5_OK, "Boot tile 27");

    CHECK(c5_bridge_set_frontlight_dual(&ctx, 101u, 20u) == C5_ERR_INVAL, "Reject cool > 100%");
    CHECK(c5_bridge_set_frontlight_dual(&ctx, 20u, 105u) == C5_ERR_INVAL, "Reject warm > 100%");

    /* 1. Dual-channel warm+cool blend (cool=65%, warm=40%): TTIHP27a sets PCAL6416A P0_6=1, P0_7=1 */
    CHECK(c5_bridge_set_frontlight_dual(&ctx, 65u, 40u) == C5_OK, "Set dual FL 65% cool / 40% warm");
    CHECK(board.pcal_fl_mux_c5 && ctx.fl_c5_mux_active && board.pcal_fl_boost_en,
          "TTIHP27a set PCAL6416A P0_6 FL_MUX_SEL=1 & P0_7 FL_BOOST_EN=1 via UART0 RPC");
    CHECK(pin_level(&board, C5_GPIO_FL_COOL_PWM) && pin_level(&board, C5_GPIO_FL_WARM_PWM),
          "ESP32-C5 GPIO8 (COOL_PWM) & GPIO9 (WARM_PWM) active");
    CHECK(board.tt_fl_dual_cmds_rx == 1u && board.tt_fl_cool_pct == 65u &&
          board.tt_fl_warm_pct == 40u && board.tt_fl_c5_mux_flag == 1u &&
          board.i2c0_c5_bus_touches == 0u,
          "TTIHP27a received C5_CMD_SET_FL_DUAL (0x12) [65, 40, mux=1] with 0 C5 I2C0 contention!");

    /* 2. Console command 'fl 50 0' hands pure-cool reading back to TTIHP27a qDacPwm10! */
    char reply[128];
    CHECK(c5_console_handle_line(&ctx, "fl 50 0", reply, sizeof(reply)) == C5_OK &&
          strstr(reply, "OK fl cool=50 warm=0 mux=0") != NULL,
          "Console 'fl 50 0' hands mux back to TTIHP27a");
    CHECK(!board.pcal_fl_mux_c5 && !ctx.fl_c5_mux_active && board.pcal_fl_boost_en &&
          board.tt_fl_cool_pct == 50u && board.tt_fl_warm_pct == 0u && board.tt_fl_c5_mux_flag == 0u,
          "FL_MUX_SEL=0 (TTIHP27a qDacPwm10 autonomous), FL_BOOST_EN stays 1");

    /* 3. Re-enable warm tint (30, 75), then verify 0.1 uA C5 shutdown safely hands mux back to TTIHP27a! */
    CHECK(c5_bridge_set_frontlight_dual(&ctx, 30u, 75u) == C5_OK && board.pcal_fl_mux_c5,
          "Warm tint re-enabled");
    CHECK(c5_power_down_zero_ua(&ctx) == C5_OK, "0.1 uA C5 shutdown");
    CHECK(!board.pcal_fl_mux_c5 && !ctx.fl_c5_mux_active &&
          (board.gpio_oe & ((1u << C5_GPIO_FL_COOL_PWM) | (1u << C5_GPIO_FL_WARM_PWM))) == 0u &&
          board.jtag_or_flash_pin_violations == 0u && board.i2c0_c5_bus_touches == 0u,
          "0.1 uA shutdown parks GPIO8/9 Hi-Z & returns FL_MUX_SEL=0 to TTIHP27a qDacPwm10!");

    g_passed++;
    printf("  [PASS] test_10_dual_channel_cool_warm_frontlight_mux_handoff\n");
}

static void test_11_ledc_10bit_gamma_pwm_and_psram_arena_bounds(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK, "c5_boot_init");
    CHECK(c5_tt_cold_boot_select_tile(&ctx, 5u, 8u, 250u) == C5_OK, "Boot tile 5");

    CHECK(c5_fl_pct_to_duty10(0u) == 0u && c5_fl_pct_to_duty10(100u) == 1023u,
          "0% -> 0/1023 and 100% -> 1023/1023");
    CHECK(c5_bridge_set_frontlight_dual(&ctx, 10u, 25u) == C5_OK, "Set 10% cool / 25% warm");
    uint16_t d10_cool = board.ledc_duty10[0];
    uint16_t d25_warm = board.ledc_duty10[1];
    CHECK(d10_cool > 0u && d10_cool < 60u && d25_warm > d10_cool && d25_warm < 200u &&
          board.ledc_freq_hz[0] == 25000u && board.ledc_freq_hz[1] == 25000u &&
          board.ledc_gpio_pin[0] == C5_GPIO_FL_COOL_PWM &&
          board.ledc_gpio_pin[1] == C5_GPIO_FL_WARM_PWM,
          "10% cool and 25% warm produce distinct sub-20% 25 kHz 10-bit LEDC PWM duties!");

    CHECK(c5_bridge_set_frontlight_dual(&ctx, 50u, 80u) == C5_OK, "Set 50% cool / 80% warm");
    CHECK(board.ledc_duty10[0] > d25_warm && board.ledc_duty10[1] > board.ledc_duty10[0] &&
          board.ledc_duty10[1] < 1023u && ctx.fl_cool_duty10 == board.ledc_duty10[0] &&
          ctx.fl_warm_duty10 == board.ledc_duty10[1],
          "Monotonic perceptual gamma 10-bit LEDC duty progression verified across 10/25/50/80%");

    CHECK(c5_bridge_set_frontlight_dual(&ctx, 40u, 0u) == C5_OK &&
          board.ledc_duty10[0] == 0u && board.ledc_duty10[1] == 0u,
          "Pure-cool handoff parks both C5 LEDC PWM channels at 0/1023");

    /* S2 / Opt 9: Verify dedicated 1.75 MiB PSRAM Book Arena bounds (0x0044_0000..0x0060_0000) */
    CHECK(C5_TT_PSRAM_BOOK_ARENA_BASE == 0x00440000u &&
          C5_TT_PSRAM_BOOK_ARENA_SIZE == 0x001C0000u &&
          C5_BOOK_ARENA_MAX_BYTES == 0x001C0000u &&
          (C5_TT_PSRAM_BOOK_ARENA_BASE + C5_TT_PSRAM_BOOK_ARENA_SIZE) == 0x00600000u,
          "S2 / Opt 9: Dedicated 1.75 MiB PSRAM Book Arena [0x0044_0000..0x0060_0000) fits SocHarvard 2 MiB isPsram!");

    uint8_t dummy_byte = 0x42u;
    uint32_t frames_before = board.tt_frames_rx;
    CHECK(c5_bridge_push_book_burst256(&ctx, 1u, &dummy_byte, C5_TT_PSRAM_BOOK_ARENA_SIZE + 1u) == C5_ERR_INVAL &&
          c5_bridge_push_book_burst256(&ctx, 1u, &dummy_byte, 0x00200000u) == C5_ERR_INVAL &&
          c5_bridge_push_book_burst256(&ctx, 1u, &dummy_byte, 0x00380000u) == C5_ERR_INVAL &&
          c5_esp_hosted_register_book(&ctx, 1u, &dummy_byte, C5_TT_PSRAM_BOOK_ARENA_SIZE + 1u) == C5_ERR_INVAL &&
          board.tt_frames_rx == frames_before,
          "S2: Oversized book (> 1.75 MiB arena, incl. old 3.5 MiB) rejected with C5_ERR_INVAL & 0 wire frames!");

    g_passed++;
    printf("  [PASS] test_11_ledc_10bit_gamma_pwm_and_psram_arena_bounds\n");
}

static void build_esp_hosted_req(uint8_t *frame, uint8_t if_type, uint16_t seq,
                                 const uint8_t *pl, uint16_t pl_len, uint16_t frame_len) {
    memset(frame, 0, frame_len);
    frame[0] = (uint8_t)(if_type & 0x0Fu);
    frame[1] = 0x00u;
    frame[2] = (uint8_t)(pl_len & 0xFFu);
    frame[3] = (uint8_t)(pl_len >> 8);
    frame[4] = C5_ESP_HOSTED_HDR_SIZE;
    frame[5] = 0x00u;
    frame[8] = (uint8_t)(seq & 0xFFu);
    frame[9] = (uint8_t)(seq >> 8);
    if (pl && pl_len > 0u) {
        memcpy(&frame[C5_ESP_HOSTED_HDR_SIZE], pl, pl_len);
    }
    uint16_t chk = c5_esp_hosted_checksum(frame, (size_t)C5_ESP_HOSTED_HDR_SIZE + pl_len);
    frame[6] = (uint8_t)(chk & 0xFFu);
    frame[7] = (uint8_t)(chk >> 8);
}

static void test_12_esp_hosted_if_priv_c5_slave_rpc_responder(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_SPI) == C5_OK, "c5_boot_init");

    uint8_t catalog_book[520];
    for (size_t i = 0u; i < sizeof(catalog_book); ++i) {
        catalog_book[i] = (uint8_t)((i * 53u + 11u) ^ 0x6Du);
    }
    CHECK(c5_esp_hosted_register_book(&ctx, 0xBA0C4201u, catalog_book, sizeof(catalog_book)) == C5_OK,
          "Registered 520 B book in C5 ESP-Hosted IF_PRIV catalog");

    const char *ssid = "BaoInk-WiFi6-5G";
    const char *pass = "ed25519-wpa3";
    uint8_t conn_pl[64];
    uint8_t slen = (uint8_t)strlen(ssid);
    uint8_t plen = (uint8_t)strlen(pass);
    conn_pl[0] = C5_WIFI_RPC_OP_CONNECT_AP;
    conn_pl[1] = slen;
    conn_pl[2] = plen;
    memcpy(&conn_pl[3], ssid, slen);
    memcpy(&conn_pl[3u + slen], pass, plen);

    uint8_t mosi[C5_ESP_HOSTED_HDR_SIZE + 256u];
    uint8_t miso[C5_ESP_HOSTED_HDR_SIZE + 256u];
    build_esp_hosted_req(mosi, C5_ESP_HOSTED_IF_PRIV, 0u,
                         conn_pl, (uint16_t)(3u + slen + plen), 44u);

    mosi[6] ^= 0x01u;
    CHECK(c5_esp_hosted_handle_spi_frame(&ctx, mosi, miso, 44u) == C5_ERR_CRC,
          "ESP-Hosted responder rejects corrupted 12-byte header checksum");
    mosi[6] ^= 0x01u;

    CHECK(c5_esp_hosted_handle_spi_frame(&ctx, mosi, miso, 44u) == C5_OK,
          "ESP-Hosted IF_PRIV 0x10 CONNECT_AP handled cleanly");
    uint16_t rx_len = (uint16_t)((uint16_t)miso[2] | ((uint16_t)miso[3] << 8));
    uint16_t rx_off = (uint16_t)((uint16_t)miso[4] | ((uint16_t)miso[5] << 8));
    uint16_t rx_chk = (uint16_t)((uint16_t)miso[6] | ((uint16_t)miso[7] << 8));
    miso[6] = 0u; miso[7] = 0u;
    CHECK(miso[0] == C5_ESP_HOSTED_IF_PRIV && rx_len == 6u && rx_off == 12u &&
          c5_esp_hosted_checksum(miso, rx_off + rx_len) == rx_chk &&
          miso[12] == C5_WIFI_RPC_STATUS_OK &&
          miso[14] == 192u && miso[15] == 168u && miso[16] == 4u && miso[17] == 24u &&
          board.wifi_connected && strcmp(board.wifi_ssid, ssid) == 0,
          "CONNECT_AP returned valid 12B ESP-Hosted checksum + STA IPv4 192.168.4.24");

    uint8_t reassembled[520];
    memset(reassembled, 0, sizeof(reassembled));
    uint32_t offset = 0u;
    uint32_t chunks = 0u;
    bool saw_eof = false;
    while (!saw_eof) {
        uint8_t fetch_pl[11] = {
            C5_WIFI_RPC_OP_FETCH_BOOK_CHUNK,
            0x01u, 0x42u, 0x0Cu, 0xBAu,
            (uint8_t)(offset & 0xFFu), (uint8_t)((offset >> 8) & 0xFFu),
            (uint8_t)((offset >> 16) & 0xFFu), (uint8_t)((offset >> 24) & 0xFFu),
            240u, 0u
        };
        uint16_t flen = (uint16_t)(C5_ESP_HOSTED_HDR_SIZE + 8u + 240u);
        build_esp_hosted_req(mosi, C5_ESP_HOSTED_IF_PRIV, (uint16_t)(1u + chunks),
                             fetch_pl, sizeof(fetch_pl), flen);
        CHECK(c5_esp_hosted_handle_spi_frame(&ctx, mosi, miso, flen) == C5_OK,
              "ESP-Hosted IF_PRIV 0x20 FETCH_BOOK_CHUNK handled");
        uint16_t plen_out = (uint16_t)((uint16_t)miso[2] | ((uint16_t)miso[3] << 8));
        uint16_t poff_out = (uint16_t)((uint16_t)miso[4] | ((uint16_t)miso[5] << 8));
        uint16_t pchk_out = (uint16_t)((uint16_t)miso[6] | ((uint16_t)miso[7] << 8));
        miso[6] = 0u; miso[7] = 0u;
        CHECK(c5_esp_hosted_checksum(miso, poff_out + plen_out) == pchk_out &&
              miso[12] == C5_WIFI_RPC_STATUS_OK, "FETCH_BOOK_CHUNK checksum & status OK");
        uint8_t  eof_flag   = miso[13];
        uint16_t chunk_len  = (uint16_t)((uint16_t)miso[14] | ((uint16_t)miso[15] << 8));
        uint32_t total_size = (uint32_t)miso[16] | ((uint32_t)miso[17] << 8) |
                              ((uint32_t)miso[18] << 16) | ((uint32_t)miso[19] << 24);
        CHECK(total_size == sizeof(catalog_book) && (offset + chunk_len) <= sizeof(reassembled),
              "Chunk metadata bounds valid");
        memcpy(&reassembled[offset], &miso[20], chunk_len);
        offset += chunk_len;
        chunks++;
        saw_eof = (eof_flag != 0u);
    }
    CHECK(chunks == 3u && offset == sizeof(catalog_book) &&
          ctx.hosted_rpc_connects == 1u && ctx.hosted_rpc_chunks_served == 3u &&
          memcmp(reassembled, catalog_book, sizeof(catalog_book)) == 0,
          "Full 520 B book fetched over 3 ESP-Hosted IF_PRIV chunks bit-exact!");

    g_passed++;
    printf("  [PASS] test_12_esp_hosted_if_priv_c5_slave_rpc_responder\n");
}

typedef struct {
    uint32_t pcr_uart0_conf;
    uint32_t pcr_uart0_sclk_conf;
    uint32_t pcr_uart0_pd_ctrl;
    uint32_t pcr_ledc_conf;
    uint32_t pcr_ledc_sclk_conf;
    uint32_t pcr_systimer_conf;
    uint32_t pcr_systimer_func_clk_conf;
    uint32_t pcr_ctrl_32k_conf;
    uint32_t io_mux_gpio[32];
    uint32_t gpio_pin_cfg[32];
    uint32_t gpio_enable_mask;
    uint32_t gpio_out_mask;
    uint32_t gpio_out_w1tc_mask;
    uint32_t gpio_in_val;
    uint32_t gpio_func_in_sel[32];
    uint32_t gpio_func_out_sel[32];
    uint32_t ledc_conf;
    uint32_t ledc_timer0_conf;
    uint32_t ledc_ch_conf0[2];
    uint32_t ledc_ch_hpoint[2];
    uint32_t ledc_ch_duty[2];
    uint32_t ledc_ch_conf1[2];
    uint32_t ledc_ch_gamma_conf[2];
    uint32_t ledc_ch_gamma_range0[2];
    uint32_t uart0_clkdiv;
    uint32_t uart0_status;
    uint32_t uart0_conf0;
    uint32_t uart0_reg_update;
    uint32_t uart0_reg_update_commits;
    uint32_t uart0_reg_update_polls;
    uint32_t uart0_reg_update_auto_clear_reads;
    uint32_t uart0_committed_clkdiv;
    uint32_t uart0_committed_conf0;
    uint32_t uart0_tx_count;
    uint8_t  uart0_last_tx;
    uint32_t uart0_cts_auto_clear_reads;
    uint32_t spi2_cmd;
    uint32_t spi2_w0;
    uint32_t spi2_slave;
    uint32_t spi2_dma_int_raw;
    uint32_t pmu_hp_sleep_lp_ck_power;
    uint32_t lp_aon_gpio_hold0;
    uint32_t lp_clk_conf;
    uint32_t lp_clk_po_en;
    uint32_t lp_clk_to_hp;
    uint32_t lp_xtal32k;
    bool     systimer_model_active;
    uint32_t systimer_conf;
    uint32_t systimer_unit0_op;
    uint64_t systimer_ticks_16m;
    uint64_t systimer_latched_ticks_16m;
    uint64_t systimer_step_per_snapshot;
    uint32_t systimer_snapshots;
} mock_c5_bm_mmio_t;

static uint32_t mock_c5_bm_rd32(void *user, uint32_t addr) {
    mock_c5_bm_mmio_t *m = (mock_c5_bm_mmio_t *)user;
    if (addr == C5_PCR_UART0_CONF_REG)              return m->pcr_uart0_conf;
    if (addr == C5_PCR_UART0_SCLK_CONF_REG)         return m->pcr_uart0_sclk_conf;
    if (addr == C5_PCR_UART0_PD_CTRL_REG)           return m->pcr_uart0_pd_ctrl;
    if (addr == C5_PCR_LEDC_CONF_REG)               return m->pcr_ledc_conf;
    if (addr == C5_PCR_LEDC_SCLK_CONF_REG)          return m->pcr_ledc_sclk_conf;
    if (addr == C5_PCR_SYSTIMER_CONF_REG)           return m->pcr_systimer_conf;
    if (addr == C5_PCR_SYSTIMER_FUNC_CLK_CONF_REG)  return m->pcr_systimer_func_clk_conf;
    if (addr == C5_PCR_CTRL_32K_CONF_REG)           return m->pcr_ctrl_32k_conf;
    if (addr >= C5_IO_MUX_GPIO_REG(0u) && addr < C5_IO_MUX_GPIO_REG(32u)) {
        return m->io_mux_gpio[(addr - C5_IO_MUX_GPIO_REG(0u)) / 4u];
    }
    if (addr >= C5_GPIO_PIN_REG(0u) && addr < C5_GPIO_PIN_REG(32u)) {
        return m->gpio_pin_cfg[(addr - C5_GPIO_PIN_REG(0u)) / 4u];
    }
    if (addr >= C5_GPIO_FUNC_IN_SEL_CFG_REG(0u) && addr < C5_GPIO_FUNC_IN_SEL_CFG_REG(32u)) {
        return m->gpio_func_in_sel[(addr - C5_GPIO_FUNC_IN_SEL_CFG_REG(0u)) / 4u];
    }
    if (addr == C5_GPIO_IN_REG)        return m->gpio_in_val;
    if (addr == C5_LEDC_CONF_REG)      return m->ledc_conf;
    if (addr == C5_LEDC_CH0_CONF1_REG) return m->ledc_ch_conf1[0];
    if (addr == C5_LEDC_CH1_CONF1_REG) return m->ledc_ch_conf1[1];
    if (addr == C5_UART0_STATUS_REG) {
        uint32_t st = m->uart0_status;
        if (m->uart0_cts_auto_clear_reads > 0u) {
            m->uart0_cts_auto_clear_reads--;
            if (m->uart0_cts_auto_clear_reads == 0u) {
                m->uart0_status &= ~C5_UART_STATUS_CTSN;
                m->gpio_in_val  &= ~(1u << C5_GPIO_UART0_CTS);
            }
        }
        return st;
    }
    if (addr == C5_UART0_CONF0_SYNC_REG) return m->uart0_conf0;
    if (addr == C5_UART0_REG_UPDATE_REG) {
        m->uart0_reg_update_polls++;
        uint32_t cur = m->uart0_reg_update;
        if ((cur & C5_UART_REG_UPDATE_BIT) != 0u) {
            if (m->uart0_reg_update_auto_clear_reads > 0u) {
                m->uart0_reg_update_auto_clear_reads--;
                if (m->uart0_reg_update_auto_clear_reads == 0u) {
                    m->uart0_reg_update &= ~C5_UART_REG_UPDATE_BIT;
                }
            } else {
                m->uart0_reg_update &= ~C5_UART_REG_UPDATE_BIT;
                cur = m->uart0_reg_update;
            }
        }
        return cur;
    }
    if (addr == C5_SYSTIMER_CONF_REG)           return m->systimer_conf;
    if (addr == C5_SYSTIMER_UNIT0_OP_REG)       return m->systimer_unit0_op;
    if (addr == C5_SYSTIMER_UNIT0_VALUE_HI_REG) return (uint32_t)((m->systimer_latched_ticks_16m >> 32) & 0x000FFFFFu);
    if (addr == C5_SYSTIMER_UNIT0_VALUE_LO_REG) return (uint32_t)(m->systimer_latched_ticks_16m & 0xFFFFFFFFULL);
    if (addr == C5_SPI2_CMD_REG)                     return 0u;
    if (addr == C5_SPI2_W0_REG)                      return m->spi2_w0;
    if (addr == C5_SPI2_DMA_INT_RAW_REG)             return m->spi2_dma_int_raw;
    if (addr == C5_PMU_HP_SLEEP_LP_CK_POWER_REG)     return m->pmu_hp_sleep_lp_ck_power;
    if (addr == C5_LP_AON_GPIO_HOLD0_REG)            return m->lp_aon_gpio_hold0;
    if (addr == C5_LP_CLKRST_LP_CLK_CONF_REG)        return m->lp_clk_conf;
    if (addr == C5_LP_CLKRST_LP_CLK_PO_EN_REG)       return m->lp_clk_po_en;
    if (addr == C5_LP_CLKRST_CLK_TO_HP_REG)          return m->lp_clk_to_hp;
    if (addr == C5_LP_CLKRST_XTAL32K_REG)            return m->lp_xtal32k;
    return 0u;
}

static void mock_c5_bm_wr32(void *user, uint32_t addr, uint32_t val) {
    mock_c5_bm_mmio_t *m = (mock_c5_bm_mmio_t *)user;
    if (addr == C5_PCR_UART0_CONF_REG)                 m->pcr_uart0_conf = val;
    else if (addr == C5_PCR_UART0_SCLK_CONF_REG)       m->pcr_uart0_sclk_conf = val;
    else if (addr == C5_PCR_UART0_PD_CTRL_REG)         m->pcr_uart0_pd_ctrl = val;
    else if (addr == C5_PCR_LEDC_CONF_REG)             m->pcr_ledc_conf = val;
    else if (addr == C5_PCR_LEDC_SCLK_CONF_REG)        m->pcr_ledc_sclk_conf = val;
    else if (addr == C5_PCR_SYSTIMER_CONF_REG)         m->pcr_systimer_conf = val;
    else if (addr == C5_PCR_SYSTIMER_FUNC_CLK_CONF_REG) m->pcr_systimer_func_clk_conf = val;
    else if (addr == C5_PCR_CTRL_32K_CONF_REG)         m->pcr_ctrl_32k_conf = val;
    else if (addr >= C5_IO_MUX_GPIO_REG(0u) && addr < C5_IO_MUX_GPIO_REG(32u)) {
        m->io_mux_gpio[(addr - C5_IO_MUX_GPIO_REG(0u)) / 4u] = val;
    } else if (addr >= C5_GPIO_PIN_REG(0u) && addr < C5_GPIO_PIN_REG(32u)) {
        m->gpio_pin_cfg[(addr - C5_GPIO_PIN_REG(0u)) / 4u] = val;
    } else if (addr >= C5_GPIO_FUNC_IN_SEL_CFG_REG(0u) &&
               addr < C5_GPIO_FUNC_IN_SEL_CFG_REG(32u)) {
        m->gpio_func_in_sel[(addr - C5_GPIO_FUNC_IN_SEL_CFG_REG(0u)) / 4u] = val;
    } else if (addr == C5_GPIO_ENABLE_W1TS_REG)   m->gpio_enable_mask |= val;
    else if (addr == C5_GPIO_ENABLE_W1TC_REG)     m->gpio_enable_mask &= ~val;
    else if (addr == C5_GPIO_OUT_W1TS_REG)        m->gpio_out_mask |= val;
    else if (addr == C5_GPIO_OUT_W1TC_REG) {
        m->gpio_out_mask &= ~val;
        m->gpio_out_w1tc_mask |= val;
    } else if (addr >= C5_GPIO_FUNC_OUT_SEL_CFG_REG(0u) &&
               addr < C5_GPIO_FUNC_OUT_SEL_CFG_REG(32u)) {
        uint32_t pin = (addr - C5_GPIO_FUNC_OUT_SEL_CFG_REG(0u)) / 4u;
        m->gpio_func_out_sel[pin] = val;
    } else if (addr == C5_LEDC_CONF_REG)               m->ledc_conf = val;
    else if (addr == C5_LEDC_TIMER0_CONF_REG)          m->ledc_timer0_conf = val;
    else if (addr == C5_LEDC_CH0_CONF0_REG)            m->ledc_ch_conf0[0] = val;
    else if (addr == C5_LEDC_CH0_HPOINT_REG)           m->ledc_ch_hpoint[0] = val;
    else if (addr == C5_LEDC_CH0_DUTY_REG)             m->ledc_ch_duty[0] = val;
    else if (addr == C5_LEDC_CH0_CONF1_REG)            m->ledc_ch_conf1[0] = val;
    else if (addr == C5_LEDC_CH0_GAMMA_CONF_REG)       m->ledc_ch_gamma_conf[0] = val;
    else if (addr == C5_LEDC_CH0_GAMMA_RANGE0_REG)     m->ledc_ch_gamma_range0[0] = val;
    else if (addr == C5_LEDC_CH1_CONF0_REG)            m->ledc_ch_conf0[1] = val;
    else if (addr == C5_LEDC_CH1_HPOINT_REG)           m->ledc_ch_hpoint[1] = val;
    else if (addr == C5_LEDC_CH1_DUTY_REG)             m->ledc_ch_duty[1] = val;
    else if (addr == C5_LEDC_CH1_CONF1_REG)            m->ledc_ch_conf1[1] = val;
    else if (addr == C5_LEDC_CH1_GAMMA_CONF_REG)       m->ledc_ch_gamma_conf[1] = val;
    else if (addr == C5_LEDC_CH1_GAMMA_RANGE0_REG)     m->ledc_ch_gamma_range0[1] = val;
    else if (addr == C5_UART0_FIFO_REG) {
        m->uart0_last_tx = (uint8_t)(val & 0xFFu);
        m->uart0_tx_count++;
    }
    else if (addr == C5_UART0_CLKDIV_SYNC_REG)         m->uart0_clkdiv = val;
    else if (addr == C5_UART0_CONF0_SYNC_REG)          m->uart0_conf0 = val;
    else if (addr == C5_UART0_REG_UPDATE_REG) {
        m->uart0_reg_update = val;
        if ((val & C5_UART_REG_UPDATE_BIT) != 0u) {
            m->uart0_reg_update_commits++;
            m->uart0_committed_clkdiv = m->uart0_clkdiv;
            m->uart0_committed_conf0  = m->uart0_conf0;
        }
    }
    else if (addr == C5_SYSTIMER_CONF_REG)             m->systimer_conf = val;
    else if (addr == C5_SYSTIMER_UNIT0_OP_REG) {
        if ((val & C5_SYSTIMER_UNIT0_UPDATE) != 0u && m->systimer_model_active) {
            m->systimer_latched_ticks_16m = m->systimer_ticks_16m;
            m->systimer_ticks_16m        += m->systimer_step_per_snapshot;
            m->systimer_unit0_op          = C5_SYSTIMER_UNIT0_VALUE_VALID;
            m->systimer_snapshots++;
        } else {
            m->systimer_unit0_op = 0u;
        }
    }
    else if (addr == C5_SPI2_CMD_REG)                  m->spi2_cmd = val;
    else if (addr == C5_SPI2_W0_REG)                   m->spi2_w0 = val ^ 0x5Au;
    else if (addr == C5_SPI2_SLAVE_REG)                m->spi2_slave = val;
    else if (addr == C5_SPI2_DMA_INT_CLR_REG)          m->spi2_dma_int_raw &= ~val;
    else if (addr == C5_PMU_HP_SLEEP_LP_CK_POWER_REG)  m->pmu_hp_sleep_lp_ck_power = val;
    else if (addr == C5_LP_AON_GPIO_HOLD0_REG)         m->lp_aon_gpio_hold0 = val;
    else if (addr == C5_LP_CLKRST_LP_CLK_CONF_REG)     m->lp_clk_conf = val;
    else if (addr == C5_LP_CLKRST_LP_CLK_PO_EN_REG)    m->lp_clk_po_en = val;
    else if (addr == C5_LP_CLKRST_CLK_TO_HP_REG)       m->lp_clk_to_hp = val;
    else if (addr == C5_LP_CLKRST_XTAL32K_REG)         m->lp_xtal32k = val;
}

static void test_13_new2_underflow_guard_2phase_spi_and_bm_ledc_mmio(void) {
    mock_board_t board;
    board_reset(&board);
    c5_hal_t hal = make_mock_hal(&board);
    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_UART1) == C5_OK &&
          c5_tt_cold_boot_select_tile(&ctx, 17u, 8u, 250u) == C5_OK,
          "Boot TTIHP27a tile 17 for NEW-2 underflow attack test");

    uint8_t begin_1b[10] = {
        0x01u, 0x00u, 0x0Cu, 0xB0u,
        0x01u, 0x00u, 0x00u, 0x00u,
        0x01u, 0x00u
    };
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_BOOK_BEGIN, begin_1b, sizeof(begin_1b)) == C5_OK &&
          board.book_expected_len == 1u,
          "NEW-2: BOOK_BEGIN exp_len=1 accepted");

    uint8_t attack_burst[12] = {
        0x00u, 0x00u,
        0x00u, 0x00u, 0x3Cu, 0x00u,
        'P', 'W', 'N', '!', '\r', '\n'
    };
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_BOOK_BURST256, attack_burst, sizeof(attack_burst)) == C5_ERR_CRC &&
          board.book_bytes_rx == 0u && board.book_chunks_rx == 0u,
          "NEW-2: BOOK_BURST256 (exp_len=1, off=0x3C0000, nbytes=6) strictly rejected with NAK & 0 writes!");

    uint8_t begin_max[10] = {
        0x01u, 0x00u, 0x0Cu, 0xB0u,
        0x00u, 0x00u, 0x1Cu, 0x00u,
        0x01u, 0x00u
    };
    uint8_t straddle_1p75m[6 + 256];
    memset(straddle_1p75m, 0xA5, sizeof(straddle_1p75m));
    straddle_1p75m[0] = 0x00u; straddle_1p75m[1] = 0x00u;
    straddle_1p75m[2] = 0x80u; straddle_1p75m[3] = 0xFFu;
    straddle_1p75m[4] = 0x1Bu; straddle_1p75m[5] = 0x00u;
    CHECK(c5_bridge_send_frame(&ctx, C5_CMD_BOOK_BEGIN, begin_max, sizeof(begin_max)) == C5_OK &&
          c5_bridge_send_frame(&ctx, C5_CMD_BOOK_BURST256, straddle_1p75m, sizeof(straddle_1p75m)) == C5_ERR_CRC &&
          board.book_bytes_rx == 0u && board.book_chunks_rx == 0u,
          "S2 / Opt 9: BOOK_BURST256 (off=0x001BFF80, len=256) straddling 1.75 MiB ceiling 0x00600000 rejected!");

    /* 2-Phase Split-Transaction ESP-Hosted SPI2 Slave Handshake */
    board_reset(&board);
    hal = make_mock_hal(&board);
    CHECK(c5_boot_init(&ctx, &hal, C5_XPORT_SPI) == C5_OK, "Init C5 in SPI companion mode");
    CHECK(c5_esp_hosted_slave_init(&ctx) == C5_OK &&
          ctx.hosted_handshake_high && !ctx.hosted_data_ready_high &&
          pin_level(&board, C5_B1_GPIO_HANDSHAKE) && !pin_level(&board, C5_B1_GPIO_DATA_READY),
          "Slave init asserts HANDSHAKE (GPIO23=1) & clears DATA_READY (GPIO24=0)");

    uint8_t miso_rsp[64];
    uint16_t tx_out_len = 0u;
    CHECK(c5_esp_hosted_slave_tx_rsp(&ctx, miso_rsp, sizeof(miso_rsp), &tx_out_len) == C5_ERR_SYNC_STATE,
          "Phase-2 TX rejected when DATA_READY is LOW");

    uint8_t conn_req_pl[10] = { C5_WIFI_RPC_OP_CONNECT_AP, 5u, 0u, 'B', 'a', 'o', 'A', 'P', 0u, 0u };
    uint8_t mosi_req[32];
    build_esp_hosted_req(mosi_req, C5_ESP_HOSTED_IF_PRIV, 7u, conn_req_pl, 8u, sizeof(mosi_req));
    CHECK(c5_esp_hosted_slave_rx_req(&ctx, mosi_req, sizeof(mosi_req)) == C5_OK &&
          !ctx.hosted_handshake_high && ctx.hosted_data_ready_high &&
          !pin_level(&board, C5_B1_GPIO_HANDSHAKE) && pin_level(&board, C5_B1_GPIO_DATA_READY) &&
          ctx.hosted_tx_dma_len == (C5_ESP_HOSTED_HDR_SIZE + 6u),
          "Phase-1 RX staged 18B RSP, dropped HANDSHAKE=0 & asserted DATA_READY=1 (-> PF1 wake!)");

    CHECK(c5_esp_hosted_slave_tx_rsp(&ctx, miso_rsp, sizeof(miso_rsp), &tx_out_len) == C5_OK &&
          tx_out_len == 18u && miso_rsp[12] == C5_WIFI_RPC_STATUS_OK &&
          ctx.hosted_handshake_high && !ctx.hosted_data_ready_high &&
          pin_level(&board, C5_B1_GPIO_HANDSHAKE) && !pin_level(&board, C5_B1_GPIO_DATA_READY),
          "Phase-2 TX clocked out valid RSP, dropped DATA_READY=0 & re-asserted HANDSHAKE=1!");

    /* Bare-Metal ESP32-C5 LEDC PCR / GPIO Matrix / DUTY_START MMIO Verification */
    mock_c5_bm_mmio_t mmio;
    memset(&mmio, 0, sizeof(mmio));
    mmio.pcr_ledc_conf = C5_PCR_LEDC_RST_EN;
    c5_bm_set_host_mmio_hooks(mock_c5_bm_rd32, mock_c5_bm_wr32, &mmio);

    c5_hal_t bm_hal;
    c5_hal_init_baremetal(&bm_hal);
    bm_hal.ledc_set_duty10(NULL, 0u, C5_GPIO_FL_COOL_PWM, 325u, 25000u);
    bm_hal.ledc_set_duty10(NULL, 1u, C5_GPIO_FL_WARM_PWM, 512u, 25000u);

    CHECK((mmio.pcr_ledc_conf & C5_PCR_LEDC_CLK_EN) == C5_PCR_LEDC_CLK_EN &&
          (mmio.pcr_ledc_conf & C5_PCR_LEDC_RST_EN) == 0u &&
          (mmio.pcr_ledc_sclk_conf & C5_PCR_LEDC_SCLK_EN) == C5_PCR_LEDC_SCLK_EN &&
          (mmio.pcr_ledc_sclk_conf & C5_PCR_LEDC_SCLK_SEL_MASK) == C5_PCR_LEDC_SCLK_SEL_XTAL,
          "PCR_LEDC_CONF_REG (0x60096048) & PCR_LEDC_SCLK_CONF_REG (0x6009604C) configured!");
    CHECK(mmio.gpio_func_out_sel[C5_GPIO_FL_COOL_PWM] == C5_LEDC_LS_SIG_OUT0_IDX &&
          mmio.gpio_func_out_sel[C5_GPIO_FL_WARM_PWM] == C5_LEDC_LS_SIG_OUT1_IDX &&
          (mmio.gpio_enable_mask & ((1u << C5_GPIO_FL_COOL_PWM) | (1u << C5_GPIO_FL_WARM_PWM))) ==
              ((1u << C5_GPIO_FL_COOL_PWM) | (1u << C5_GPIO_FL_WARM_PWM)),
          "GPIO_FUNC8/9_OUT_SEL_CFG_REG (+0xAD4) routed LEDC_LS_SIG_OUT0/1 (0/1) + ENABLE_W1TS!");
    CHECK(mmio.ledc_ch_duty[0] == (325u << 4) && mmio.ledc_ch_duty[1] == (512u << 4) &&
          (mmio.ledc_ch_conf1[0] & C5_LEDC_CH_CONF1_DUTY_START) != 0u &&
          (mmio.ledc_ch_conf1[1] & C5_LEDC_CH_CONF1_DUTY_START) != 0u,
          "LEDC_CH0/1_DUTY_REG == (duty10 << 4) & CONF1_REG |= DUTY_START (BIT(31))!");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_13_new2_underflow_guard_2phase_spi_and_bm_ledc_mmio\n");
}

static void test_14_baremetal_fail_closed_no_radio(void) {
    mock_c5_bm_mmio_t mmio;
    memset(&mmio, 0, sizeof(mmio));
    c5_bm_set_host_mmio_hooks(mock_c5_bm_rd32, mock_c5_bm_wr32, &mmio);

    c5_boot_ctx_t ctx;
    CHECK(c5_boot_init(&ctx, NULL, C5_XPORT_SPI) == C5_OK, "Bare-metal c5_boot_init");
    CHECK(c5_hal_bind_espidf_radio(&ctx.hal) == C5_ERR_NO_RADIO,
          "Standalone c5_hal_bind_espidf_radio returns C5_ERR_NO_RADIO (-19)");
    CHECK(ctx.hal.wifi_connect == NULL && ctx.hal.wifi_disconnect == NULL &&
          ctx.hal.wifi_get_ipv4 == NULL && ctx.hal.ble_adv_start == NULL &&
          ctx.hal.ble_adv_stop == NULL && ctx.hal.i2c_write == NULL &&
          ctx.hal.i2c_write_read == NULL,
          "All radio & I2C0 master callbacks remain NULL in standalone Rev K bare-metal build");
    CHECK(!ctx.wifi_connected && !ctx.hosted_book_populated && ctx.wifi_band_ghz == 0u &&
          ctx.hosted_sta_ipv4[0] == 0u && ctx.hosted_sta_ipv4[1] == 0u &&
          ctx.hosted_sta_ipv4[2] == 0u && ctx.hosted_sta_ipv4[3] == 0u,
          "Zero fake IPv4 (0.0.0.0) & zero pre-populated book stage at init");

    CHECK(c5_sync_start_wifi(&ctx, "Lab-5G-AX", "wpa3", 5u) == C5_ERR_NO_RADIO &&
          ctx.sync_state == C5_SYNC_IDLE && !ctx.wifi_connected,
          "c5_sync_start_wifi fails closed with C5_ERR_NO_RADIO");
    CHECK(c5_sync_start_ble(&ctx, "TTInk-X4P") == C5_ERR_NO_RADIO &&
          ctx.sync_state == C5_SYNC_IDLE,
          "c5_sync_start_ble fails closed with C5_ERR_NO_RADIO");

    char reply[128];
    CHECK(c5_console_handle_line(&ctx, "sync wifi", reply, sizeof(reply)) == C5_ERR_NO_RADIO &&
          strstr(reply, "ERR no_radio") != NULL,
          "Console 'sync wifi' fails closed with 'ERR no_radio'");
    CHECK(c5_console_handle_line(&ctx, "sync ble", reply, sizeof(reply)) == C5_ERR_NO_RADIO &&
          strstr(reply, "ERR no_radio") != NULL,
          "Console 'sync ble' fails closed with 'ERR no_radio'");

    uint8_t conn_pl[16] = { ESP_HOSTED_CMD_CONNECT_AP, 5u, 4u, 'B', 'a', 'o', 'A', 'P', 'p', 'a', 's', 's' };
    uint8_t mosi[64];
    uint8_t miso[64];
    build_esp_hosted_req(mosi, C5_ESP_HOSTED_IF_PRIV, 1u, conn_pl, 12u, 32u);
    CHECK(c5_esp_hosted_handle_spi_frame(&ctx, mosi, miso, 32u) == C5_OK &&
          miso[12] == ESP_HOSTED_STATUS_NO_RADIO && miso[13] == 0u &&
          miso[14] == 0u && miso[15] == 0u && miso[16] == 0u && miso[17] == 0u,
          "CONNECT_AP returned ESP_HOSTED_STATUS_NO_RADIO (0x13), band=0, IP=0.0.0.0!");

    uint8_t fetch_pl[11] = { ESP_HOSTED_CMD_FETCH_BOOK_CHUNK, 1u, 0u, 0u, 0u, 0u, 0u, 0u, 0u, 240u, 0u };
    build_esp_hosted_req(mosi, C5_ESP_HOSTED_IF_PRIV, 2u, fetch_pl, sizeof(fetch_pl), 48u);
    CHECK(c5_esp_hosted_handle_spi_frame(&ctx, mosi, miso, 48u) == C5_OK &&
          miso[12] == ESP_HOSTED_STATUS_NO_RADIO && miso[14] == 0u && miso[15] == 0u,
          "FETCH_BOOK_CHUNK returned ESP_HOSTED_STATUS_NO_RADIO (0x13) & chunk_len=0!");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_14_baremetal_fail_closed_no_radio\n");
}

typedef struct {
    uint32_t timg_wdtconfig0[2];
    uint32_t timg_wdt_wkey[2];
    uint32_t timg_feed_count[2];
    uint32_t timg_update_pulses[2];
    uint32_t lp_wdt_config0;
    uint32_t lp_wdt_wkey;
    uint32_t lp_wdt_feed_count;
    uint32_t lp_swd_config;
    uint32_t lp_swd_wkey;
    uint32_t lp_swd_feed_count;
    uint32_t locked_write_violations;
    mock_c5_bm_mmio_t periph;
} mock_c5_wdt_and_soc_t;

static uint32_t mock_wdt_soc_rd32(void *user, uint32_t addr) {
    mock_c5_wdt_and_soc_t *s = (mock_c5_wdt_and_soc_t *)user;
    if (addr == C5_TIMG0_WDTCONFIG0_REG)    return s->timg_wdtconfig0[0];
    if (addr == C5_TIMG0_WDTWPROTECT_REG)   return s->timg_wdt_wkey[0];
    if (addr == C5_TIMG1_WDTCONFIG0_REG)    return s->timg_wdtconfig0[1];
    if (addr == C5_TIMG1_WDTWPROTECT_REG)   return s->timg_wdt_wkey[1];
    if (addr == C5_LP_WDT_CONFIG0_REG)      return s->lp_wdt_config0;
    if (addr == C5_LP_WDT_WPROTECT_REG)     return s->lp_wdt_wkey;
    if (addr == C5_LP_WDT_SWD_CONFIG_REG)   return s->lp_swd_config;
    if (addr == C5_LP_WDT_SWD_WPROTECT_REG) return s->lp_swd_wkey;
    return mock_c5_bm_rd32(&s->periph, addr);
}

static void mock_wdt_soc_wr32(void *user, uint32_t addr, uint32_t val) {
    mock_c5_wdt_and_soc_t *s = (mock_c5_wdt_and_soc_t *)user;
    if (addr == C5_TIMG0_WDTWPROTECT_REG) { s->timg_wdt_wkey[0] = val; return; }
    if (addr == C5_TIMG0_WDTCONFIG0_REG) {
        if (s->timg_wdt_wkey[0] != C5_WDT_WKEY_VALUE) { s->locked_write_violations++; return; }
        if ((val & C5_TIMG_WDT_CONF_UPDATE_EN) != 0u) s->timg_update_pulses[0]++;
        s->timg_wdtconfig0[0] = val & ~C5_TIMG_WDT_CONF_UPDATE_EN;
        return;
    }
    if (addr == C5_TIMG0_WDTFEED_REG) {
        if (s->timg_wdt_wkey[0] != C5_WDT_WKEY_VALUE) { s->locked_write_violations++; return; }
        s->timg_feed_count[0]++;
        return;
    }
    if (addr == C5_TIMG1_WDTWPROTECT_REG) { s->timg_wdt_wkey[1] = val; return; }
    if (addr == C5_TIMG1_WDTCONFIG0_REG) {
        if (s->timg_wdt_wkey[1] != C5_WDT_WKEY_VALUE) { s->locked_write_violations++; return; }
        if ((val & C5_TIMG_WDT_CONF_UPDATE_EN) != 0u) s->timg_update_pulses[1]++;
        s->timg_wdtconfig0[1] = val & ~C5_TIMG_WDT_CONF_UPDATE_EN;
        return;
    }
    if (addr == C5_TIMG1_WDTFEED_REG) {
        if (s->timg_wdt_wkey[1] != C5_WDT_WKEY_VALUE) { s->locked_write_violations++; return; }
        s->timg_feed_count[1]++;
        return;
    }
    if (addr == C5_LP_WDT_WPROTECT_REG) { s->lp_wdt_wkey = val; return; }
    if (addr == C5_LP_WDT_CONFIG0_REG) {
        if (s->lp_wdt_wkey != C5_WDT_WKEY_VALUE) { s->locked_write_violations++; return; }
        s->lp_wdt_config0 = val;
        return;
    }
    if (addr == C5_LP_WDT_FEED_REG) {
        if (s->lp_wdt_wkey != C5_WDT_WKEY_VALUE) { s->locked_write_violations++; return; }
        if ((val & C5_LP_WDT_RTC_FEED_BIT) != 0u) s->lp_wdt_feed_count++;
        return;
    }
    if (addr == C5_LP_WDT_SWD_WPROTECT_REG) { s->lp_swd_wkey = val; return; }
    if (addr == C5_LP_WDT_SWD_CONFIG_REG) {
        if (s->lp_swd_wkey != C5_LP_WDT_SWD_WKEY_VALUE) { s->locked_write_violations++; return; }
        if ((val & C5_LP_WDT_SWD_FEED_BIT) != 0u) s->lp_swd_feed_count++;
        s->lp_swd_config = val & ~C5_LP_WDT_SWD_FEED_BIT;
        return;
    }
    mock_c5_bm_wr32(&s->periph, addr, val);
}

static void test_15_esp32c5_official_reg_map_and_hw_wdt(void) {
    CHECK(C5_MMIO_UART0_BASE == 0x60000000u && C5_MMIO_UART1_BASE == 0x60001000u &&
          C5_MMIO_SPIMEM0_BASE == 0x60002000u && C5_MMIO_SPIMEM1_BASE == 0x60003000u &&
          C5_MMIO_I2C0_BASE == 0x60004000u && C5_MMIO_LEDC_BASE == 0x60007000u &&
          C5_MMIO_TIMG0_BASE == 0x60008000u && C5_MMIO_TIMG1_BASE == 0x60009000u &&
          C5_MMIO_SYSTIMER_BASE == 0x6000A000u && C5_MMIO_USB_JTAG_BASE == 0x6000F000u &&
          C5_MMIO_SPI2_BASE == 0x60081000u && C5_MMIO_IO_MUX_BASE == 0x60090000u &&
          C5_MMIO_GPIO_BASE == 0x60091000u && C5_MMIO_PCR_BASE == 0x60096000u &&
          C5_MMIO_LP_CLKRST_BASE == 0x600B0400u && C5_MMIO_LP_WDT_BASE == 0x600B1C00u,
          "Official ESP32-C5 reg_base.h peripheral base addresses (incl. LP_CLKRST 0x600B0400) match 1:1");

    mock_c5_wdt_and_soc_t sim;
    memset(&sim, 0, sizeof(sim));
    sim.timg_wdtconfig0[0] = C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN;
    sim.timg_wdtconfig0[1] = C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN;
    sim.lp_wdt_config0     = C5_LP_WDT_FLASHBOOT_MOD_EN | C5_LP_WDT_EN;
    sim.periph.gpio_in_val = (1u << C5_GPIO_SD_MISO);
    c5_bm_set_host_mmio_hooks(mock_wdt_soc_rd32, mock_wdt_soc_wr32, &sim);

    c5_wdt_early_init();
    CHECK(sim.locked_write_violations == 0u &&
          (sim.timg_wdtconfig0[0] & (C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN)) == 0u &&
          (sim.timg_wdtconfig0[1] & (C5_TIMG_WDT_FLASHBOOT_MOD_EN | C5_TIMG_WDT_EN)) == 0u &&
          (sim.lp_wdt_config0 & (C5_LP_WDT_FLASHBOOT_MOD_EN | C5_LP_WDT_EN)) == 0u &&
          (sim.lp_swd_config & C5_LP_WDT_SWD_AUTO_FEED_EN) == C5_LP_WDT_SWD_AUTO_FEED_EN,
          "TIMG0/1 MWDT & LP_WDT RWDT disarmed, SWD_AUTO_FEED_EN enabled, 0 lock violations");

    c5_hal_t bm_hal;
    c5_hal_init_baremetal(&bm_hal);
    c5_wdt_feed();
    bm_hal.delay_ms(NULL, 3u);
    CHECK(sim.locked_write_violations == 0u &&
          sim.timg_feed_count[0] == 5u && sim.lp_wdt_feed_count == 5u && sim.lp_swd_feed_count == 5u,
          "Periodic c5_wdt_feed() & multi-ms delay deterministically feed & re-lock all 4 WDTs");

    bm_hal.gpio_config(NULL, C5_GPIO_SD_CLK_ENA_D, true, false);
    bm_hal.gpio_write(NULL, C5_GPIO_SD_CLK_ENA_D, true);
    CHECK(((sim.periph.io_mux_gpio[C5_GPIO_SD_CLK_ENA_D] >> C5_IO_MUX_MCU_SEL_S) & 0x7u) == C5_IO_MUX_PIN_FUNC_GPIO &&
          sim.periph.gpio_func_out_sel[C5_GPIO_SD_CLK_ENA_D] == C5_GPIO_FUNC_SIMPLE_GPIO_OUT &&
          (sim.periph.gpio_enable_mask & (1u << C5_GPIO_SD_CLK_ENA_D)) != 0u &&
          (sim.periph.gpio_out_mask & (1u << C5_GPIO_SD_CLK_ENA_D)) != 0u &&
          bm_hal.gpio_read(NULL, C5_GPIO_SD_MISO),
          "Bare-metal IO_MUX (GPIO25), GPIO_FUNC25_OUT_SEL, ENABLE_W1TS & IN verified");

    c5_bm_set_host_mmio_hooks(NULL, NULL, NULL);
    g_passed++;
    printf("  [PASS] test_15_esp32c5_official_reg_map_and_hw_wdt\n");
}


#include "test_c5_tt_boot_mux_part2.inc"
