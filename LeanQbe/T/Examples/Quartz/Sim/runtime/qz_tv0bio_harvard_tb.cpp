/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * TV0Bio-Harvard (`tt_um_tv0bio_harvard`) QuartzSim Signoff & Benchmark Harness
 * Mirrors `TinySilicon/tools/tb_tv0bio_harvard.sv` cycle-for-cycle against `qz_sim_abi.h`
 * + `qz_sram_ihp.hpp` (`RM_IHPSG13_1P_256x32_c2_bm_bist` behavioral / 'x-init 4-state SRAM):
 *   - Part 0: Immediate T2 tri-state safety check (`rst_n=0` & `ena=0` -> `uio_oe == 0`)
 *   - Part 1: 32-phase `RST360` async-reset + partial-reset subset audit (`128/128` phases
 *     across Flash 0x03 fetch, short-pulse, WFE sleep, and active PSRAM, powered by O(1)
 *     `qz_snapshot` / `qz_restore` + `qz_apply_async_resets_mask`)
 *   - Part 2: Full Stages 1-11 Flash XIP + UART RX + WFE pin-wake + Raw SPI Modes 0-3 +
 *     SafeGuard fault + WDT warm-reset recovery (`71,641` cycles, live T2/T4/R1/R6/R7/SRAM checks)
 *   - Part 3: All-4 `bootPort` straps (`00`, `01`, `10`, `11` SRAM-free Safe-Boot)
 *   - Part 4: Raw simulation throughput benchmark (`MHz` / `Mcycles/s`)
 */

#include "qz_sim_abi.h"
#include "qz_sram_ihp.hpp"

#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace {

struct DutPins {
  uint32_t ui_in;
  uint32_t uio_in;
  uint32_t ena;
  uint32_t rst_n;
  uint32_t sram_dout;

  uint32_t uo_out;
  uint32_t uio_out;
  uint32_t uio_oe;
  uint32_t sram_men;
  uint32_t sram_wen;
  uint32_t sram_ren;
  uint32_t sram_addr;
  uint32_t sram_din;
  uint32_t sram_bm;
  uint32_t sram_dly;
  uint32_t sram_bist_en;
  uint32_t sram_bist_men;
  uint32_t sram_bist_wen;
  uint32_t sram_bist_ren;
};

uint32_t must_find(void* ctx, const char* name) {
  int32_t id = qz_find_signal(ctx, name);
  if (id < 0) {
    std::fprintf(stderr, "FATAL: signal '%s' not found in QuartzSim model!\n", name);
    std::exit(2);
  }
  return (uint32_t)id;
}

DutPins bind_pins(void* ctx) {
  DutPins p{};
  p.ui_in         = must_find(ctx, "ui_in");
  p.uio_in        = must_find(ctx, "uio_in");
  p.ena           = must_find(ctx, "ena");
  p.rst_n         = must_find(ctx, "rst_n");
  p.sram_dout     = must_find(ctx, "sram_dout");
  p.uo_out        = must_find(ctx, "uo_out");
  p.uio_out       = must_find(ctx, "uio_out");
  p.uio_oe        = must_find(ctx, "uio_oe");
  p.sram_men      = must_find(ctx, "sram_men");
  p.sram_wen      = must_find(ctx, "sram_wen");
  p.sram_ren      = must_find(ctx, "sram_ren");
  p.sram_addr     = must_find(ctx, "sram_addr");
  p.sram_din      = must_find(ctx, "sram_din");
  p.sram_bm       = must_find(ctx, "sram_bm");
  p.sram_dly      = must_find(ctx, "sram_dly");
  p.sram_bist_en  = must_find(ctx, "sram_bist_en");
  p.sram_bist_men = must_find(ctx, "sram_bist_men");
  p.sram_bist_wen = must_find(ctx, "sram_bist_wen");
  p.sram_bist_ren = must_find(ctx, "sram_bist_ren");
  return p;
}

inline uint64_t get_u64(const void* ctx, uint32_t sig) {
  uint64_t v = 0;
  qz_get_bits(ctx, sig, &v);
  return v;
}

inline uint64_t get_x64(const void* ctx, uint32_t sig) {
  uint64_t x = 0;
  qz_get_xmask(ctx, sig, &x);
  return x;
}

inline void set_u64(void* ctx, uint32_t sig, uint64_t v) {
  qz_set_bits(ctx, sig, &v);
}

inline void set_x64(void* ctx, uint32_t sig, uint64_t x) {
  qz_set_xmask(ctx, sig, &x);
}

bool load_verilog_hex(const std::string& path, uint8_t* mem, size_t cap) {
  std::memset(mem, 0, cap);
  std::ifstream ifs(path);
  if (!ifs) return false;
  std::string tok;
  size_t addr = 0;
  while (ifs >> tok) {
    if (tok.empty()) continue;
    if (tok[0] == '@') {
      addr = std::stoul(tok.substr(1), nullptr, 16);
    } else {
      uint8_t b = (uint8_t)std::stoul(tok, nullptr, 16);
      if (addr < cap) mem[addr] = b;
      ++addr;
    }
  }
  return true;
}

void must_load_hex(const std::string& path, uint8_t* mem, size_t cap) {
  if (!load_verilog_hex(path, mem, cap)) {
    std::fprintf(stderr, "FATAL: failed to load Verilog hex '%s'\n", path.c_str());
    std::exit(2);
  }
}

struct Tv0Board {
  void*                     ctx = nullptr;
  DutPins                   p{};
  bool                      is_4state = false;
  uint64_t                  all_dom_mask = 1ULL;
  qz::IhpSram1pModel<8, 32> sram{};

  uint8_t  flash_mem[8192]{};
  uint8_t  psram_mem[4096]{};

  uint8_t  tb_boot_mode = 0;
  uint8_t  ui_in_drv = 0x12;
  bool     ena = true;
  bool     rst_n = false;
  bool     raw_spi_phase = false;
  bool     monitors_en = false;

  /* Flash state */
  uint8_t  flash_sd_out = 0;
  bool     flash_sd_oe = false;
  int      fl_cnt = 0;
  uint8_t  fl_cmd = 0;
  uint32_t fl_addr = 0;
  bool     prev_flash_cs_n = true;
  bool     prev_qspi_sck = false;

  /* PSRAM state */
  uint8_t  psram_sd_out = 0;
  bool     psram_sd_oe = false;
  int      ps_cnt = 0;
  uint8_t  ps_cmd = 0;
  uint8_t  ps_wbuf = 0;
  uint32_t ps_addr = 0;
  bool     prev_psram_cs_n = true;

  /* Raw SPI Modes 0-3 responder */
  uint8_t  spi_cap_bytes[5]{};
  bool     spi_cap_idle[5]{};
  uint8_t  spi_miso_resp[5] = {0x5A, 0xC3, 0xA5, 0x3C, 0x96};
  int      spi_cap_cnt = 0;
  int      spi_bit_cnt = 0;
  uint8_t  spi_sr = 0;
  bool     prev_spi_sck = false;
  bool     prev_spi_cs = true;
  bool     raw_miso_bit = false;

  /* Counters & Monitors */
  int stat_fl_03_txns = 0;
  int stat_fl_eb_txns = 0;
  int stat_ps_rd = 0;
  int stat_ps_wr = 0;
  int err_t4_flash_cmd = 0;
  int err_r1_mode = 0;
  int err_r6_fight = 0;
  int err_x_pin = 0;
  int err_r7_mutex = 0;
  int err_r6_desel = 0;
  int cs_hi_gap = 100;
  bool prev_any_cs = false;

  struct BoardSnap {
    std::vector<uint8_t>             dut_buf;
    qz::IhpSram1pModel<8, 32>::State sram_st;
  };

  void init(void* c) {
    ctx = c;
    p = bind_pins(c);
    is_4state = (qz_is_4state(c) != 0);
    uint32_t nd = qz_num_domains(c);
    all_dom_mask = (nd >= 64U) ? ~UINT64_C(0) : ((UINT64_C(1) << nd) - UINT64_C(1));
    reset_periphs();
  }

  void reset_periphs() {
    flash_sd_out = 0; flash_sd_oe = false; fl_cnt = 0; fl_cmd = 0; fl_addr = 0;
    prev_flash_cs_n = true; prev_qspi_sck = false;
    psram_sd_out = 0; psram_sd_oe = false; ps_cnt = 0; ps_cmd = 0; ps_wbuf = 0; ps_addr = 0;
    prev_psram_cs_n = true;
    std::memset(spi_cap_bytes, 0, sizeof(spi_cap_bytes));
    std::memset(spi_cap_idle, 0, sizeof(spi_cap_idle));
    spi_cap_cnt = 0; spi_bit_cnt = 0; spi_sr = 0;
    prev_spi_sck = false; prev_spi_cs = true; raw_miso_bit = false;
    cs_hi_gap = 100; prev_any_cs = false;
    if (is_4state) sram.init_all_x();
    else sram.init_random(0xC0FFEE123456789ULL);
  }

  void clear_stats() {
    stat_fl_03_txns = 0; stat_fl_eb_txns = 0;
    stat_ps_rd = 0; stat_ps_wr = 0;
    err_t4_flash_cmd = 0; err_r1_mode = 0; err_r6_fight = 0;
    err_x_pin = 0; err_r7_mutex = 0; err_r6_desel = 0;
  }

  /* Decode external TT pins matching tb_tv0bio_harvard.sv L79-102 */
  void decode_bus(uint8_t uo, uint8_t uio_o, uint8_t uio_e,
                  bool& flash_cs_n, bool& psram_cs_n, bool& cs2_n, bool& spi_sck,
                  uint8_t& master_sd, uint8_t& master_sd_oe) const {
    bool stock = (tb_boot_mode == 0 || tb_boot_mode == 3);
    auto bit = [](uint8_t v, int b) -> bool { return ((v >> b) & 1U) != 0; };
    flash_cs_n = stock ? (bit(uio_e, 0) ? bit(uio_o, 0) : true) : bit(uo, 0);
    psram_cs_n = stock ? (bit(uio_e, 6) ? bit(uio_o, 6) : true) : bit(uo, 2);
    cs2_n      = stock ? (bit(uio_e, 7) ? bit(uio_o, 7) : true) : true;
    spi_sck    = stock ? (bit(uio_e, 3) ? bit(uio_o, 3) : false) : bit(uo, 1);

    if (stock) {
      uint8_t b3 = (bit(uio_e, 5) ? bit(uio_o, 5) : true) ? 8U : 0U;
      uint8_t b2 = (bit(uio_e, 4) ? bit(uio_o, 4) : true) ? 4U : 0U;
      uint8_t b1 = (bit(uio_e, 2) ? bit(uio_o, 2) : false) ? 2U : 0U;
      uint8_t b0 = (bit(uio_e, 1) ? bit(uio_o, 1) : false) ? 1U : 0U;
      master_sd = b3 | b2 | b1 | b0;
      master_sd_oe = ((bit(uio_e, 5) ? 8U : 0U) | (bit(uio_e, 4) ? 4U : 0U) |
                      (bit(uio_e, 2) ? 2U : 0U) | (bit(uio_e, 1) ? 1U : 0U));
    } else if (tb_boot_mode == 1) {
      uint8_t b3 = (bit(uio_e, 3) ? bit(uio_o, 3) : true) ? 8U : 0U;
      uint8_t b2 = (bit(uio_e, 2) ? bit(uio_o, 2) : true) ? 4U : 0U;
      uint8_t b1 = (bit(uio_e, 1) ? bit(uio_o, 1) : false) ? 2U : 0U;
      uint8_t b0 = (bit(uio_e, 0) ? bit(uio_o, 0) : false) ? 1U : 0U;
      master_sd = b3 | b2 | b1 | b0;
      master_sd_oe = uio_e & 0xFU;
    } else {
      master_sd = 0xCU | (bit(uo, 3) ? 1U : 0U);
      master_sd_oe = 0x1U;
    }
  }

  void sync_inputs_and_comb() {
    uint8_t uo = (uint8_t)get_u64(ctx, p.uo_out);
    uint8_t uio_o = (uint8_t)get_u64(ctx, p.uio_out);
    uint8_t uio_e = (uint8_t)get_u64(ctx, p.uio_oe);
    bool flash_cs_n, psram_cs_n, cs2_n, spi_sck;
    uint8_t master_sd, master_sd_oe;
    decode_bus(uo, uio_o, uio_e, flash_cs_n, psram_cs_n, cs2_n, spi_sck,
               master_sd, master_sd_oe);

    bool raw_cs_n = (spi_cap_cnt < 4) ? cs2_n : psram_cs_n;
    bool raw_miso_out = (spi_cap_cnt < 5)
        ? ((spi_bit_cnt == 0) ? (((spi_miso_resp[spi_cap_cnt] >> 7) & 1U) != 0) : raw_miso_bit)
        : false;
    uint8_t slave_sd = 0;
    if (!flash_cs_n && flash_sd_oe) slave_sd = flash_sd_out;
    else if (!psram_cs_n && psram_sd_oe && !raw_spi_phase) slave_sd = psram_sd_out;
    else if (raw_spi_phase && !raw_cs_n) slave_sd = raw_miso_out ? 2U : 0U;

    uint8_t ui_val = (tb_boot_mode == 2)
        ? ((ui_in_drv & 0xFEU) | ((slave_sd >> 1) & 1U))
        : ui_in_drv;
    uint8_t uio_val = 0;
    bool stock = (tb_boot_mode == 0 || tb_boot_mode == 3);
    if (stock) {
      uio_val |= ((slave_sd >> 0) & 1U) << 1;
      uio_val |= ((slave_sd >> 1) & 1U) << 2;
      uio_val |= ((slave_sd >> 2) & 1U) << 4;
      uio_val |= ((slave_sd >> 3) & 1U) << 5;
    } else if (tb_boot_mode == 1) {
      uio_val = slave_sd & 0xFU;
    }

    set_u64(ctx, p.ui_in, ui_val);
    set_u64(ctx, p.uio_in, uio_val);
    set_u64(ctx, p.ena, ena ? 1ULL : 0ULL);
    set_u64(ctx, p.rst_n, rst_n ? 1ULL : 0ULL);
    set_u64(ctx, p.sram_dout, sram.st.dout_v);
    if (is_4state) {
      set_x64(ctx, p.ui_in, 0);
      set_x64(ctx, p.uio_in, 0);
      set_x64(ctx, p.ena, 0);
      set_x64(ctx, p.rst_n, 0);
      set_x64(ctx, p.sram_dout, sram.st.dout_x);
    }
    qz_eval_comb(ctx);
  }

  void set_rst_n(bool v, const uint64_t* mask = nullptr, uint32_t nw = 0) {
    rst_n = v;
    if (!rst_n) {
      fl_cnt = 0; flash_sd_oe = false;
      ps_cnt = 0; psram_sd_oe = false;
    }
    sync_inputs_and_comb();
    if (!rst_n) {
      if (mask) qz_apply_async_resets_mask(ctx, mask, nw);
      else qz_apply_async_resets(ctx);
      sync_inputs_and_comb();
    }
  }

  void update_qspi_edges() {
    uint8_t uo = (uint8_t)get_u64(ctx, p.uo_out);
    uint8_t uio_o = (uint8_t)get_u64(ctx, p.uio_out);
    uint8_t uio_e = (uint8_t)get_u64(ctx, p.uio_oe);
    bool flash_cs_n, psram_cs_n, cs2_n, spi_sck;
    uint8_t master_sd, master_sd_oe;
    decode_bus(uo, uio_o, uio_e, flash_cs_n, psram_cs_n, cs2_n, spi_sck,
               master_sd, master_sd_oe);
    bool stock = (tb_boot_mode == 0 || tb_boot_mode == 3);

    if (!rst_n || flash_cs_n) {
      fl_cnt = 0;
      flash_sd_oe = false;
    }
    if (!rst_n || psram_cs_n) {
      ps_cnt = 0;
      psram_sd_oe = false;
    }

    bool pos_sck = (!prev_qspi_sck && spi_sck);
    bool neg_sck = (prev_qspi_sck && !spi_sck);

    /* Flash posedge SCK */
    if (pos_sck && rst_n && !flash_cs_n) {
      if (flash_sd_oe && tb_boot_mode != 2) {
        if ((fl_cmd == 0xEB && master_sd_oe != 0) ||
            (fl_cmd == 0x03 && ((master_sd_oe >> 1) & 1U) != 0)) {
          ++err_r6_fight;
        }
        if (fl_cmd == 0x03 && stock &&
            (((master_sd_oe >> 2) & 3U) != 3U || ((master_sd >> 2) & 3U) != 3U)) {
          ++err_r6_fight;
        }
      }
      if (fl_cnt < 8) {
        fl_cmd = (uint8_t)((fl_cmd << 1) | (master_sd & 1U));
        if (fl_cnt == 7) {
          if (fl_cmd == 0x03) ++stat_fl_03_txns;
          else if (fl_cmd == 0xEB) ++stat_fl_eb_txns;
          else ++err_t4_flash_cmd;
        }
        ++fl_cnt;
      } else if (fl_cmd == 0x03) {
        if (fl_cnt < 32) fl_addr = ((fl_addr << 1) | (master_sd & 1U)) & 0xFFFFFFU;
        ++fl_cnt;
      } else if (fl_cmd == 0xEB) {
        if (fl_cnt < 14) fl_addr = ((fl_addr << 4) | (master_sd & 0xFU)) & 0xFFFFFFU;
        else if (fl_cnt == 14 || fl_cnt == 15) {
          if (master_sd != 0xFU || master_sd_oe != 0xFU) ++err_r1_mode;
        } else if (fl_cnt >= 16 && fl_cnt <= 19) {
          if (master_sd_oe != 0U) ++err_r6_fight;
        }
        ++fl_cnt;
      }
    }

    /* Flash negedge SCK */
    if (neg_sck && rst_n && !flash_cs_n) {
      if (fl_cmd == 0x03 && fl_cnt >= 32) {
        int fl_bit = (fl_cnt - 32) % 8;
        uint8_t b = flash_mem[(fl_addr + (uint32_t)((fl_cnt - 32) / 8)) & 0x1FFFU];
        flash_sd_oe = true;
        flash_sd_out = (uint8_t)(((b >> (7 - fl_bit)) & 1U) << 1);
      } else if (fl_cmd == 0xEB && fl_cnt >= 20) {
        uint8_t b = flash_mem[(fl_addr + (uint32_t)((fl_cnt - 20) / 2)) & 0x1FFFU];
        flash_sd_oe = true;
        flash_sd_out = (((fl_cnt - 20) & 1) != 0) ? (b & 0xFU) : ((b >> 4) & 0xFU);
      } else {
        flash_sd_oe = false;
      }
    }

    /* PSRAM posedge SCK */
    if (pos_sck && rst_n && !psram_cs_n && !raw_spi_phase) {
      if (psram_sd_oe &&
          ((ps_cmd == 0xEB && master_sd_oe != 0) ||
           (ps_cmd == 0x03 && ((master_sd_oe >> 1) & 1U) != 0))) {
        ++err_r6_fight;
      }
      if (ps_cnt < 8) {
        ps_cmd = (uint8_t)((ps_cmd << 1) | (master_sd & 1U));
        ++ps_cnt;
      } else if (ps_cmd == 0x02) {
        if (ps_cnt < 32) ps_addr = ((ps_addr << 1) | (master_sd & 1U)) & 0xFFFFFFU;
        else {
          ps_wbuf = (uint8_t)((ps_wbuf << 1) | (master_sd & 1U));
          if (((ps_cnt - 32) % 8) == 7) {
            psram_mem[(ps_addr + (uint32_t)((ps_cnt - 32) / 8)) & 0xFFFU] = ps_wbuf;
            ++stat_ps_wr;
          }
        }
        ++ps_cnt;
      } else if (ps_cmd == 0x03) {
        if (ps_cnt < 32) ps_addr = ((ps_addr << 1) | (master_sd & 1U)) & 0xFFFFFFU;
        else if (ps_cnt == 32) ++stat_ps_rd;
        ++ps_cnt;
      } else if (ps_cmd == 0x38) {
        if (ps_cnt < 14) ps_addr = ((ps_addr << 4) | (master_sd & 0xFU)) & 0xFFFFFFU;
        else if (((ps_cnt - 14) & 1) == 0) ps_wbuf = (uint8_t)((master_sd & 0xFU) << 4);
        else {
          psram_mem[(ps_addr + (uint32_t)((ps_cnt - 14) / 2)) & 0xFFFU] =
              (uint8_t)((ps_wbuf & 0xF0U) | (master_sd & 0xFU));
          ++stat_ps_wr;
        }
        ++ps_cnt;
      } else if (ps_cmd == 0xEB) {
        if (ps_cnt < 14) ps_addr = ((ps_addr << 4) | (master_sd & 0xFU)) & 0xFFFFFFU;
        else if (ps_cnt == 20) ++stat_ps_rd;
        ++ps_cnt;
      }
    }

    /* PSRAM negedge SCK */
    if (neg_sck && rst_n && !psram_cs_n && !raw_spi_phase) {
      if (ps_cmd == 0x03 && ps_cnt >= 32) {
        int ps_bit = (ps_cnt - 32) % 8;
        uint8_t b = psram_mem[(ps_addr + (uint32_t)((ps_cnt - 32) / 8)) & 0xFFFU];
        psram_sd_oe = true;
        psram_sd_out = (uint8_t)(((b >> (7 - ps_bit)) & 1U) << 1);
      } else if (ps_cmd == 0xEB && ps_cnt >= 20) {
        uint8_t b = psram_mem[(ps_addr + (uint32_t)((ps_cnt - 20) / 2)) & 0xFFFU];
        psram_sd_oe = true;
        psram_sd_out = (((ps_cnt - 20) & 1) != 0) ? (b & 0xFU) : ((b >> 4) & 0xFU);
      } else {
        psram_sd_oe = false;
      }
    }

    prev_flash_cs_n = flash_cs_n;
    prev_psram_cs_n = psram_cs_n;
    prev_qspi_sck   = spi_sck;
  }

  void step_clk() {
    sync_inputs_and_comb();

    /* Sample pre-edge signals for Raw SPI monitor & SRAM macro */
    uint8_t pre_uo    = (uint8_t)get_u64(ctx, p.uo_out);
    uint8_t pre_uio_o = (uint8_t)get_u64(ctx, p.uio_out);
    uint8_t pre_uio_e = (uint8_t)get_u64(ctx, p.uio_oe);
    bool pre_fcs, pre_pcs, pre_cs2, pre_sck;
    uint8_t pre_msd, pre_moe;
    decode_bus(pre_uo, pre_uio_o, pre_uio_e, pre_fcs, pre_pcs, pre_cs2, pre_sck,
               pre_msd, pre_moe);

    bool s_men  = (get_u64(ctx, p.sram_men) & 1U) != 0;
    bool s_wen  = (get_u64(ctx, p.sram_wen) & 1U) != 0;
    bool s_ren  = (get_u64(ctx, p.sram_ren) & 1U) != 0;
    uint32_t s_addr = (uint32_t)(get_u64(ctx, p.sram_addr) & 0xFFU);
    uint64_t s_din  = get_u64(ctx, p.sram_din) & 0xFFFFFFFFULL;
    uint64_t s_bm   = get_u64(ctx, p.sram_bm) & 0xFFFFFFFFULL;
    bool s_dly      = (get_u64(ctx, p.sram_dly) & 1U) != 0;
    bool s_ben      = (get_u64(ctx, p.sram_bist_en) & 1U) != 0;
    bool s_bmen     = (get_u64(ctx, p.sram_bist_men) & 1U) != 0;
    bool s_bwen     = (get_u64(ctx, p.sram_bist_wen) & 1U) != 0;
    bool s_bren     = (get_u64(ctx, p.sram_bist_ren) & 1U) != 0;

    uint64_t s_din_x = is_4state ? (get_x64(ctx, p.sram_din) & 0xFFFFFFFFULL) : 0;
    uint64_t s_bm_x  = is_4state ? (get_x64(ctx, p.sram_bm) & 0xFFFFFFFFULL) : 0;
    uint32_t s_ad_x  = is_4state ? (uint32_t)(get_x64(ctx, p.sram_addr) & 0xFFU) : 0;
    bool s_men_x     = is_4state && ((get_x64(ctx, p.sram_men) & 1U) != 0);
    bool s_wen_x     = is_4state && ((get_x64(ctx, p.sram_wen) & 1U) != 0);
    bool s_ren_x     = is_4state && ((get_x64(ctx, p.sram_ren) & 1U) != 0);
    bool s_dly_x     = is_4state && ((get_x64(ctx, p.sram_dly) & 1U) != 0);
    bool s_bist_x    = is_4state && (((get_x64(ctx, p.sram_bist_en) |
                                       get_x64(ctx, p.sram_bist_men) |
                                       get_x64(ctx, p.sram_bist_wen) |
                                       get_x64(ctx, p.sram_bist_ren)) & 1U) != 0);

    /* Raw SPI Modes 0-3 monitor (sampled on posedge clk using pre-edge DUT outputs!) */
    if (rst_n && raw_spi_phase) {
      bool raw_cs_n = (spi_cap_cnt < 4) ? pre_cs2 : pre_pcs;
      bool exp_cpol = (spi_cap_cnt == 2 || spi_cap_cnt == 3);
      bool exp_cpha = (spi_cap_cnt == 1 || spi_cap_cnt == 3);
      if (prev_spi_cs && !raw_cs_n) {
        if (spi_cap_cnt < 5) {
          spi_cap_idle[spi_cap_cnt] = prev_spi_sck;
          raw_miso_bit = ((spi_miso_resp[spi_cap_cnt] >> 7) & 1U) != 0;
        }
        spi_bit_cnt = 0;
        spi_sr = 0;
      }
      if (!prev_spi_cs && raw_cs_n) {
        if (spi_cap_cnt < 5 && spi_bit_cnt >= 8) {
          spi_cap_bytes[spi_cap_cnt] = spi_sr;
          ++spi_cap_cnt;
        }
      }
      if (!raw_cs_n) {
        bool sample_edge = ((exp_cpol == exp_cpha) && (!prev_spi_sck && pre_sck)) ||
                           ((exp_cpol != exp_cpha) && (prev_spi_sck && !pre_sck));
        if (sample_edge && spi_bit_cnt < 8) {
          spi_sr = (uint8_t)((spi_sr << 1) | (pre_msd & 1U));
          ++spi_bit_cnt;
          if (spi_cap_cnt < 5 && spi_bit_cnt <= 7) {
            raw_miso_bit = ((spi_miso_resp[spi_cap_cnt] >> (7 - spi_bit_cnt)) & 1U) != 0;
          }
        }
      } else {
        raw_miso_bit = false;
        spi_bit_cnt = 0;
      }
      prev_spi_sck = pre_sck;
      prev_spi_cs  = raw_cs_n;
    }

    /* Step DUT (both clk & gclk coincident NBA) and foundry SRAM */
    qz_tick_domains_mask(ctx, all_dom_mask);
    sram.step(s_men, s_wen, s_ren, s_addr, s_din, s_din_x, s_bm,
              s_dly, s_ben, s_bmen, s_bwen, s_bren,
              s_bm_x, s_ad_x, s_men_x, s_wen_x, s_ren_x, s_dly_x, s_bist_x);

    /* Propagate new SRAM DOUT & evaluate external QSPI SCK transitions */
    sync_inputs_and_comb();
    update_qspi_edges();
    sync_inputs_and_comb();

    /* Post-edge #1 external pin monitors (matching tb_tv0bio_harvard.sv L378-408) */
    if (monitors_en) {
      if (has_pin_xz()) ++err_x_pin;
      uint8_t uo = (uint8_t)get_u64(ctx, p.uo_out);
      uint8_t uio_o = (uint8_t)get_u64(ctx, p.uio_out);
      uint8_t uio_e = (uint8_t)get_u64(ctx, p.uio_oe);
      if ((!rst_n || !ena) && (uio_e != 0 || uio_o != 0)) ++err_x_pin;
      if (rst_n && ena) {
        bool fcs, pcs, cs2, sck;
        uint8_t msd, moe;
        decode_bus(uo, uio_o, uio_e, fcs, pcs, cs2, sck, msd, moe);
        int cs_act = (!fcs ? 1 : 0) + (!pcs ? 1 : 0) + (!cs2 ? 1 : 0);
        if (cs_act > 1) ++err_r7_mutex;
        bool any_low = (cs_act != 0);
        if (any_low) {
          if (!prev_any_cs && cs_hi_gap < 4) ++err_r6_desel;
          cs_hi_gap = 0;
        } else {
          ++cs_hi_gap;
        }
        prev_any_cs = any_low;
      }
    }
  }

  bool has_pin_xz() const {
    if (!is_4state) return false;
    return (get_x64(ctx, p.uo_out) | get_x64(ctx, p.uio_out) | get_x64(ctx, p.uio_oe)) != 0;
  }

  void send_uart_rx_byte(uint8_t b) {
    ui_in_drv &= (uint8_t)~0x12U;
    for (int i = 0; i < 4; ++i) step_clk();
    for (int k = 0; k < 8; ++k) {
      bool bit = ((b >> k) & 1U) != 0;
      if (bit) ui_in_drv |= 0x12U;
      else     ui_in_drv &= (uint8_t)~0x12U;
      for (int i = 0; i < 4; ++i) step_clk();
    }
    ui_in_drv |= 0x12U;
    for (int i = 0; i < 8; ++i) step_clk();
  }
};

}  // namespace

int main(int argc, char** argv) {
  std::string fw_dir = ".";
  int rst360_phases = 32;
  int max_cyc = 120000;
  uint64_t bench_cycs = 500000;

  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--fw-dir" && i + 1 < argc) fw_dir = argv[++i];
    else if (a == "--phases" && i + 1 < argc) rst360_phases = std::atoi(argv[++i]);
    else if (a == "--max-cyc" && i + 1 < argc) max_cyc = std::atoi(argv[++i]);
    else if (a == "--bench-cycs" && i + 1 < argc) bench_cycs = std::strtoull(argv[++i], nullptr, 10);
  }

  void* ctx = qz_create();
  Tv0Board b;
  b.init(ctx);

  std::printf("======================================================================\n");
  std::printf("QuartzSim TV0Bio-Harvard Signoff (%s, state=%zu B, signals=%u, doms=%u)\n",
              b.is_4state ? "4-State Bits4X + 'x SRAM" : "2-State BitInt23",
              qz_state_bytes(ctx), qz_num_signals(ctx), qz_num_domains(ctx));
  std::printf("======================================================================\n");

  int t2_errs = 0, rst360_errs = 0, func_errs = 0, strap_errs = 0;

  // ---------------------------------------------------------------------------
  // PART 0: Immediate T2 Safety Check (rst_n=0 and ena=0 -> zero-clock eval_comb)
  // ---------------------------------------------------------------------------
  if (!load_verilog_hex(fw_dir + "/quartz_full_soc.hex", b.flash_mem, sizeof(b.flash_mem))) {
    std::fprintf(stderr, "ERROR: missing %s/quartz_full_soc.hex\n", fw_dir.c_str());
    qz_destroy(ctx);
    return 2;
  }
  qz_reset_state(ctx);
  b.reset_periphs();
  b.tb_boot_mode = 0;
  b.ena = true;
  b.ui_in_drv = 0x12;
  b.set_rst_n(false);
  for (int i = 0; i < 4; ++i) b.step_clk();
  if (get_u64(ctx, b.p.uio_oe) != 0 || get_u64(ctx, b.p.uio_out) != 0 || b.has_pin_xz()) ++t2_errs;
  b.set_rst_n(true);
  for (int i = 0; i < 10; ++i) b.step_clk();
  b.ena = false;
  b.sync_inputs_and_comb(); // zero-clock combinational T2b!
  if (get_u64(ctx, b.p.uio_oe) != 0 || get_u64(ctx, b.p.uio_out) != 0 || b.has_pin_xz()) ++t2_errs;
  b.ena = true;
  b.sync_inputs_and_comb();
  std::printf("[T2 AUDIT] Immediate rst_n=0 & ena=0 tri-state: %s (errs=%d)\n",
              (t2_errs == 0) ? "PASS" : "FAIL", t2_errs);

  // ---------------------------------------------------------------------------
  // PART 1: 360-Degree Async-Reset Audit (128/128 phases via O(1) qz_snapshot!)
  //   Includes partial-reset subset injection (`qz_apply_async_resets_mask`)!
  // ---------------------------------------------------------------------------
  b.clear_stats();
  auto run_rst360_scenario = [&](const char* label, const std::string& hex_name, int pre_cycs,
                                 bool wait_psram, bool short_pulse) {
    int e0 = rst360_errs;
    must_load_hex(fw_dir + "/" + hex_name, b.flash_mem, sizeof(b.flash_mem));
    std::memset(b.psram_mem, 0, sizeof(b.psram_mem));
    qz_reset_state(ctx);
    b.reset_periphs();
    b.ena = true;
    b.ui_in_drv = 0x12;
    b.set_rst_n(false);
    b.step_clk();
    b.step_clk();
    b.set_rst_n(true);
    if (wait_psram) {
      int wc = 0;
      while (wc < 10000) {
        uint8_t uo = (uint8_t)get_u64(ctx, b.p.uo_out);
        uint8_t uio_o = (uint8_t)get_u64(ctx, b.p.uio_out);
        uint8_t uio_e = (uint8_t)get_u64(ctx, b.p.uio_oe);
        bool fcs, pcs, cs2, sck; uint8_t msd, moe;
        b.decode_bus(uo, uio_o, uio_e, fcs, pcs, cs2, sck, msd, moe);
        if (!pcs && uo == 0x05) break;
        b.step_clk();
        ++wc;
      }
      if (wc >= 10000) { ++rst360_errs; return; }
    } else {
      for (int i = 0; i < pre_cycs; ++i) b.step_clk();
    }

    // Take O(1) snapshot right at the target scenario point and branch 32 phases!
    std::vector<uint8_t> snap_dut(qz_state_bytes(ctx));
    qz_snapshot(ctx, snap_dut.data());
    auto snap_sram = b.sram.st;
    Tv0Board snap_board = b;

    for (int ph = 0; ph < rst360_phases; ++ph) {
      b = snap_board;
      qz_restore(ctx, snap_dut.data());
      b.sram.restore(&snap_sram);

      // Inject partial-reset mask on phase arrival (simulating sub-cycle reset skew across
      // all registers!), followed by full async reset settle!
      uint64_t skew_mask[4] = {
          0x5555555555555555ULL ^ (UINT64_C(0x101010101010101) * (uint64_t)(ph + 1)),
          0xAAAAAAAAAAAAAAAAULL ^ (UINT64_C(0x202020202020202) * (uint64_t)(ph + 1)),
          0x3333333333333333ULL ^ (UINT64_C(0x303030303030303) * (uint64_t)(ph + 1)),
          0xCCCCCCCCCCCCCCCCULL ^ (UINT64_C(0x404040404040404) * (uint64_t)(ph + 1))
      };
      b.set_rst_n(false, skew_mask, 4U);
      if (get_u64(ctx, b.p.uio_oe) != 0 || get_u64(ctx, b.p.uio_out) != 0 || b.has_pin_xz()) {
        ++rst360_errs;
      }
      b.set_rst_n(false); // full async reset settles before release
      if (get_u64(ctx, b.p.uio_oe) != 0 || get_u64(ctx, b.p.uio_out) != 0 || b.has_pin_xz()) {
        ++rst360_errs;
      }
      if (!short_pulse) {
        b.step_clk();
        b.step_clk();
      }
      b.set_rst_n(true);
      for (int k = 0; k < 24; ++k) {
        b.step_clk();
        if (b.has_pin_xz()) ++rst360_errs;
      }
      uint8_t uo = (uint8_t)get_u64(ctx, b.p.uo_out);
      uint8_t uio_o = (uint8_t)get_u64(ctx, b.p.uio_out);
      uint8_t uio_e = (uint8_t)get_u64(ctx, b.p.uio_oe);
      bool fcs, pcs, cs2, sck; uint8_t msd, moe;
      b.decode_bus(uo, uio_o, uio_e, fcs, pcs, cs2, sck, msd, moe);
      if (fcs) ++rst360_errs;
    }
    std::printf("  [%s] (%d/%d phases): %s\n",
                label, rst360_phases, rst360_phases, (rst360_errs == e0) ? "PASS" : "FAIL");
  };

  auto t_rst0 = std::chrono::steady_clock::now();
  run_rst360_scenario("RST360 1A Active Flash Fetch", "quartz_full_soc.hex", 25, false, false);
  run_rst360_scenario("RST360 1B Short-Pulse Reset",  "quartz_full_soc.hex", 25, false, true);
  run_rst360_scenario("RST360 1C WFE Sleep (gclk=0)", "rst360_wfe.hex", 4400, false, false);
  run_rst360_scenario("RST360 1D Active PSRAM",       "rst360_pwm_psram.hex", 0, true, false);
  auto t_rst1 = std::chrono::steady_clock::now();
  double rst_ms = std::chrono::duration<double, std::milli>(t_rst1 - t_rst0).count();
  rst360_errs += b.err_t4_flash_cmd + b.err_r1_mode + b.err_r6_fight;
  std::printf("[RST360 AUDIT] 128 phases completed in %.2f ms (errs=%d)\n", rst_ms, rst360_errs);

  // ---------------------------------------------------------------------------
  // PART 2: Full End-to-End Stages 1-11 Flash XIP + WDT Warm-Reset Suite
  // ---------------------------------------------------------------------------
  must_load_hex(fw_dir + "/quartz_full_soc.hex", b.flash_mem, sizeof(b.flash_mem));
  std::memset(b.psram_mem, 0, sizeof(b.psram_mem));
  qz_reset_state(ctx);
  b.reset_periphs();
  b.clear_stats();
  b.tb_boot_mode = 0;
  b.ena = true;
  b.ui_in_drv = 0x12;
  b.raw_spi_phase = false;
  b.monitors_en = false;

  b.set_rst_n(false);
  for (int i = 0; i < 4; ++i) b.step_clk();
  b.set_rst_n(true);
  b.monitors_en = true;

  bool stg6_rx = false, stg8_m1 = false, stgA_flt = false;
  bool wdt_saw_b = false, wdt_saw_rst = false;
  bool func_done = false, func_passed = false;
  uint8_t last_uo = 0xFF;
  int cyc = 0;

  auto t_fn0 = std::chrono::steady_clock::now();
  for (cyc = 1; cyc <= max_cyc && !func_done; ++cyc) {
    b.step_clk();
    if (b.err_x_pin >= 5) {
      std::printf("[FAIL FUNC] X-propagation @ cyc=%d\n", cyc);
      ++func_errs;
      break;
    }
    uint8_t uo = (uint8_t)get_u64(ctx, b.p.uo_out);
    if (uo == 0x06 && !stg6_rx) {
      stg6_rx = true;
      for (int i = 0; i < 20; ++i) b.step_clk();
      b.send_uart_rx_byte(0xA5);
      b.send_uart_rx_byte(0x3C);
      uo = (uint8_t)get_u64(ctx, b.p.uo_out);
    }
    if (uo == 0x08 && !stg8_m1) {
      stg8_m1 = true;
      for (int i = 0; i < 650; ++i) b.step_clk();
      b.raw_spi_phase = true;
      b.ui_in_drv |= 0x04U;
      for (int i = 0; i < 6; ++i) b.step_clk();
      b.ui_in_drv &= (uint8_t)~0x04U;
      uo = (uint8_t)get_u64(ctx, b.p.uo_out);
    }
    if (uo == 0x09) b.raw_spi_phase = false;
    if (uo == 0x0A && !stgA_flt) {
      stgA_flt = true;
      for (int i = 0; i < 40; ++i) b.step_clk();
      b.ui_in_drv |= 0x20U;
      for (int i = 0; i < 16; ++i) b.step_clk();
      b.ui_in_drv &= (uint8_t)~0x20U;
      uo = (uint8_t)get_u64(ctx, b.p.uo_out);
    }
    if (uo == 0x0B) wdt_saw_b = true;
    if (wdt_saw_b && uo == 0x00) wdt_saw_rst = true;
    if (uo != last_uo) {
      std::printf("  [FUNC] cyc=%6d uo_out=0x%02x (fl03=%d flEB=%d psRd=%d psWr=%d spi=%d)\n",
                  cyc, uo, b.stat_fl_03_txns, b.stat_fl_eb_txns,
                  b.stat_ps_rd, b.stat_ps_wr, b.spi_cap_cnt);
      last_uo = uo;
    }
    if (uo == 0x8E) {
      func_done = true;
      func_passed = true;
    } else if (uo == 0x8F) {
      std::printf("[FAIL FUNC] Firmware reported 0x8F @ cyc=%d\n", cyc);
      ++func_errs;
      func_done = true;
    }
  }
  auto t_fn1 = std::chrono::steady_clock::now();
  double fn_ms = std::chrono::duration<double, std::milli>(t_fn1 - t_fn0).count();
  b.monitors_en = false;

  if (!func_passed) ++func_errs;
  if (b.stat_fl_03_txns < 2 || b.stat_fl_eb_txns < 1) ++func_errs;
  if (!wdt_saw_b || !wdt_saw_rst) ++func_errs;
  if (b.spi_cap_cnt < 5 ||
      b.spi_cap_bytes[0] != 0xA5 || b.spi_cap_bytes[1] != 0x3C ||
      b.spi_cap_bytes[2] != 0x5A || b.spi_cap_bytes[3] != 0xC3 ||
      b.spi_cap_bytes[4] != 0x69) {
    std::printf("[FAIL SPI] cnt=%d (%02x,%02x,%02x,%02x,%02x)\n",
                b.spi_cap_cnt, b.spi_cap_bytes[0], b.spi_cap_bytes[1],
                b.spi_cap_bytes[2], b.spi_cap_bytes[3], b.spi_cap_bytes[4]);
    ++func_errs;
  }
  if (b.sram.st.pin_violations != 0) ++func_errs;
  func_errs += b.err_t4_flash_cmd + b.err_r1_mode + b.err_r6_fight +
               b.err_x_pin + b.err_r7_mutex + b.err_r6_desel;
  std::printf("[FUNC STATS] cyc=%d in %.2f ms (%.2f MHz board-coupled) sram_viol=%llu errs=%d\n",
              cyc - 1, fn_ms, (double)(cyc - 1) / (fn_ms * 1000.0),
              (unsigned long long)b.sram.st.pin_violations, func_errs);

  // ---------------------------------------------------------------------------
  // PART 3: All-4 Boot-Strap Modes Audit (00, 01, 10, 11 SRAM-Free Safe-Boot)
  // ---------------------------------------------------------------------------
  must_load_hex(fw_dir + "/strap_probe.hex", b.flash_mem, sizeof(b.flash_mem));
  for (int bm = 0; bm < 4; ++bm) {
    qz_reset_state(ctx);
    b.reset_periphs();
    b.tb_boot_mode = (uint8_t)bm;
    b.raw_spi_phase = false;
    b.ena = true;
    b.ui_in_drv = (uint8_t)(((bm & 3) << 6) | 0x12);
    b.set_rst_n(false);
    for (int i = 0; i < 4; ++i) b.step_clk();
    b.set_rst_n(true);
    int wc = 0;
    while (wc < 18000) {
      uint8_t uo = (uint8_t)get_u64(ctx, b.p.uo_out);
      uint8_t uio_o = (uint8_t)get_u64(ctx, b.p.uio_out);
      uint8_t uio_e = (uint8_t)get_u64(ctx, b.p.uio_oe);
      bool ok = (bm == 0 && uo == 0x8E) ||
                (bm == 1 && (uo >> 4) == 0x9) ||
                (bm == 2 && (uo >> 4) == 0xA && uio_o == 0xA5 && uio_e == 0xFF) ||
                (bm == 3 && uo == 0xFE);
      if (ok) break;
      b.step_clk();
      ++wc;
    }
    if (wc >= 18000) {
      std::printf("  [FAIL STRAP %d] Timeout!\n", bm);
      ++strap_errs;
    } else {
      std::printf("  [STRAP %d] PASS in %d cycs (uo_out=0x%02x)\n",
                  bm, wc, (unsigned)get_u64(ctx, b.p.uo_out));
    }
  }

  // ---------------------------------------------------------------------------
  // PART 4: Pure DUT Throughput Benchmark (Active + WFE Gated Sleep!)
  // ---------------------------------------------------------------------------
  if (!b.is_4state && bench_cycs > 0) {
    // 4A. Active RISC-V execution benchmark (Strap 0 running from reset)
    qz_reset_state(ctx);
    set_u64(ctx, b.p.rst_n, 1ULL);
    set_u64(ctx, b.p.ena, 1ULL);
    set_u64(ctx, b.p.ui_in, 0x12ULL);
    auto tb0 = std::chrono::steady_clock::now();
    qz_run_cycles_mask(ctx, b.all_dom_mask, bench_cycs);
    auto tb1 = std::chrono::steady_clock::now();
    double dt_act = std::chrono::duration<double>(tb1 - tb0).count();
    double mhz_act = (double)bench_cycs / (dt_act * 1.0e6);

    // 4B. WFE Sleep benchmark (WFI entered -> gclk=0 skips 1,017 gated FFs!)
    must_load_hex(fw_dir + "/rst360_wfe.hex", b.flash_mem, sizeof(b.flash_mem));
    qz_reset_state(ctx);
    b.reset_periphs();
    b.tb_boot_mode = 0; b.ena = true; b.ui_in_drv = 0x12;
    b.set_rst_n(false); b.step_clk(); b.step_clk(); b.set_rst_n(true);
    for (int i = 0; i < 4400; ++i) b.step_clk(); // enter WFE sleep (gclk=0)
    auto tw0 = std::chrono::steady_clock::now();
    qz_run_cycles_mask(ctx, b.all_dom_mask, bench_cycs);
    auto tw1 = std::chrono::steady_clock::now();
    double dt_wfe = std::chrono::duration<double>(tw1 - tw0).count();
    double mhz_wfe = (double)bench_cycs / (dt_wfe * 1.0e6);
    std::printf("[THROUGHPUT] Active: %.2f MHz (%.4f s) | WFE Sleep (gclk=0): %.2f MHz (%.4f s)\n",
                mhz_act, dt_act, mhz_wfe, dt_wfe);
  }

  qz_destroy(ctx);
  if (t2_errs == 0 && rst360_errs == 0 && func_errs == 0 && strap_errs == 0) {
    std::printf("ALL_QUARTZ_SIGNOFF_TESTS_PASSED\n");
    return 0;
  }
  std::printf("QUARTZ_SIGNOFF_TESTS_FAILED (t2=%d rst360=%d func=%d strap=%d)\n",
              t2_errs, rst360_errs, func_errs, strap_errs);
  return 1;
}
