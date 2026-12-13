/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * IHP SG13G2 Foundry Single-Port Hard SRAM Behavioral Blackbox (`qz_sram_ihp.hpp`)
 * Matches `TinySilicon/Tv0BioHarvard/SramModel.lean` (`RM_IHPSG13_1P_256x32_c2_bm_bist`):
 *   - Supports 2-state (zero / PRNG random init) and 4-state ('x-init via Bits4<DataW>)
 *   - Enforces all 5 mandatory `IhpSram1pPinsOk` foundry pin invariants:
 *     `A_DLY == 1`, `A_BIST_EN == 0`, `A_BIST_MEN == 0`, `A_BIST_WEN == 0`, `A_BIST_REN == 0`
 *   - Full IEEE 1364 4-state X-propagation across control (`men_x`, `wen_x`, `ren_x`),
 *     address (`addr_x`), data (`din_x`), and bit-mask (`bm_x`) pins
 *   - POD state for O(1) snapshot/restore (32-phase RST360 branching)
 */

#ifndef QUARTZ_SRAM_IHP_HPP
#define QUARTZ_SRAM_IHP_HPP

#include "qz_sim_rt.hpp"

#include <cstdint>
#include <cstring>

namespace qz {

template <size_t AddrW = 8, size_t DataW = 32>
struct IhpSram1pModel {
  static_assert(AddrW >= 1 && AddrW <= 20, "AddrW must be in [1, 20]");
  static_assert(DataW >= 1 && DataW <= 64, "DataW must be in [1, 64]");
  static constexpr size_t kDepth = (size_t(1) << AddrW);

  struct State {
    uint64_t mem_v[kDepth];
    uint64_t mem_x[kDepth];
    uint64_t dout_v;
    uint64_t dout_x;
    uint64_t pin_violations;
  } st{};

  static constexpr uint64_t kDataMask =
      (DataW == 64) ? ~UINT64_C(0) : ((UINT64_C(1) << DataW) - UINT64_C(1));
  static constexpr uint32_t kAddrMask = (uint32_t)(kDepth - 1U);

  void init_zero() { std::memset(&st, 0, sizeof(st)); }

  void init_all_x() {
    std::memset(&st, 0, sizeof(st));
    for (size_t i = 0; i < kDepth; ++i) st.mem_x[i] = kDataMask;
    st.dout_x = kDataMask;
  }

  void init_random(uint64_t seed) {
    std::memset(&st, 0, sizeof(st));
    QzCdcFuzz rng;
    rng.configure(seed, 0, 0);
    for (size_t i = 0; i < kDepth; ++i) st.mem_v[i] = rng.next_u64() & kDataMask;
    st.dout_v = rng.next_u64() & kDataMask;
  }

  void snapshot(State* dst) const { std::memcpy(dst, &st, sizeof(State)); }
  void restore(const State* src) { std::memcpy(&st, src, sizeof(State)); }

  /* Cycle-accurate posedge A_CLK step matching `SramModel.ihpSram1pStep` + full 4-state X-prop */
  void step(bool men, bool wen, bool ren, uint32_t addr,
            uint64_t din_v, uint64_t din_x, uint64_t bm_v,
            bool dly = true, bool bist_en = false,
            bool bist_men = false, bool bist_wen = false, bool bist_ren = false,
            uint64_t bm_x = 0, uint32_t addr_x = 0,
            bool men_x = false, bool wen_x = false, bool ren_x = false,
            bool dly_x = false, bool bist_x = false) {
    if (!dly || dly_x || bist_en || bist_men || bist_wen || bist_ren || bist_x) {
      ++st.pin_violations;
      st.dout_v = 0;
      st.dout_x = kDataMask;
      return;
    }
    if (men_x) {
      /* Unknown MEN corrupts memory if WEN may be active, and corrupts DOUT if REN may be active */
      if (wen || wen_x) {
        for (size_t i = 0; i < kDepth; ++i) {
          st.mem_v[i] = 0;
          st.mem_x[i] = kDataMask;
        }
      }
      if (ren || ren_x) {
        st.dout_v = 0;
        st.dout_x = kDataMask;
      }
      return;
    }
    if (!men) return;

    if ((addr_x & kAddrMask) != 0) {
      if (wen || wen_x) {
        for (size_t i = 0; i < kDepth; ++i) {
          st.mem_v[i] = 0;
          st.mem_x[i] = kDataMask;
        }
      }
      if (ren || ren_x) {
        st.dout_v = 0;
        st.dout_x = kDataMask;
      }
      return;
    }

    uint32_t a = addr & kAddrMask;
    uint64_t bmv = bm_v & kDataMask;
    uint64_t bmx = bm_x & kDataMask;
    uint64_t dv = din_v & kDataMask;
    uint64_t dx = din_x & kDataMask;

    if (wen_x) {
      uint64_t bm_known_0 = (~bmv) & (~bmx) & kDataMask;
      uint64_t taint = (~bm_known_0) & kDataMask;
      st.mem_x[a] = (st.mem_x[a] | taint) & kDataMask;
      st.mem_v[a] = (st.mem_v[a] & ~st.mem_x[a]) & kDataMask;
      if (ren || ren_x) {
        st.dout_v = 0;
        st.dout_x = kDataMask;
      }
      return;
    }

    if (wen) {
      uint64_t old_v = st.mem_v[a];
      uint64_t old_x = st.mem_x[a];
      /* Bitwise IEEE 1364 merge for `(old & ~bm) | (din & bm)` with possibly-X bm! */
      uint64_t bm_known_1 = bmv & ~bmx;
      uint64_t bm_known_0 = (~bmv) & (~bmx) & kDataMask;
      uint64_t new_x =
          ((old_x & bm_known_0) | (dx & bm_known_1) |
           (bmx & (old_x | dx | (old_v ^ dv)))) & kDataMask;
      uint64_t new_v =
          (((old_v & ~bm_known_1) | (dv & bm_known_1)) & ~new_x) & kDataMask;
      st.mem_v[a] = new_v;
      st.mem_x[a] = new_x;
      if (ren_x) {
        uint64_t rx = (st.dout_x | new_x | (st.dout_v ^ new_v)) & kDataMask;
        st.dout_v = (st.dout_v & ~rx) & kDataMask;
        st.dout_x = rx;
      } else if (ren) {
        st.dout_v = new_v;
        st.dout_x = new_x;
      }
    } else if (ren_x) {
      uint64_t mv = st.mem_v[a];
      uint64_t mx = st.mem_x[a];
      uint64_t rx = (st.dout_x | mx | (st.dout_v ^ mv)) & kDataMask;
      st.dout_v = (st.dout_v & ~rx) & kDataMask;
      st.dout_x = rx;
    } else if (ren) {
      st.dout_v = st.mem_v[a];
      st.dout_x = st.mem_x[a];
    }
  }
};

}  // namespace qz

#endif  // QUARTZ_SRAM_IHP_HPP
