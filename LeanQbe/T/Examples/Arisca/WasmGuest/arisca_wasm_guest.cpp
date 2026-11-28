// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Freestanding Safe-Buffers C++20 Wasm Guest for Track 1A (ARiSCA ART v1.5 Miter Cert Gen).
// Compiled with:
//   clang++ --target=wasm32-unknown-unknown -std=c++20 -Werror=unsafe-buffer-usage \
//     -fno-exceptions -fno-rtti -fno-delete-null-pointer-checks -fno-function-sections \
//     -mno-simd128 -mcpu=mvp -Os -nostdlib -Wl,--no-entry \
//     -Wl,--export=arisca_wasm_solve_aig -Wl,--strip-all
//
// Uses `extern "C" [[gnu::noinline]]` helpers in bottom-up topological order
// (`<= 3` i32 params, `<= 10` locals each, `0` globals, `0` static data, `0` `&local`).

#include "wasm_span.hpp"

namespace {

inline constexpr uint32_t kArNone = 0xFFFFFFFFu;
inline constexpr uint32_t kArtMagic = 0x31545241u;
inline constexpr uint32_t kCtxBytes = 64u;

inline constexpr uint32_t kW_M = 0u;
inline constexpr uint32_t kW_I = 4u;
inline constexpr uint32_t kW_A = 8u;
inline constexpr uint32_t kW_O = 12u;
inline constexpr uint32_t kW_AigOff = 16u;
inline constexpr uint32_t kW_ArtOff = 20u;
inline constexpr uint32_t kW_MaxArt = 24u;
inline constexpr uint32_t kW_OffKind = 28u;
inline constexpr uint32_t kW_OffNeed = 32u;
inline constexpr uint32_t kW_OffIn0 = 36u;
inline constexpr uint32_t kW_OffIn1 = 40u;
inline constexpr uint32_t kW_OffNetOf = 44u;
inline constexpr uint32_t kW_OffNetNode = 48u;
inline constexpr uint32_t kW_NNets = 52u;
inline constexpr uint32_t kW_NGates = 56u;
inline constexpr uint32_t kW_Nw = 60u;

} // namespace

extern "C" {

[[gnu::noinline]] uint32_t ar_rd8(uint32_t addr) noexcept {
  std::span<uint8_t> mem = wasm_mem::linear_mem();
  return static_cast<uint32_t>(mem[static_cast<size_t>(addr)]);
}

[[gnu::noinline]] void ar_wr8(uint32_t addr, uint32_t val) noexcept {
  std::span<uint8_t> mem = wasm_mem::linear_mem();
  mem[static_cast<size_t>(addr)] = static_cast<uint8_t>(val & 0xFFu);
}

[[gnu::noinline]] uint32_t ar_rd32(uint32_t addr) noexcept {
  std::span<const uint8_t> cmem = wasm_mem::as_const(wasm_mem::linear_mem());
  return wasm_mem::read_u32(cmem, static_cast<size_t>(addr));
}

[[gnu::noinline]] void ar_wr32(uint32_t addr, uint32_t val) noexcept {
  std::span<uint8_t> mem = wasm_mem::linear_mem();
  wasm_mem::write_u32(mem, static_cast<size_t>(addr), val);
}

[[gnu::noinline]] uint32_t ar_w_xor_tt4(uint32_t aig_base, uint32_t n0, uint32_t n1) noexcept {
  const uint32_t p0 = ar_rd32(aig_base + n0 * 8u);
  const uint32_t p1 = ar_rd32(aig_base + n0 * 8u + 4u);
  const uint32_t q0 = ar_rd32(aig_base + n1 * 8u);
  const uint32_t q1 = ar_rd32(aig_base + n1 * 8u + 4u);
  const uint32_t u0 = p0 >> 1;
  const uint32_t u1 = p1 >> 1;
  const uint32_t v0 = q0 >> 1;
  const uint32_t v1 = q1 >> 1;
  if (u0 == u1 || u0 == 0u || u1 == 0u || !((u0 == v0 && u1 == v1) || (u0 == v1 && u1 == v0))) {
    return 0u;
  }
  uint32_t tt = 0u;
  for (uint32_t m = 0u; m < 4u; ++m) {
    const uint32_t bu = m & 1u;
    const uint32_t bv = (m >> 1) & 1u;
    const uint32_t a0 = (bu ^ (p0 & 1u)) & (bv ^ (p1 & 1u));
    const uint32_t b_q0 = ((v0 == u0) ? bu : bv) ^ (q0 & 1u);
    const uint32_t b_q1 = ((v0 == u0) ? bv : bu) ^ (q1 & 1u);
    tt |= (((a0 ^ 1u) & ((b_q0 & b_q1) ^ 1u)) << m);
  }
  return tt;
}

[[gnu::noinline]] uint32_t ar_w_setup_ctx(uint32_t aig_off, uint32_t art_off,
                                          uint32_t max_art) noexcept {
  const size_t mem_sz = wasm_mem::linear_mem().size();
  if ((aig_off & 7u) != 0u || (art_off & 3u) != 0u || (max_art & 3u) != 0u) {
    return 0u;
  }
  if (static_cast<size_t>(aig_off) + 16u > mem_sz ||
      static_cast<size_t>(art_off) + static_cast<size_t>(max_art) > mem_sz ||
      max_art < 40u) {
    return 0u;
  }
  const uint32_t M = ar_rd32(aig_off);
  const uint32_t I = ar_rd32(aig_off + 4u);
  const uint32_t A = ar_rd32(aig_off + 8u);
  const uint32_t O = ar_rd32(aig_off + 12u);
  if (M > 0x3FFFFFF0u || static_cast<uint64_t>(I) + static_cast<uint64_t>(A) != M) {
    return 0u;
  }
  if (O < 2u || (O & 1u) != 0u || (O >> 1) > 128u) {
    return 0u;
  }
  const uint64_t in_total = 16ULL + 8ULL * (static_cast<uint64_t>(M) + 1ULL) +
                            4ULL * static_cast<uint64_t>(O);
  if (in_total > static_cast<uint64_t>(mem_sz - aig_off)) {
    return 0u;
  }
  const size_t in_end = static_cast<size_t>(aig_off) + static_cast<size_t>(in_total);
  const size_t art_end = static_cast<size_t>(art_off) + static_cast<size_t>(max_art);
  if (!(in_end <= art_off || art_end <= aig_off)) {
    return 0u;
  }
  const size_t scr_base = (((in_end > art_end) ? in_end : art_end) + 7u) & ~7u;
  const uint64_t n_slots = static_cast<uint64_t>(M) + 1ULL;
  const uint64_t tbl_need = ((n_slots * 2ULL + 7ULL) & ~7ULL) + 16ULL * n_slots;
  if (scr_base > mem_sz || kCtxBytes + tbl_need > static_cast<uint64_t>(mem_sz - scr_base)) {
    return 0u;
  }
  const uint32_t sb = static_cast<uint32_t>(scr_base);
  ar_wr32(sb + kW_M, M);
  ar_wr32(sb + kW_I, I);
  ar_wr32(sb + kW_A, A);
  ar_wr32(sb + kW_O, O);
  ar_wr32(sb + kW_AigOff, aig_off);
  ar_wr32(sb + kW_ArtOff, art_off);
  ar_wr32(sb + kW_MaxArt, max_art);
  return sb;
}

[[gnu::noinline]] void ar_w_init_offsets(uint32_t sb) noexcept {
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t n_slots = M + 1u;
  const uint32_t tbl_base = sb + kCtxBytes;
  const uint32_t off_in0 = tbl_base + ((n_slots * 2u + 7u) & ~7u);
  const uint32_t off_in1 = off_in0 + n_slots * 4u;
  const uint32_t off_net_of = off_in1 + n_slots * 4u;
  const uint32_t off_net_node = off_net_of + n_slots * 4u;
  ar_wr32(sb + kW_OffKind, tbl_base);
  ar_wr32(sb + kW_OffNeed, tbl_base + n_slots);
  ar_wr32(sb + kW_OffIn0, off_in0);
  ar_wr32(sb + kW_OffIn1, off_in1);
  ar_wr32(sb + kW_OffNetOf, off_net_of);
  ar_wr32(sb + kW_OffNetNode, off_net_node);
}

[[gnu::noinline]] void ar_w_zero_scratch(uint32_t sb) noexcept {
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t off_kind = ar_rd32(sb + kW_OffKind);
  const uint32_t off_need = ar_rd32(sb + kW_OffNeed);
  const uint32_t off_net_of = ar_rd32(sb + kW_OffNetOf);
  for (uint32_t nd = 0u; nd <= M; ++nd) {
    ar_wr8(off_kind + nd, 0u);
    ar_wr8(off_need + nd, 0u);
    ar_wr32(off_net_of + nd * 4u, kArNone);
  }
}

[[gnu::noinline]] uint32_t ar_w_check_olits(uint32_t sb) noexcept {
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t O = ar_rd32(sb + kW_O);
  const uint32_t olit_base = ar_rd32(sb + kW_AigOff) + 16u + 8u * (M + 1u);
  const uint32_t max_lit = 2u * M + 1u;
  for (uint32_t k = 0u; k < O; ++k) {
    if (ar_rd32(olit_base + k * 4u) > max_lit) {
      return 0u;
    }
  }
  return 1u;
}

[[gnu::noinline]] uint32_t ar_w_check_gates(uint32_t sb) noexcept {
  const uint32_t I = ar_rd32(sb + kW_I);
  const uint32_t A = ar_rd32(sb + kW_A);
  const uint32_t aig_base = ar_rd32(sb + kW_AigOff) + 16u;
  for (uint32_t k = 0u; k < A; ++k) {
    const uint32_t nd = I + 1u + k;
    const uint32_t r0 = ar_rd32(aig_base + nd * 8u);
    const uint32_t r1 = ar_rd32(aig_base + nd * 8u + 4u);
    if ((r0 >> 1) >= nd || (r1 >> 1) >= nd) {
      return 0u;
    }
  }
  return 1u;
}

[[gnu::noinline]] void ar_w_extract_one(uint32_t sb, uint32_t nd) noexcept {
  const uint32_t I = ar_rd32(sb + kW_I);
  const uint32_t aig_base = ar_rd32(sb + kW_AigOff) + 16u;
  const uint32_t r0 = ar_rd32(aig_base + nd * 8u);
  const uint32_t r1 = ar_rd32(aig_base + nd * 8u + 4u);
  if ((r0 & 1u) == 1u && (r1 & 1u) == 1u) {
    const uint32_t n0 = r0 >> 1;
    const uint32_t n1 = r1 >> 1;
    if (n0 > I && n1 > I) {
      const uint32_t tt = ar_w_xor_tt4(aig_base, n0, n1);
      if (tt == 6u || tt == 9u) {
        const uint32_t u0 = ar_rd32(aig_base + n0 * 8u) >> 1;
        const uint32_t u1 = ar_rd32(aig_base + n0 * 8u + 4u) >> 1;
        ar_wr8(ar_rd32(sb + kW_OffKind) + nd, 3u);
        ar_wr32(ar_rd32(sb + kW_OffIn0) + nd * 4u, 2u * u0 + (tt == 9u ? 1u : 0u));
        ar_wr32(ar_rd32(sb + kW_OffIn1) + nd * 4u, 2u * u1);
        return;
      }
    }
  }
  ar_wr8(ar_rd32(sb + kW_OffKind) + nd, 1u);
  ar_wr32(ar_rd32(sb + kW_OffIn0) + nd * 4u, r0);
  ar_wr32(ar_rd32(sb + kW_OffIn1) + nd * 4u, r1);
}

[[gnu::noinline]] void ar_w_extract_all(uint32_t sb) noexcept {
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t I = ar_rd32(sb + kW_I);
  for (uint32_t nd = I + 1u; nd <= M; ++nd) {
    ar_w_extract_one(sb, nd);
  }
}

[[gnu::noinline]] void ar_w_mark_roots(uint32_t sb) noexcept {
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t O = ar_rd32(sb + kW_O);
  const uint32_t olit_base = ar_rd32(sb + kW_AigOff) + 16u + 8u * (M + 1u);
  const uint32_t off_need = ar_rd32(sb + kW_OffNeed);
  for (uint32_t j = 0u; j < O; ++j) {
    const uint32_t ol = ar_rd32(olit_base + j * 4u);
    if (ol >= 2u) {
      ar_wr8(off_need + (ol >> 1), 1u);
    }
  }
}

[[gnu::noinline]] void ar_w_mark_sweep(uint32_t sb) noexcept {
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t I = ar_rd32(sb + kW_I);
  const uint32_t off_need = ar_rd32(sb + kW_OffNeed);
  const uint32_t off_in0 = ar_rd32(sb + kW_OffIn0);
  const uint32_t off_in1 = ar_rd32(sb + kW_OffIn1);
  for (uint32_t nd = M; nd > I; --nd) {
    if (ar_rd8(off_need + nd) != 0u) {
      const uint32_t l0 = ar_rd32(off_in0 + nd * 4u);
      const uint32_t l1 = ar_rd32(off_in1 + nd * 4u);
      if (l0 >= 2u) {
        ar_wr8(off_need + (l0 >> 1), 1u);
      }
      if (l1 >= 2u) {
        ar_wr8(off_need + (l1 >> 1), 1u);
      }
    }
  }
}

[[gnu::noinline]] uint32_t ar_w_assign_inputs(uint32_t sb) noexcept {
  const uint32_t I = ar_rd32(sb + kW_I);
  const uint32_t off_net_of = ar_rd32(sb + kW_OffNetOf);
  const uint32_t off_net_node = ar_rd32(sb + kW_OffNetNode);
  uint32_t n_nets = 0u;
  for (uint32_t nd = 1u; nd <= I; ++nd) {
    ar_wr32(off_net_of + nd * 4u, n_nets);
    ar_wr32(off_net_node + n_nets * 4u, nd);
    ++n_nets;
  }
  return n_nets;
}

[[gnu::noinline]] void ar_w_assign_gates(uint32_t sb, uint32_t n_nets) noexcept {
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t I = ar_rd32(sb + kW_I);
  const uint32_t off_need = ar_rd32(sb + kW_OffNeed);
  const uint32_t off_net_of = ar_rd32(sb + kW_OffNetOf);
  const uint32_t off_net_node = ar_rd32(sb + kW_OffNetNode);
  uint32_t n_gates = 0u;
  for (uint32_t nd = I + 1u; nd <= M; ++nd) {
    if (ar_rd8(off_need + nd) != 0u) {
      ar_wr32(off_net_of + nd * 4u, n_nets);
      ar_wr32(off_net_node + n_nets * 4u, nd);
      ++n_nets;
      ++n_gates;
    }
  }
  ar_wr32(sb + kW_NNets, n_nets);
  ar_wr32(sb + kW_NGates, n_gates);
}

[[gnu::noinline]] uint32_t ar_w_count_gate_words(uint32_t sb) noexcept {
  const uint32_t I = ar_rd32(sb + kW_I);
  const uint32_t n_nets = ar_rd32(sb + kW_NNets);
  const uint32_t off_in0 = ar_rd32(sb + kW_OffIn0);
  const uint32_t off_in1 = ar_rd32(sb + kW_OffIn1);
  const uint32_t off_net_node = ar_rd32(sb + kW_OffNetNode);
  uint32_t gate_words = 0u;
  for (uint32_t v = I; v < n_nets; ++v) {
    const uint32_t nd = ar_rd32(off_net_node + v * 4u);
    const uint32_t u0 = ar_rd32(off_in0 + nd * 4u) >> 1;
    const uint32_t u1 = ar_rd32(off_in1 + nd * 4u) >> 1;
    if (u0 > 0u && u1 > 0u && u0 != u1) {
      gate_words += 4u;
    } else {
      if (u0 == 0u && u1 == 0u) {
        return kArNone;
      }
      gate_words += 6u;
    }
  }
  return gate_words;
}

[[gnu::noinline]] uint32_t ar_w_compute_size(uint32_t sb) noexcept {
  const uint32_t gate_words = ar_w_count_gate_words(sb);
  if (gate_words == kArNone) {
    return 0u;
  }
  const uint64_t nw_u64 = 10ULL + static_cast<uint64_t>(ar_rd32(sb + kW_NNets)) +
                          static_cast<uint64_t>(ar_rd32(sb + kW_I)) +
                          static_cast<uint64_t>(ar_rd32(sb + kW_O)) +
                          static_cast<uint64_t>(gate_words) +
                          static_cast<uint64_t>(ar_rd32(sb + kW_NGates));
  if (nw_u64 * 4ULL > static_cast<uint64_t>(ar_rd32(sb + kW_MaxArt)) || nw_u64 > 0x3FFFFFFFu) {
    return 0u;
  }
  ar_wr32(sb + kW_Nw, static_cast<uint32_t>(nw_u64));
  return 1u;
}

[[gnu::noinline]] uint32_t ar_w_emit_hdr(uint32_t sb) noexcept {
  const uint32_t art_off = ar_rd32(sb + kW_ArtOff);
  ar_wr32(art_off + 0u, kArtMagic);
  ar_wr32(art_off + 4u, 1u);
  ar_wr32(art_off + 8u, 2u);
  ar_wr32(art_off + 12u, ar_rd32(sb + kW_I));
  ar_wr32(art_off + 16u, ar_rd32(sb + kW_O));
  ar_wr32(art_off + 20u, ar_rd32(sb + kW_NNets));
  ar_wr32(art_off + 24u, ar_rd32(sb + kW_NGates));
  ar_wr32(art_off + 28u, 0u);
  ar_wr32(art_off + 32u, ar_rd32(sb + kW_NGates));
  ar_wr32(art_off + 36u, ar_rd32(sb + kW_Nw));
  return 10u;
}

[[gnu::noinline]] uint32_t ar_w_emit_bind_in(uint32_t sb, uint32_t wpos) noexcept {
  const uint32_t art_off = ar_rd32(sb + kW_ArtOff);
  const uint32_t n_nets = ar_rd32(sb + kW_NNets);
  const uint32_t off_net_node = ar_rd32(sb + kW_OffNetNode);
  for (uint32_t v = 0u; v < n_nets; ++v) {
    ar_wr32(art_off + (wpos++) * 4u, 2u * ar_rd32(off_net_node + v * 4u));
  }
  const uint32_t I = ar_rd32(sb + kW_I);
  for (uint32_t i = 0u; i < I; ++i) {
    ar_wr32(art_off + (wpos++) * 4u, i);
  }
  return wpos;
}

[[gnu::noinline]] uint32_t ar_w_emit_out_ref(uint32_t sb, uint32_t wpos) noexcept {
  const uint32_t art_off = ar_rd32(sb + kW_ArtOff);
  const uint32_t M = ar_rd32(sb + kW_M);
  const uint32_t O = ar_rd32(sb + kW_O);
  const uint32_t olit_base = ar_rd32(sb + kW_AigOff) + 16u + 8u * (M + 1u);
  const uint32_t off_net_of = ar_rd32(sb + kW_OffNetOf);
  for (uint32_t j = 0u; j < O; ++j) {
    const uint32_t ol = ar_rd32(olit_base + j * 4u);
    if (ol <= 1u) {
      ar_wr32(art_off + (wpos++) * 4u, kArNone);
    } else {
      const uint32_t v = ar_rd32(off_net_of + (ol >> 1) * 4u);
      if (v == kArNone) {
        return 0u;
      }
      ar_wr32(art_off + (wpos++) * 4u, 2u * v + (ol & 1u));
    }
  }
  return wpos;
}

[[gnu::noinline]] uint32_t ar_w_emit_degen(uint32_t sb, uint32_t v, uint32_t wpos) noexcept {
  const uint32_t art_off = ar_rd32(sb + kW_ArtOff);
  const uint32_t nd = ar_rd32(ar_rd32(sb + kW_OffNetNode) + v * 4u);
  const uint32_t kind = ar_rd8(ar_rd32(sb + kW_OffKind) + nd);
  const uint32_t l0 = ar_rd32(ar_rd32(sb + kW_OffIn0) + nd * 4u);
  const uint32_t l1 = ar_rd32(ar_rd32(sb + kW_OffIn1) + nd * 4u);
  const uint32_t leaf_nd = ((l0 >> 1) > 0u) ? (l0 >> 1) : (l1 >> 1);
  const uint32_t leaf_v = (leaf_nd > 0u) ? ar_rd32(ar_rd32(sb + kW_OffNetOf) + leaf_nd * 4u) : kArNone;
  if (leaf_nd == 0u || leaf_v == kArNone) {
    return 0u;
  }
  const uint32_t neg0 = ((l0 >> 1) > 0u) ? (l0 & 1u) : (((l0 & 1u) != 0u) ? (l1 & 1u) : ((l1 & 1u) ^ 1u));
  const uint32_t neg1 = ((l1 >> 1) > 0u) ? (l1 & 1u) : (((l1 & 1u) != 0u) ? (l0 & 1u) : ((l0 & 1u) ^ 1u));
  ar_wr32(art_off + (wpos++) * 4u, kind | (1u << 8));
  ar_wr32(art_off + (wpos++) * 4u, v);
  ar_wr32(art_off + (wpos++) * 4u, 2u * leaf_v + neg0);
  ar_wr32(art_off + (wpos++) * 4u, 2u * leaf_v + neg1);
  ar_wr32(art_off + (wpos++) * 4u, 1u);
  ar_wr32(art_off + (wpos++) * 4u, 2u * leaf_nd);
  return wpos;
}

[[gnu::noinline]] uint32_t ar_w_emit_reg_gate(uint32_t sb, uint32_t v, uint32_t wpos) noexcept {
  const uint32_t nd = ar_rd32(ar_rd32(sb + kW_OffNetNode) + v * 4u);
  const uint32_t l0 = ar_rd32(ar_rd32(sb + kW_OffIn0) + nd * 4u);
  const uint32_t l1 = ar_rd32(ar_rd32(sb + kW_OffIn1) + nd * 4u);
  const uint32_t off_net_of = ar_rd32(sb + kW_OffNetOf);
  const uint32_t v0 = ar_rd32(off_net_of + (l0 >> 1) * 4u);
  const uint32_t v1 = ar_rd32(off_net_of + (l1 >> 1) * 4u);
  if (v0 == kArNone || v1 == kArNone) {
    return 0u;
  }
  const uint32_t dst = ar_rd32(sb + kW_ArtOff) + wpos * 4u;
  ar_wr32(dst, ar_rd8(ar_rd32(sb + kW_OffKind) + nd));
  ar_wr32(dst + 4u, v);
  ar_wr32(dst + 8u, 2u * v0 + (l0 & 1u));
  ar_wr32(dst + 12u, 2u * v1 + (l1 & 1u));
  return wpos + 4u;
}

[[gnu::noinline]] uint32_t ar_w_emit_one_gate(uint32_t sb, uint32_t v, uint32_t wpos) noexcept {
  const uint32_t nd = ar_rd32(ar_rd32(sb + kW_OffNetNode) + v * 4u);
  const uint32_t u0 = ar_rd32(ar_rd32(sb + kW_OffIn0) + nd * 4u) >> 1;
  const uint32_t u1 = ar_rd32(ar_rd32(sb + kW_OffIn1) + nd * 4u) >> 1;
  if (u0 > 0u && u1 > 0u && u0 != u1) {
    return ar_w_emit_reg_gate(sb, v, wpos);
  }
  return ar_w_emit_degen(sb, v, wpos);
}

[[gnu::noinline]] uint32_t ar_w_emit_gates_main(uint32_t sb, uint32_t wpos) noexcept {
  const uint32_t I = ar_rd32(sb + kW_I);
  const uint32_t n_nets = ar_rd32(sb + kW_NNets);
  const uint32_t nw = ar_rd32(sb + kW_Nw);
  const uint32_t art_off = ar_rd32(sb + kW_ArtOff);
  for (uint32_t v = I; v < n_nets; ++v) {
    wpos = ar_w_emit_one_gate(sb, v, wpos);
    if (wpos == 0u) {
      return 0u;
    }
  }
  for (uint32_t v = n_nets; v > I; --v) {
    ar_wr32(art_off + (wpos++) * 4u, 2u * (v - 1u));
  }
  return nw * 4u;
}

uint32_t arisca_wasm_solve_aig(uint32_t aig_off, uint32_t art_off,
                               uint32_t max_art) noexcept {
  const uint32_t sb = ar_w_setup_ctx(aig_off, art_off, max_art);
  if (sb == 0u) {
    return 0u;
  }
  if (ar_w_check_olits(sb) == 0u || ar_w_check_gates(sb) == 0u) {
    return 0u;
  }
  ar_w_init_offsets(sb);
  ar_w_zero_scratch(sb);
  ar_w_extract_all(sb);
  ar_w_mark_roots(sb);
  ar_w_mark_sweep(sb);
  ar_w_assign_gates(sb, ar_w_assign_inputs(sb));
  if (ar_w_compute_size(sb) == 0u) {
    return 0u;
  }
  uint32_t wpos = ar_w_emit_hdr(sb);
  wpos = ar_w_emit_bind_in(sb, wpos);
  wpos = ar_w_emit_out_ref(sb, wpos);
  if (wpos == 0u) {
    return 0u;
  }
  return ar_w_emit_gates_main(sb, wpos);
}

} // extern "C"
