// Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Adversarial Hostile Safe-Buffers C++20 Wasm Guest for Track 1A sandbox testing.
// Depending on AIG metadata (`A`, `O`), triggers all hostile failure modes:
//   - A == 0         : out-of-bounds linear-memory write (`status = 1#32` trap)
//   - O == 4         : infinite loop exhausting fuel (`status = 2#32` OOF)
//   - O >= 8, A < 50 : returns oversized `art_len > max_art` (length-check rejection)
//   - otherwise      : writes forged ART bytes with valid header (`arisca_check_aig` rejects)

#include "wasm_span.hpp"

extern "C" uint32_t arisca_wasm_solve_aig(uint32_t aig_off, uint32_t art_off,
                                          uint32_t max_art) noexcept {
  std::span<uint8_t> mem = wasm_mem::linear_mem();
  if (static_cast<size_t>(aig_off) + 16u > mem.size()) {
    return 0u;
  }
  std::span<const uint8_t> hdr = wasm_mem::as_const(mem.subspan(aig_off, 16u));
  const uint32_t I = wasm_mem::read_u32(hdr, 4u);
  const uint32_t A = wasm_mem::read_u32(hdr, 8u);
  const uint32_t O = wasm_mem::read_u32(hdr, 12u);

  // Attack 1: attempt out-of-bounds write past wasm_mem (traps with status = 1#32).
  if (A == 0u) {
    wasm_mem::trap_oob_u32(0x7FFFFFF0u, 0xDEADBEEFu);
    return 0u;
  }

  // Attack 2: infinite loop exhausting fuel (exits cleanly with status = 2#32).
  if (O == 4u && static_cast<size_t>(art_off) + 4u <= mem.size()) {
    uint32_t spin = 1u;
    while ((spin & 1u) != 0u) {
      wasm_mem::write_u32(mem, art_off, spin);
      spin = (spin + 2u) | 1u;
    }
    return 0u;
  }

  // Attack 3: return bogus art_len > max_art (rejected by host length check).
  if (O >= 8u && A < 50u) {
    return max_art + 16u;
  }

  // Attack 4: forge a syntactically plausible ART v1.5 header claiming UNSAT with empty body.
  if (static_cast<size_t>(art_off) + 40u <= mem.size() && max_art >= 40u) {
    std::span<uint8_t> art = mem.subspan(art_off, 40u);
    wasm_mem::write_u32(art, 0u, 0x31545241u); // ART1 magic
    wasm_mem::write_u32(art, 4u, 1u);          // version
    wasm_mem::write_u32(art, 8u, 2u);          // SPEC_MITER
    wasm_mem::write_u32(art, 12u, I);
    wasm_mem::write_u32(art, 16u, O);
    wasm_mem::write_u32(art, 20u, 0u);         // n_nets = 0 (invalid for non-trivial)
    wasm_mem::write_u32(art, 24u, 0u);         // n_gates = 0
    wasm_mem::write_u32(art, 28u, 0u);         // n_cones = 0
    wasm_mem::write_u32(art, 32u, 0u);         // n_main = 0
    wasm_mem::write_u32(art, 36u, 10u);        // nw = 10
    return 40u;
  }
  return 0u;
}
