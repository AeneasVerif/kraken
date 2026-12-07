// Hostile 0-WASI wasm32 guest for VSB1 adversarial SFI & C0-checker tests:
// Modes controlled by `in_u32[0]` or `out_off`:
// - Emits a forged VSB1 certificate claiming variable 0 <-> variable 1 is a
//   symmetry on an asymmetric CNF without valid clause witnesses, verifying
//   that SFI isolates host memory AND the verified C0 checker rejects it!
#include "wasm_span.hpp"

extern "C" uint32_t vibesat_wasm_symbreak(uint32_t in_off, uint32_t out_off,
                                          uint32_t out_max) {
  vsb::MemView mem = vsb::wasm_linear_mem();
  if (out_max < 64u || (out_off & 3u) != 0u) return 0u;
  vsb::Span<const uint32_t> hdr = mem.span<uint32_t>(in_off, 4u);
  if (hdr.empty() || hdr[1] < 2u || hdr[2] < 1u) return 0u;
  vsb::Span<uint32_t> out = mem.mut_span<uint32_t>(out_off, 14u);
  if (out.empty()) return 0u;
  // Forged 14-word VSB1 certificate swapping var 0 <-> var 1 with bogus witness
  out[0] = 0x31425356u;  // "VSB1"
  out[1] = 2u;           // n_ord = 2
  out[2] = 1u;           // n_gens = 1
  out[3] = 14u;          // total_words = 14
  out[4] = 0u;           // ord[0] = 0
  out[5] = 1u;           // ord[1] = 1
  out[6] = 2u;           // n_supp = 2
  out[7] = 0u;           // n_touch = 0 (lies that 0 clauses are touched!)
  out[8] = 1u;           // sbp_len = 1
  out[9] = 0u;           // v_0 = 0
  out[10] = 2u;          // img_0 = 2*1
  out[11] = 1u;          // v_1 = 1
  out[12] = 0u;          // img_1 = 2*0
  out[13] = 0u;          // idx_0 = 0
  return 56u;
}
