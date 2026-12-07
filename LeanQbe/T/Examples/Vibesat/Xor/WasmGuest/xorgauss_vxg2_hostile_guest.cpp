// Hostile 0-WASI wasm32 guest for VXG2 adversarial SFI & C0-checker tests:
// Emits a forged VXG2 UNSAT certificate claiming `0 = 1` on a satisfiable CNF,
// verifying that SFI isolates host memory AND the C0 checker rejects it!
#include "wasm_span.hpp"

extern "C" uint32_t vibesat_wasm_vxg2(uint32_t in_off, uint32_t out_off,
                                      uint32_t out_max) {
  (void)in_off;
  vxg2::MemView mem = vxg2::wasm_linear_mem();
  if (out_max < 32u || (out_off & 3u) != 0u) return 0u;
  vxg2::Span<uint32_t> out = mem.mut_span<uint32_t>(out_off, 7u);
  if (out.empty()) return 0u;
  // Forged VXG2 certificate claiming clause 0 is empty BCP conflict!
  out[0] = 0x32475856u;  // "VXG2"
  out[1] = 1u;           // flags = UNSAT
  out[2] = 1u;           // n_steps = 1
  out[3] = 7u;           // total_words = 7
  out[4] = 1u;           // kStepBcp
  out[5] = 0u;           // ci = 0
  out[6] = 0xFFFFFFFFu;  // forged conflict!
  return 28u;
}
