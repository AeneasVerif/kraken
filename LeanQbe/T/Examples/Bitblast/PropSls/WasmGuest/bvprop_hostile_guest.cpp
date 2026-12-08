// Hostile 0-WASI wasm32 guest returning forged/invalid BVM1 models to verify
// SFI isolation + verified C0 BVP1 evaluator rejection.
#include "bvprop_core.hpp"

extern "C" uint32_t bvprop_wasm_solve(uint32_t in_off, uint32_t out_off,
                                      uint32_t out_max) {
  using namespace bvprop;
  const MemView mem = wasm_linear_mem();
  auto hdr = mem.span<uint32_t>(in_off, 8u);
  if (hdr.empty() || out_max < 24u) return 0u;
  const uint32_t n_vars = hdr[2];
  auto out = mem.mut_span<uint32_t>(out_off, 6u);
  if (out.empty()) return 0u;
  // Forge a syntactically valid BVM1 header with bogus values (0xDEADBEEF).
  out[0] = kBvmMagic;
  out[1] = kBvmVer;
  out[2] = n_vars;
  out[3] = 2u;
  out[4] = 0xDEADBEEFu;
  out[5] = 0xCAFEBABEu;
  return 24u;
}
