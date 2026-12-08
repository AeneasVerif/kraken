// Freestanding 0-WASI wasm32 entrypoint for the VibeBV Bitwuzla-style Prop SLS guest.
// Exports a single function with 3 params <= maxWasmParams (4), 1 result <= maxWasmResults (2).
#include "bvprop_core.hpp"

extern "C" uint32_t bvprop_wasm_solve(uint32_t in_off, uint32_t out_off,
                                      uint32_t out_max) {
  return bvprop::bvprop_solve_core(bvprop::wasm_linear_mem(), in_off, out_off,
                                   out_max);
}
