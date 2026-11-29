// Freestanding 0-WASI wasm32 entrypoint for the Vibesat XorGauss guest.
// Exports a single function with 3 params <= maxWasmParams (4), 1 result <= maxWasmResults (2).
#include "xorgauss_core.hpp"

extern "C" uint32_t vibesat_wasm_xorgauss(uint32_t in_off, uint32_t out_off,
                                          uint32_t out_max) {
  return vg::xorgauss_solve_core(vg::wasm_linear_mem(), in_off, out_off,
                                 out_max);
}
