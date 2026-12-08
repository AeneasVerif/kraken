// Freestanding 0-WASI wasm32 entrypoint for the Vibesat VXG2 GF(2) oracle.
#include "xorgauss_vxg2_core.hpp"

extern "C" uint32_t vibesat_wasm_vxg2(uint32_t in_off, uint32_t out_off,
                                      uint32_t out_max) {
  return vxg2::vxg2_solve_core(vxg2::wasm_linear_mem(), in_off, out_off,
                               out_max);
}
