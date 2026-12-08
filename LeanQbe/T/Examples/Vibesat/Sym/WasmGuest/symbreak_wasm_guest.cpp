// Freestanding 0-WASI wasm32 entrypoint for the Vibesat VSB1 symmetry finder.
#include "symbreak_core.hpp"

extern "C" uint32_t vibesat_wasm_symbreak(uint32_t in_off, uint32_t out_off,
                                          uint32_t out_max) {
  return vsb::symbreak_solve_core(vsb::wasm_linear_mem(), in_off, out_off,
                                  out_max);
}
