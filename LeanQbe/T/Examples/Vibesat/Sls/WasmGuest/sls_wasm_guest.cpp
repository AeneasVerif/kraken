// Freestanding 0-WASI wasm32 entrypoint for the Vibesat CCAnr/PAWS SLS guest.
// Exports a single acyclic function `vibesat_wasm_sls(in_off, out_off, max_flips) -> out_len`.
#include "ccanr_core.hpp"

extern "C" uint32_t vibesat_wasm_sls(uint32_t in_off, uint32_t out_off,
                                     uint32_t max_flips) {
  return vsls::ccanr_solve_core(vsls::wasm_linear_mem(), in_off, out_off,
                                max_flips);
}
