// Hostile 0-WASI wasm32 SLS guest for soundness testing: always claims SAT (`status = 1`)
// with an all-false assignment regardless of the input CNF, verifying that host `check_model`
// catches bogus Wasm witnesses and falls back cleanly to verified CDCL.
#include "ccanr_core.hpp"

extern "C" uint32_t vibesat_wasm_sls(uint32_t in_off, uint32_t out_off,
                                     uint32_t /*max_flips*/) {
  const auto mem = vsls::wasm_linear_mem();
  const auto hdr = mem.span<uint32_t>(in_off, 8u);
  if (hdr.size() < 8u || hdr[0] != vsls::kVsl1Magic) return 0u;
  const uint32_t n_vars = hdr[2];
  auto out_hdr = mem.mut_span<uint32_t>(out_off, 4u);
  auto out_asgn = mem.mut_span<int8_t>(out_off + 16u, n_vars);
  if (out_hdr.size() < 4u || out_asgn.size() < n_vars) return 0u;
  out_hdr[0] = vsls::kVso1Magic;
  out_hdr[1] = 1u;  // Hostile false claim: SAT!
  out_hdr[2] = n_vars;
  out_hdr[3] = 0u;
  for (uint32_t v = 0u; v < n_vars; ++v) {
    out_asgn[v] = static_cast<int8_t>(-1);
  }
  return 16u + n_vars;
}
