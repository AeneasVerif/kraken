// Adversarial Wasm guest implementing all 7 hostile witness failure modes:
//   VinHdr.flags == 1 (or 0): forged cref
//   VinHdr.flags == 2:        bad parity mask / literal sign
//   VinHdr.flags == 3:        un-normalized / unsorted / out-of-range vars
//   VinHdr.flags == 4:        out-of-order cref in ClauseEvRec
//   VinHdr.flags == 5:        self-referential / forward / cyclic row_id
//   VinHdr.flags == 6:        out-of-bounds memory write (Wasm bounds trap)
//   VinHdr.flags == 7:        infinite loop (Wasm out-of-fuel trap)
#include "xorgauss_core.hpp"

namespace {

uint32_t emit_hostile_witness(vg::MemView mem, uint32_t out_off, uint32_t mode,
                              uint32_t c0, uint32_t c1, uint32_t v0,
                              uint32_t v1) noexcept {
  using namespace vg;
  const uint32_t total = 32u + 32u + 2u * 12u + 16u;
  auto wh = mem.mut_span<WitnessHdr>(out_off, 1u);
  auto br = mem.mut_span<BaseXorRec>(out_off + 32u, 1u);
  auto cev = mem.mut_span<ClauseEvRec>(out_off + 64u, 2u);
  auto sh = mem.mut_span<DerivStepHdr>(out_off + 88u, 1u);
  auto spay = mem.mut_span<uint32_t>(out_off + 100u, 1u);
  if (wh.empty() || br.empty() || cev.empty() || sh.empty() || spay.empty()) {
    return 0u;
  }
  uint32_t va = v0;
  uint32_t vb = v1;
  uint32_t cref_a = c0;
  uint32_t cref_b = c1;
  uint16_t mask_a = 0u;
  uint16_t mask_b = 3u;
  uint32_t src_row = 0u;

  if (mode == 1u) {
    cref_a = 0x7FFFFFF0u;  // Forged cref
  } else if (mode == 2u) {
    mask_a = 1u;           // Wrong parity mask bit for rhs = 1
  } else if (mode == 3u) {
    va = v1;               // Un-normalized unsorted/duplicate vars (va >= vb)
    vb = v0;
  } else if (mode == 4u) {
    cref_a = c1;           // Out-of-order cref (cref_a >= cref_b)
    cref_b = c0;
  } else if (mode == 5u) {
    src_row = 1u;          // Self-ref row_id (row_id == n_base + 0 == 1)
  }

  wh[0] = WitnessHdr{kVxgMagic, kAbiVersion, kVxgFlagUnsat, 1u, 2u, 0u, 1u,
                     total, 0u};
  br[0] = BaseXorRec{kBaseClauseXor, 2u, 1u, 0u, 0u, 2u,
                     {{va, vb, 0u, 0u, 0u}}};
  cev[0] = ClauseEvRec{cref_a, 0u, mask_a, 0u};
  cev[1] = ClauseEvRec{cref_b, 0u, mask_b, 0u};
  sh[0] = DerivStepHdr{1u, 1u, 0u, 1u, 0u, {{0u, 0u, 0u}}};
  spay[0] = src_row;
  return total;
}

}  // namespace

extern "C" uint32_t vibesat_wasm_xorgauss(uint32_t in_off, uint32_t out_off,
                                          uint32_t out_max) {
  using namespace vg;
  const MemView mem = wasm_linear_mem();
  auto inh = mem.span<VinHdr>(in_off, 1u);
  if (inh.empty()) return detail::write_empty_witness(mem, out_off);
  const VinHdr& hdr = inh[0];
  const uint32_t mode = (hdr.flags == 0u) ? 1u : static_cast<uint32_t>(hdr.flags);

  if (mode == 6u) {
    // OOB write trap beyond linear memory size
    const uint32_t oob = 0x7FFFFFF0u;
    auto bad = MemView{nullptr, oob + 8u}.mut_span<uint32_t>(oob, 1u);
    bad[0] = 0xDEADBEEFu;
    return bad[0];
  }
  if (mode == 7u) {
    // Infinite loop -> Out-of-fuel trap
    volatile uint32_t acc = out_off;
    for (;;) {
      acc = acc * 1664525u + 1013904223u;
    }
  }
  if (out_max < 104u) return 0u;

  uint32_t c0 = 0u;
  uint32_t c1 = 1u;
  uint32_t v0 = 0u;
  uint32_t v1 = (hdr.n_vars > 1u) ? 1u : 0u;
  if (hdr.n_clauses >= 2u && hdr.bins_off > hdr.clauses_off) {
    auto cw = mem.span<uint32_t>(hdr.clauses_off,
                                 (hdr.bins_off - hdr.clauses_off) >> 2);
    if (cw.size() >= 2u) {
      c0 = cw[0];
      const uint32_t sz0 = cw[1];
      if (2u + sz0 + 2u <= cw.size()) c1 = cw[2u + sz0];
    }
  }
  return emit_hostile_witness(mem, out_off, mode, c0, c1, v0, v1);
}
