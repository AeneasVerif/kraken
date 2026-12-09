/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Full
public import LeanQbe.T.Examples.Bitblast.Src.Full
public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.Sundance.Src.Cnf
public import LeanQbe.T.Examples.Sundance.Src.BvLower
public import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
public import LeanQbe.T.Examples.Sundance.Src.KissatBridgeBase
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Examples.Sundance.Src.Cnf
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
meta import LeanQbe.T.Examples.Sundance.Src.KissatBridgeBase
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# `Sundance.Src.KissatBridge`: `C0++` SAT/BV Backend Adapter & `StepOp` Certificate Router

Links Sundance's `C0++` `QF_BV` pipeline (`BvLower` + `BvPolyEmit`) directly to LeanQbe's verified
backends (`Bitblast.bv_solve_bytes`, `GrindCheckers.BvPoly.bvpoly_check_bytes`,
`Kissat.kissat_solve_bytes`, and `LratBytes.lrat_check_bytes`):

1. **Strict `StepOp` Disambiguation (`sundance_bv_verify_step`)**: routes sub-certificates strictly
   by `StepHeader.opc` (`StepOp.subBvp = 0x0085` -> 64-bit `bvpoly_check_bytes`,
   `StepOp.subArt = 0x0088` -> 32-bit `bv_solve_bytes == 20`,
   `StepOp.subLrat = 0x0083` -> `lrat_check_bytes == 1`), NEVER sniffing `"BVP1"` magic bytes!
2. **End-to-End `QF_BV` Solver (`sundance_bv_solve_prob`)**: tries `BvPolyEmit` fast-path (`0x0085`)
   first (self-checked by `bvpoly_check_bytes`), falling through to `BvLower` + `bv_solve_bytes`
   (`0x0088` `CPCP` certificate on `20 = UNSAT`, or `"BVMD"` concrete `BitVec w` model extracted
   from `BVHdr` + `Kissat` `FullHdr.values` on `10 = SAT`).
3. **SAT + Binary `LRAT` Capture (`sundance_sat_solve_dimacs`)**: drives `kissat_solve_bytes` and,
   on UNSAT, captures a 1-UIP RUP binary LRAT proof verified by `lrat_check_bytes == 1` (`0x0083`).

Strictly data-pure (`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports; private
`import LeanQbe.T.Frontend.C0.Cpp.Elab` per M3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.KissatBridge

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Sundance.Src.BvLower
open LeanQbe.T.Examples.Sundance.Src.BvPolyEmit

@[expose] public section

/-! ## 3. `StepOp` Router & `CPCP` Certificate Verifier (`kissat_bridge_cert`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_bridge_cert "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  bool bv_validate(const u8 *prog_ptr, u64 prog_len);
  bool bv_init_workspace(u8 *h, u8 *work_base, u64 avail, const u8 *prog_ptr);
  bool bv_eval_program(u8 *h);
  void bv_coi_mark(u8 *h, u32 root);
  bool bv_dimacs_write(u8 *h, u32 root);
  u64 bv_solve_bytes(const u8 *prog_ptr, u64 prog_len,
                     u8 *work_ptr, u64 work_cap, u64 fuel);
  u64 bvpoly_check_bytes(const u8 *prob, u64 plen, const u8 *cert, u64 clen,
                         u8 *work, u64 wlen);
  u64 lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                       u8 *work_ptr, u64 work_len);
  u64 sundance_bv_lower_sub_art(const u8 *prob_ptr, u64 prob_len,
                                u8 *out_ptr, u64 out_cap,
                                u8 *work_ptr, u64 work_cap);
  u64 sundance_bvpoly_try_emit(const u8 *prob_ptr, u64 prob_len,
                               u8 *out_ptr, u64 out_cap,
                               u8 *work_ptr, u64 work_cap);
}

namespace sundance::bv {

u64 skip_dimacs_ws(const u8 *buf, u64 pos, u64 end);
bool parse_dimacs_for_lrat(LratCapCtx & g, const u8 *cnf, u64 cnf_len);

static inline u64 bvp32_wire_bytes(const u8 *prog_ptr, u64 max_len) {
  if (prog_ptr == nullptr || max_len < 32ULL) { return 0ULL; }
  if (read_u32_le(prog_ptr, 0ULL) != BVP_WIRE_MAGIC ||
      read_u32_le(prog_ptr, 4ULL) != BVP_WIRE_VERSION) {
    return 0ULL;
  }
  u64 nv = static_cast<u64>(read_u32_le(prog_ptr, 8ULL));
  u64 nn = static_cast<u64>(read_u32_le(prog_ptr, 12ULL));
  u64 nc = static_cast<u64>(read_u32_le(prog_ptr, 16ULL));
  if (nv > 0x1000000ULL || nn == 0ULL || nn > 0x10000000ULL || nc > 0x40000000ULL) {
    return 0ULL;
  }
  u64 bytes = (8ULL + (nv << 1) + nc + nn * 5ULL) << 2;
  return (bytes <= max_len) ? bytes : 0ULL;
}

u64 kb_verify_sub_art_lrat(const u8 *prog_ptr, u64 prog_len,
                           const u8 *lrat_ptr, u64 lrat_len,
                           u8 *work_ptr, u64 work_cap) {
  if (!bv_validate(prog_ptr, prog_len)) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap < pad + KB_BV_HDR_BYTES) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  if (!bv_init_workspace(wbase, wbase, avail, prog_ptr)) { return 0ULL; }
  if (!bv_eval_program(wbase)) { return 0ULL; }
  KbBvHdr *h = reinterpret_cast<KbBvHdr *>(wbase);
  u32 root_lit = reinterpret_cast<const u32 *>(h->slice_off_ptr)[h->root_node];
  if (root_lit == 0u) { return 1ULL; }
  if (root_lit == 1u) { return 0ULL; }
  h->marks_ptr = h->aig_ptr + (static_cast<u64>(h->aig_len) << 3);
  if (h->marks_ptr > h->work_end ||
      static_cast<u64>(h->aig_len) > h->work_end - h->marks_ptr) {
    return 0ULL;
  }
  bv_coi_mark(wbase, root_lit);
  if (!bv_dimacs_write(wbase, root_lit)) { return 0ULL; }
  const u8 *dptr = reinterpret_cast<const u8 *>(h->dimacs_start);
  u64 dlen = static_cast<u64>(h->dimacs_len);
  u64 kcap = h->dimacs_start - reinterpret_cast<u64>(wbase);
  if (lrat_ptr == nullptr) { return 0ULL; }
  u64 rc = lrat_check_bytes(dptr, dlen, lrat_ptr, lrat_len, wbase, kcap);
  return (rc == 1ULL) ? 1ULL : 0ULL;
}

// STRICT StepOp DISPATCHER: routes strictly on (step_opc_flags & 0xFFFFu) with flags == 0,
// NEVER by sniffing \"BVP1\" (0x31505642) magic bytes!
extern \"C\" u64 sundance_bv_verify_step(u32 step_opc_flags,
                                         const u8 *aux_ptr, u64 aux_len,
                                         u8 *work_ptr, u64 work_cap, u64 fuel) {
  if (aux_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  if ((step_opc_flags >> 16) != 0u) { return 0ULL; }
  u32 opc = step_opc_flags & 0xFFFFu;
  u64 eff_fuel = (fuel == 0ULL) ? DEFAULT_SOLVE_FUEL : fuel;
  if (opc == STEP_OP_SUB_BVP) {
    if (aux_len < 16ULL) { return 0ULL; }
    u64 plen = read_u64_le(aux_ptr, 0ULL);
    u64 clen = read_u64_le(aux_ptr, 8ULL);
    if (plen > aux_len - 16ULL || clen != aux_len - 16ULL - plen) { return 0ULL; }
    u64 rc = bvpoly_check_bytes(aux_ptr + 16ULL, plen, aux_ptr + 16ULL + plen, clen,
                                work_ptr, work_cap);
    return (rc == 1ULL) ? 1ULL : 0ULL;
  }
  if (opc == STEP_OP_SUB_ART) {
    u64 plen = bvp32_wire_bytes(aux_ptr, aux_len);
    if (plen == 0ULL) { return 0ULL; }
    if (plen == aux_len) {
      u64 rc = bv_solve_bytes(aux_ptr, aux_len, work_ptr, work_cap, eff_fuel);
      return (rc == 20ULL) ? 1ULL : 0ULL;
    }
    u64 tail_off = align8_u64(plen);
    if (tail_off > aux_len || 16ULL > aux_len - tail_off) { return 0ULL; }
    u64 lrat_off = static_cast<u64>(read_u32_le(aux_ptr, tail_off + 8ULL));
    u64 lrat_len = static_cast<u64>(read_u32_le(aux_ptr, tail_off + 12ULL));
    if (lrat_off > aux_len || lrat_len > aux_len - lrat_off) { return 0ULL; }
    return kb_verify_sub_art_lrat(aux_ptr, plen, aux_ptr + lrat_off, lrat_len,
                                  work_ptr, work_cap);
  }
  if (opc == STEP_OP_SUB_LRAT) {
    if (aux_len < 16ULL) { return 0ULL; }
    u64 dlen = read_u64_le(aux_ptr, 0ULL);
    u64 llen = read_u64_le(aux_ptr, 8ULL);
    if (dlen > aux_len - 16ULL || llen != aux_len - 16ULL - dlen) { return 0ULL; }
    u64 rc = lrat_check_bytes(aux_ptr + 16ULL, dlen, aux_ptr + 16ULL + dlen, llen,
                              work_ptr, work_cap);
    return (rc == 1ULL) ? 1ULL : 0ULL;
  }
  return 0ULL;
}

u64 emit_cpcp_sub_cert(ProbView const & pv, u32 sub_step_opc,
                       const u8 *aux_src, u64 aux_len,
                       u8 *out_ptr, u64 out_cap) {
  u32 opc = sub_step_opc & 0xFFFFu;
  if (opc != STEP_OP_SUB_BVP && opc != STEP_OP_SUB_ART) { return 0ULL; }
  u64 bvp_plen = 0ULL;
  u64 bvp_clen = 0ULL;
  u64 art_plen = 0ULL;
  const u8 *payload_ptr = aux_src;
  u64 payload_len = aux_len;
  u32 sub_n_arg = 2u;
  if (opc == STEP_OP_SUB_BVP) {
    if (aux_len < 16ULL) { return 0ULL; }
    bvp_plen = read_u64_le(aux_src, 0ULL);
    bvp_clen = read_u64_le(aux_src, 8ULL);
    if (bvp_plen > aux_len - 16ULL || bvp_clen != aux_len - 16ULL - bvp_plen) { return 0ULL; }
    payload_ptr = aux_src + 16ULL;
    payload_len = bvp_plen + bvp_clen;
    sub_n_arg = 4u;
  } else {
    art_plen = bvp32_wire_bytes(aux_src, aux_len);
    if (art_plen == 0ULL) { return 0ULL; }
  }
  u32 bool_sid = CPC_NONE_ID;
  for (u32 s = 0u; s < pv.n_sorts; s = s + 1u) {
    if (pv.sort_kind(s) == SORT_BOOL) { bool_sid = s; break; }
  }
  u32 n_sorts_x = 0u;
  if (bool_sid == CPC_NONE_ID) {
    bool_sid = pv.n_sorts;
    n_sorts_x = 1u;
  }
  u32 false_tid = CPC_NONE_ID;
  for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
    if (pv.node_op(i) == NOP_BOOL_FALSE && pv.node_ar(i) == AR_INLINE0 &&
        pv.node_a0(i) == 0u && pv.node_a1(i) == 0u && pv.node_sort(i) == bool_sid) {
      false_tid = i;
      break;
    }
  }
  u32 n_nodes_x = 0u;
  if (false_tid == CPC_NONE_ID) {
    false_tid = pv.n_nodes;
    n_nodes_x = 1u;
  }
  u32 na = pv.n_asserts;
  u32 extra_and_steps = 0u;
  if (opc == STEP_OP_SUB_BVP) {
    for (u32 i = 0u; i < pv.n_nodes; i = i + 1u) {
      if (pv.node_op(i) == NOP_AND) { extra_and_steps = extra_and_steps + pv.child_count(i); }
    }
  }
  // Exact pre-pass to count projected CNF_AND_POS steps reachable from top-level AND assertions.
  u32 n_proj = 0u;
  if (opc == STEP_OP_SUB_BVP && extra_and_steps > 0u) {
    for (u32 k = 0u; k < na; k = k + 1u) {
      u32 ak = pv.get_assert(k);
      if (pv.node_op(ak) == NOP_AND) { n_proj = n_proj + pv.child_count(ak); }
    }
  }
  u32 n_prior = na + n_proj;
  u32 n_steps = n_prior + 1u;
  u32 step_words = na * 5u + n_proj * 6u + (4u + n_prior + sub_n_arg);
  u64 aux_aligned = align8_u64(payload_len);
  if (aux_aligned > 0x7FFFFFFFULL) { return 0ULL; }
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 lit_x_off  = align8_u64(pool_x_off);
  u64 step_off   = align8_u64(lit_x_off);
  u64 aux_off    = align8_u64(step_off + static_cast<u64>(step_words) * 4ULL);
  u64 total      = align8_u64(aux_off + aux_aligned);
  if (out_ptr == nullptr || total > out_cap) { return 0ULL; }
  for (u64 z = 0ULL; z < aux_off; z = z + 1ULL) { out_ptr[z] = 0u; }
  write_u32_le(out_ptr, 0ULL, CPC_CERT_MAGIC);
  write_u32_le(out_ptr, 4ULL, CPC_WIRE_VERSION);
  write_u32_le(out_ptr, 8ULL, n_sorts_x);
  write_u32_le(out_ptr, 12ULL, 0u);
  write_u32_le(out_ptr, 16ULL, n_nodes_x);
  write_u32_le(out_ptr, 20ULL, 0u);
  write_u32_le(out_ptr, 24ULL, 0u);
  write_u32_le(out_ptr, 28ULL, n_steps);
  write_u32_le(out_ptr, 32ULL, step_words);
  write_u32_le(out_ptr, 36ULL, 0u);
  write_u32_le(out_ptr, 40ULL, 65536u);
  write_u32_le(out_ptr, 44ULL, static_cast<u32>(aux_aligned));
  if (n_sorts_x == 1u) {
    write_u32_le(out_ptr, sort_x_off + 0ULL, bool_sid);
    write_u32_le(out_ptr, sort_x_off + 4ULL, SORT_BOOL);
    write_u32_le(out_ptr, sort_x_off + 8ULL, 0u);
    write_u32_le(out_ptr, sort_x_off + 12ULL, 0u);
  }
  if (n_nodes_x == 1u) {
    write_u32_le(out_ptr, node_x_off + 0ULL, 0u);
    write_u32_le(out_ptr, node_x_off + 4ULL, 0u);
    write_u32_le(out_ptr, node_x_off + 8ULL, NOP_BOOL_FALSE | (AR_INLINE0 << 16));
    write_u32_le(out_ptr, node_x_off + 12ULL, bool_sid);
  }
  u64 spos = step_off;
  for (u32 k = 0u; k < na; k = k + 1u) {
    write_u32_le(out_ptr, spos + 0ULL, STEP_OP_ASSUME);
    write_u32_le(out_ptr, spos + 4ULL, pv.get_assert(k));
    write_u32_le(out_ptr, spos + 8ULL, 0u);
    write_u32_le(out_ptr, spos + 12ULL, 1u);
    write_u32_le(out_ptr, spos + 16ULL, k);
    spos = spos + 20ULL;
  }
  if (n_proj > 0u) {
    for (u32 k = 0u; k < na; k = k + 1u) {
      u32 ak = pv.get_assert(k);
      if (pv.node_op(ak) == NOP_AND) {
        u32 nc = pv.child_count(ak);
        for (u32 j = 0u; j < nc; j = j + 1u) {
          write_u32_le(out_ptr, spos + 0ULL, STEP_OP_CNF_AND_POS);
          write_u32_le(out_ptr, spos + 4ULL, pv.child_at(ak, j));
          write_u32_le(out_ptr, spos + 8ULL, 0u);
          write_u32_le(out_ptr, spos + 12ULL, 2u);
          write_u32_le(out_ptr, spos + 16ULL, ak);
          write_u32_le(out_ptr, spos + 20ULL, j);
          spos = spos + 24ULL;
        }
      }
    }
  }
  write_u32_le(out_ptr, spos + 0ULL, opc);
  write_u32_le(out_ptr, spos + 4ULL, false_tid);
  write_u32_le(out_ptr, spos + 8ULL, n_prior);
  write_u32_le(out_ptr, spos + 12ULL, sub_n_arg);
  spos = spos + 16ULL;
  for (u32 k = 0u; k < n_prior; k = k + 1u) {
    write_u32_le(out_ptr, spos, k);
    spos = spos + 4ULL;
  }
  if (opc == STEP_OP_SUB_BVP) {
    write_u32_le(out_ptr, spos + 0ULL, 0u);
    write_u32_le(out_ptr, spos + 4ULL, static_cast<u32>(bvp_plen));
    write_u32_le(out_ptr, spos + 8ULL, static_cast<u32>(bvp_plen));
    write_u32_le(out_ptr, spos + 12ULL, static_cast<u32>(bvp_clen));
  } else {
    write_u32_le(out_ptr, spos + 0ULL, 0u);
    write_u32_le(out_ptr, spos + 4ULL, static_cast<u32>(art_plen));
  }
  for (u64 b = 0ULL; b < payload_len; b = b + 1ULL) {
    out_ptr[aux_off + b] = payload_ptr[b];
  }
  for (u64 b = payload_len; b < aux_aligned; b = b + 1ULL) {
    out_ptr[aux_off + b] = 0u;
  }
  return total;
}

} // namespace sundance::bv
"

/-! ## 3a. `CPCP` Certificate Replay Checker (`kissat_bridge_chk`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_bridge_chk "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  u64 bvpoly_check_bytes(const u8 *prob, u64 plen, const u8 *cert, u64 clen,
                         u8 *work, u64 wlen);
  u64 lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                       u8 *work_ptr, u64 work_len);
  u64 sundance_bv_lower_sub_art(const u8 *prob_ptr, u64 prob_len,
                                u8 *out_ptr, u64 out_cap,
                                u8 *work_ptr, u64 work_cap);
  u64 sundance_bvpoly_try_emit(const u8 *prob_ptr, u64 prob_len,
                               u8 *out_ptr, u64 out_cap,
                               u8 *work_ptr, u64 work_cap);
}

namespace sundance::bv {

u64 skip_dimacs_ws(const u8 *buf, u64 pos, u64 end);
bool parse_dimacs_for_lrat(LratCapCtx & g, const u8 *cnf, u64 cnf_len);
u64 kb_verify_sub_art_lrat(const u8 *prog_ptr, u64 prog_len,
                           const u8 *lrat_ptr, u64 lrat_len,
                           u8 *work_ptr, u64 work_cap);

static inline bool bytes_eq(const u8 *a, const u8 *b, u64 len) {
  for (u64 i = 0ULL; i < len; i = i + 1ULL) {
    if (a[i] != b[i]) { return false; }
  }
  return true;
}

static inline bool zero_pad_ok(const u8 *buf, u64 start, u64 end) {
  for (u64 i = start; i < end; i = i + 1ULL) {
    if (buf[i] != 0u) { return false; }
  }
  return true;
}

static inline u32 combined_sort_kind(ProbView const & pv, const u8 *cert_ptr,
                                     u64 sort_x_off, u32 n_sorts_x, u32 sid) {
  if (sid < pv.n_sorts) { return pv.sort_kind(sid); }
  u32 x = sid - pv.n_sorts;
  if (x < n_sorts_x) {
    return read_u32_le(cert_ptr, sort_x_off + static_cast<u64>(x) * 16ULL + 4ULL);
  }
  return 0xFFFFFFFFu;
}

static inline u32 combined_node_op(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_op(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 8ULL) & 0xFFFFu;
}

static inline u32 combined_node_ar(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_ar(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 8ULL) >> 16;
}

static inline u32 combined_node_a0(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_a0(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 0ULL);
}

static inline u32 combined_node_a1(ProbView const & pv, const u8 *cert_ptr,
                                   u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_a1(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 4ULL);
}

static inline u32 combined_node_sid(ProbView const & pv, const u8 *cert_ptr,
                                    u64 node_x_off, u32 tid) {
  if (tid < pv.n_nodes) { return pv.node_sort(tid); }
  u64 off = node_x_off + static_cast<u64>(tid - pv.n_nodes) * 16ULL;
  return read_u32_le(cert_ptr, off + 12ULL);
}

u64 kb_build_cited_prob(ProbView const & pv, const u32 *cited_asserts,
                        u32 n_cited, u8 *dst, u64 dst_cap) {
  u64 prefix_len = pv.assert_off;
  u64 new_lemma_off = align8_u64(prefix_len + static_cast<u64>(n_cited) * 4ULL);
  u64 new_dt_off = align8_u64(new_lemma_off + static_cast<u64>(pv.n_lemmas) * 4ULL);
  u64 new_total = align8_u64(new_dt_off + static_cast<u64>(pv.n_dt) * 4ULL);
  if (new_total > dst_cap || new_total > 0xFFFFFFFFULL) { return 0ULL; }
  for (u64 i = 0ULL; i < prefix_len; i = i + 1ULL) { dst[i] = pv.base[i]; }
  for (u64 i = prefix_len; i < new_total; i = i + 1ULL) { dst[i] = 0u; }
  write_u32_le(dst, 28ULL, n_cited);
  write_u32_le(dst, 40ULL, static_cast<u32>(new_total));
  write_u32_le(dst, 44ULL, 0u);
  for (u32 k = 0u; k < n_cited; k = k + 1u) {
    write_u32_le(dst, prefix_len + static_cast<u64>(k) * 4ULL, cited_asserts[k]);
  }
  u64 old_lemma_off = align8_u64(pv.assert_off + static_cast<u64>(pv.n_asserts) * 4ULL);
  u64 old_dt_off = align8_u64(old_lemma_off + static_cast<u64>(pv.n_lemmas) * 4ULL);
  for (u32 k = 0u; k < pv.n_lemmas; k = k + 1u) {
    u32 lv = read_u32_le(pv.base, old_lemma_off + static_cast<u64>(k) * 4ULL);
    write_u32_le(dst, new_lemma_off + static_cast<u64>(k) * 4ULL, lv);
  }
  for (u32 k = 0u; k < pv.n_dt; k = k + 1u) {
    u32 dv = read_u32_le(pv.base, old_dt_off + static_cast<u64>(k) * 4ULL);
    write_u32_le(dst, new_dt_off + static_cast<u64>(k) * 4ULL, dv);
  }
  return new_total;
}

static inline u32 lookup_lit_map(const u8 *lm_ptr, u32 n_lits, u32 var_id) {
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    if (read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL) == var_id) {
      return read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL + 4ULL);
    }
  }
  return CPC_NONE_ID;
}

static inline bool dimacs_lit_matches_term(ProbView const & pv, const u8 *cert_ptr,
                                           u64 node_x_off, u32 n_nodes_x,
                                           const u8 *lm_ptr, u32 n_lits,
                                           i32 lit, u32 term_tid) {
  u32 v = abs_lit32(lit);
  u32 mapped = lookup_lit_map(lm_ptr, n_lits, v);
  if (mapped == CPC_NONE_ID) { return false; }
  if (lit > 0) { return mapped == term_tid; }
  u32 op = combined_node_op(pv, cert_ptr, node_x_off, term_tid);
  u32 ar = combined_node_ar(pv, cert_ptr, node_x_off, term_tid);
  u32 a0 = combined_node_a0(pv, cert_ptr, node_x_off, term_tid);
  (void)n_nodes_x;
  return (op == NOP_NOT && ar == AR_INLINE1 && a0 == mapped);
}

bool kb_validate_cert_ext(ProbView const & pv, const u8 *cert_ptr, u64 cert_len) {
  if (read_u32_le(cert_ptr, 0ULL) != CPC_CERT_MAGIC ||
      read_u32_le(cert_ptr, 4ULL) != CPC_WIRE_VERSION) {
    return false;
  }
  if ((read_u32_le(cert_ptr, 40ULL) & 7u) != 0u) { return false; }
  if (read_u32_le(cert_ptr, 48ULL) != 0u || read_u32_le(cert_ptr, 52ULL) != 0u ||
      read_u32_le(cert_ptr, 56ULL) != 0u || read_u32_le(cert_ptr, 60ULL) != 0u) {
    return false;
  }
  u32 n_sorts_x  = read_u32_le(cert_ptr, 8ULL);
  u32 n_syms_x   = read_u32_le(cert_ptr, 12ULL);
  u32 n_nodes_x  = read_u32_le(cert_ptr, 16ULL);
  u32 n_pool_x   = read_u32_le(cert_ptr, 20ULL);
  u32 n_lit_x    = read_u32_le(cert_ptr, 24ULL);
  u32 n_steps    = read_u32_le(cert_ptr, 28ULL);
  u32 step_words = read_u32_le(cert_ptr, 32ULL);
  u32 aux_bytes  = read_u32_le(cert_ptr, 44ULL);
  if (n_sorts_x > 0x1000000u || n_syms_x > 0x1000000u || n_nodes_x > 0x1000000u ||
      n_pool_x > 0x4000000u || n_lit_x > 0x4000000u || n_steps == 0u ||
      n_steps > 0x1000000u || step_words > 0x4000000u) {
    return false;
  }
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off + static_cast<u64>(n_syms_x) * 16ULL);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 pool_x_raw_end = pool_x_off + static_cast<u64>(n_pool_x) * 4ULL;
  u64 lit_x_off  = align8_u64(pool_x_raw_end);
  u64 step_off   = align8_u64(lit_x_off + static_cast<u64>(n_lit_x) * 8ULL);
  u64 step_end   = step_off + static_cast<u64>(step_words) * 4ULL;
  u64 aux_off    = align8_u64(step_end);
  u64 aux_raw_end = aux_off + static_cast<u64>(aux_bytes);
  u64 total      = align8_u64(aux_raw_end);
  if (total > cert_len) { return false; }
  if (!zero_pad_ok(cert_ptr, pool_x_raw_end, lit_x_off) ||
      !zero_pad_ok(cert_ptr, step_end, aux_off) ||
      !zero_pad_ok(cert_ptr, aux_raw_end, total)) {
    return false;
  }
  u32 tot_sorts = pv.n_sorts + n_sorts_x;
  u32 tot_syms  = pv.n_syms + n_syms_x;
  for (u32 s = 0u; s < n_sorts_x; s = s + 1u) {
    u64 soff = sort_x_off + static_cast<u64>(s) * 16ULL;
    u32 gsid = pv.n_sorts + s;
    u32 sk = read_u32_le(cert_ptr, soff + 4ULL);
    u32 sa = read_u32_le(cert_ptr, soff + 8ULL);
    u32 sb = read_u32_le(cert_ptr, soff + 12ULL);
    if (read_u32_le(cert_ptr, soff) != gsid || sk > 9u) { return false; }
    if (sk == SORT_BV && (sa == 0u || sa > MAX_BV_WIDTH || sb != 0u)) { return false; }
    if (sk == 4u && (sa >= gsid || sb >= gsid)) { return false; }
    if (sk == 6u && (sa >= gsid || sb != 0u)) { return false; }
  }
  for (u32 y = 0u; y < n_syms_x; y = y + 1u) {
    u64 yoff = sym_x_off + static_cast<u64>(y) * 16ULL;
    u32 ka = read_u32_le(cert_ptr, yoff + 4ULL);
    u32 rsid = read_u32_le(cert_ptr, yoff + 8ULL);
    u32 poff = read_u32_le(cert_ptr, yoff + 12ULL);
    u32 arity = ka & 0xFFFFFFu;
    if (read_u32_le(cert_ptr, yoff) != pv.n_syms + y || (ka >> 24) > 3u ||
        rsid >= tot_sorts || static_cast<u64>(poff) + static_cast<u64>(arity) > n_pool_x) {
      return false;
    }
    for (u32 j = 0u; j < arity; j = j + 1u) {
      if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(poff + j) * 4ULL) >= tot_sorts) {
        return false;
      }
    }
  }
  for (u32 i = 0u; i < n_nodes_x; i = i + 1u) {
    u64 noff = node_x_off + static_cast<u64>(i) * 16ULL;
    u32 gid = pv.n_nodes + i;
    u32 a0 = read_u32_le(cert_ptr, noff + 0ULL);
    u32 a1 = read_u32_le(cert_ptr, noff + 4ULL);
    u32 op_ar = read_u32_le(cert_ptr, noff + 8ULL);
    u32 op = op_ar & 0xFFFFu;
    u32 ar = op_ar >> 16;
    u32 sid = read_u32_le(cert_ptr, noff + 12ULL);
    if (sid >= tot_sorts || ar > AR_SYMAPP) { return false; }
    if (ar == AR_INLINE0 && (a0 != 0u || a1 != 0u)) { return false; }
    if (ar == AR_INLINE1 && a0 >= gid) { return false; }
    if (ar == AR_INLINE2 && (a0 >= gid || a1 >= gid)) { return false; }
    if (ar == AR_LITERAL && static_cast<u64>(a0) + static_cast<u64>(a1) > n_lit_x) {
      return false;
    }
    if (op == NOP_BV_LIT) {
      if (ar != AR_LITERAL ||
          combined_sort_kind(pv, cert_ptr, sort_x_off, n_sorts_x, sid) != SORT_BV) {
        return false;
      }
      u32 bw = (sid < pv.n_sorts)
                   ? pv.sort_a(sid)
                   : read_u32_le(cert_ptr,
                                 sort_x_off + static_cast<u64>(sid - pv.n_sorts) * 16ULL + 8ULL);
      u32 want = static_cast<u32>((static_cast<u64>(bw) + 63ULL) >> 6);
      if (a1 != want) { return false; }
      u32 rem = bw & 63u;
      if (rem != 0u) {
        u64 top = read_u64_le(cert_ptr, lit_x_off + static_cast<u64>(a0 + a1 - 1u) * 8ULL);
        if ((top >> rem) != 0ULL) { return false; }
      }
    }
    if (ar == AR_SYMREF && (a0 >= tot_syms || a1 != 0u)) { return false; }
    if (ar == AR_POOLED) {
      if (static_cast<u64>(a0) + static_cast<u64>(a1) > n_pool_x) { return false; }
      for (u32 k = 0u; k < a1; k = k + 1u) {
        if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0 + k) * 4ULL) >= gid) {
          return false;
        }
      }
    }
    if (ar == AR_SYMAPP) {
      if (a1 < 1u || static_cast<u64>(a0) + static_cast<u64>(a1) > n_pool_x) { return false; }
      if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0) * 4ULL) >= tot_syms) {
        return false;
      }
      for (u32 k = 1u; k < a1; k = k + 1u) {
        if (read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0 + k) * 4ULL) >= gid) {
          return false;
        }
      }
    }
  }
  return true;
}

u64 kb_check_lrat_step(ProbView const & pv, const u8 *cert_ptr, u64 arg_off_and_nprem,
                       const u32 *cited_asserts, u8 *work_ptr, u64 work_cap) {
  u64 final_arg_off = arg_off_and_nprem >> 32;
  u32 n_prem        = static_cast<u32>(arg_off_and_nprem & 0xFFFFFFFFULL);
  u32 n_sorts_x  = read_u32_le(cert_ptr, 8ULL);
  u32 n_syms_x   = read_u32_le(cert_ptr, 12ULL);
  u32 n_nodes_x  = read_u32_le(cert_ptr, 16ULL);
  u32 n_pool_x   = read_u32_le(cert_ptr, 20ULL);
  u32 n_lit_x    = read_u32_le(cert_ptr, 24ULL);
  u32 step_words = read_u32_le(cert_ptr, 32ULL);
  u32 aux_bytes  = read_u32_le(cert_ptr, 44ULL);
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off + static_cast<u64>(n_syms_x) * 16ULL);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 lit_x_off  = align8_u64(pool_x_off + static_cast<u64>(n_pool_x) * 4ULL);
  u64 step_off   = align8_u64(lit_x_off + static_cast<u64>(n_lit_x) * 8ULL);
  u64 aux_off    = align8_u64(step_off + static_cast<u64>(step_words) * 4ULL);
  u32 tot_nodes  = pv.n_nodes + n_nodes_x;

  u64 lm_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 0ULL));
  u32 n_lits = read_u32_le(cert_ptr, final_arg_off + 4ULL);
  u64 dm_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 8ULL));
  u64 dm_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 12ULL));
  u64 lr_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 16ULL));
  u64 lr_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 20ULL));
  u64 lm_bytes = static_cast<u64>(n_lits) * 8ULL;
  if (lm_off + lm_bytes > static_cast<u64>(aux_bytes) ||
      dm_off + dm_len > static_cast<u64>(aux_bytes) ||
      lr_off + lr_len > static_cast<u64>(aux_bytes)) {
    return 0ULL;
  }
  const u8 *lm_ptr = cert_ptr + aux_off + lm_off;
  const u8 *dm_ptr = cert_ptr + aux_off + dm_off;
  for (u32 i = 0u; i < n_lits; i = i + 1u) {
    u32 vid = read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL);
    u32 tid = read_u32_le(lm_ptr, static_cast<u64>(i) * 8ULL + 4ULL);
    if (vid == 0u || tid >= tot_nodes) { return 0ULL; }
    u32 sid = combined_node_sid(pv, cert_ptr, node_x_off, tid);
    if (combined_sort_kind(pv, cert_ptr, sort_x_off, n_sorts_x, sid) != SORT_BOOL) {
      return 0ULL;
    }
    for (u32 j = 0u; j < i; j = j + 1u) {
      if (read_u32_le(lm_ptr, static_cast<u64>(j) * 8ULL) == vid) { return 0ULL; }
    }
  }
  if (work_cap < static_cast<u64>(sizeof(LratCapCtx)) + 2048ULL) { return 0ULL; }
  LratCapCtx *g = reinterpret_cast<LratCapCtx *>(work_ptr);
  u64 off = align8_u64(static_cast<u64>(sizeof(LratCapCtx)));
  u32 max_c = 16384u;
  u64 c_u32_b = align8_u64(static_cast<u64>(max_c) * 4ULL);
  if (work_cap <= off + 2ULL * c_u32_b + 1024ULL) { return 0ULL; }
  g->cl_off = reinterpret_cast<u32 *>(work_ptr + off); off = off + c_u32_b;
  g->cl_len = reinterpret_cast<u32 *>(work_ptr + off); off = off + c_u32_b;
  g->lit_pool = reinterpret_cast<i32 *>(work_ptr + off);
  g->pool_cap = static_cast<u32>((work_cap - off) >> 2);
  g->max_clauses = max_c;
  if (!parse_dimacs_for_lrat(*g, dm_ptr, dm_len)) { return 0ULL; }
  if (skip_dimacs_ws(dm_ptr, g->parse_pos, dm_len) != dm_len) { return 0ULL; }
  for (u32 cid = 1u; cid <= g->nc; cid = cid + 1u) {
    u32 coff = g->cl_off[cid];
    u32 clen = g->cl_len[cid];
    bool ok_cl = false;
    for (u32 p = 0u; p < n_prem; p = p + 1u) {
      u32 ptid = cited_asserts[p];
      if (clen == 1u &&
          dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                  lm_ptr, n_lits, g->lit_pool[coff], ptid)) {
        ok_cl = true;
        break;
      }
      u32 op = combined_node_op(pv, cert_ptr, node_x_off, ptid);
      u32 ar = combined_node_ar(pv, cert_ptr, node_x_off, ptid);
      u32 a0 = combined_node_a0(pv, cert_ptr, node_x_off, ptid);
      u32 a1 = combined_node_a1(pv, cert_ptr, node_x_off, ptid);
      bool is_c = (ptid >= pv.n_nodes);
      if (op == NOP_OR && ar == AR_INLINE2 && clen == 2u) {
        if (dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                    lm_ptr, n_lits, g->lit_pool[coff], a0) &&
            dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                    lm_ptr, n_lits, g->lit_pool[coff + 1u], a1)) {
          ok_cl = true;
          break;
        }
      } else if (op == NOP_OR && ar == AR_POOLED && clen == a1) {
        bool all_m = true;
        for (u32 j = 0u; j < clen; j = j + 1u) {
          u32 c_tid = is_c
            ? ((a0 + j < n_pool_x)
                ? read_u32_le(cert_ptr, pool_x_off + static_cast<u64>(a0 + j) * 4ULL)
                : CPC_NONE_ID)
            : pv.get_pool(a0 + j);
          if (c_tid == CPC_NONE_ID ||
              !dimacs_lit_matches_term(pv, cert_ptr, node_x_off, n_nodes_x,
                                       lm_ptr, n_lits, g->lit_pool[coff + j], c_tid)) {
            all_m = false;
            break;
          }
        }
        if (all_m) { ok_cl = true; break; }
      }
    }
    if (!ok_cl) { return 0ULL; }
  }
  u64 rc = lrat_check_bytes(dm_ptr, dm_len, cert_ptr + aux_off + lr_off, lr_len,
                            work_ptr, work_cap);
  return (rc == 1ULL) ? 1ULL : 0ULL;
}

extern \"C\" u64 sundance_bv_check_cpcp_cert(const u8 *prob_ptr, u64 prob_len,
                                             const u8 *cert_ptr, u64 cert_len,
                                             u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || cert_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  if (cert_len < 64ULL || work_cap < 4096ULL) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 pv_sz = align8_u64(static_cast<u64>(sizeof(ProbView)));
  if (work_cap < pad + pv_sz + 2048ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  ProbView *pv = reinterpret_cast<ProbView *>(wbase);
  if (!parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  if (!kb_validate_cert_ext(*pv, cert_ptr, cert_len)) { return 0ULL; }

  u32 n_sorts_x  = read_u32_le(cert_ptr, 8ULL);
  u32 n_syms_x   = read_u32_le(cert_ptr, 12ULL);
  u32 n_nodes_x  = read_u32_le(cert_ptr, 16ULL);
  u32 n_pool_x   = read_u32_le(cert_ptr, 20ULL);
  u32 n_lit_x    = read_u32_le(cert_ptr, 24ULL);
  u32 n_steps    = read_u32_le(cert_ptr, 28ULL);
  u32 step_words = read_u32_le(cert_ptr, 32ULL);
  u32 aux_bytes  = read_u32_le(cert_ptr, 44ULL);
  u64 sort_x_off = 64ULL;
  u64 sym_x_off  = align8_u64(sort_x_off + static_cast<u64>(n_sorts_x) * 16ULL);
  u64 node_x_off = align8_u64(sym_x_off + static_cast<u64>(n_syms_x) * 16ULL);
  u64 pool_x_off = align8_u64(node_x_off + static_cast<u64>(n_nodes_x) * 16ULL);
  u64 lit_x_off  = align8_u64(pool_x_off + static_cast<u64>(n_pool_x) * 4ULL);
  u64 step_off   = align8_u64(lit_x_off + static_cast<u64>(n_lit_x) * 8ULL);
  u64 step_end   = step_off + static_cast<u64>(step_words) * 4ULL;
  u64 aux_off    = align8_u64(step_end);
  u32 tot_nodes  = pv->n_nodes + n_nodes_x;

  // Carve fact_concl[n_steps] in scratch after ProbView.
  u64 facts_bytes = align8_u64(static_cast<u64>(n_steps) * 4ULL);
  if (avail <= pv_sz + facts_bytes + 1024ULL) { return 0ULL; }
  u32 *fact_concl = reinterpret_cast<u32 *>(wbase + pv_sz);

  u64 spos = step_off;
  u32 final_opc = 0u;
  u32 final_concl = CPC_NONE_ID;
  u32 final_n_prem = 0u;
  u32 final_n_arg = 0u;
  u64 final_prem_off = 0ULL;
  u64 final_arg_off = 0ULL;
  for (u32 s = 0u; s < n_steps; s = s + 1u) {
    if (spos + 16ULL > step_end) { return 0ULL; }
    u32 opc_fl = read_u32_le(cert_ptr, spos + 0ULL);
    u32 concl  = read_u32_le(cert_ptr, spos + 4ULL);
    u32 n_prem = read_u32_le(cert_ptr, spos + 8ULL);
    u32 n_arg  = read_u32_le(cert_ptr, spos + 12ULL);
    if ((opc_fl >> 16) != 0u || (opc_fl & 0xFFFFu) == 0u) { return 0ULL; }
    u64 body_b = (static_cast<u64>(n_prem) + static_cast<u64>(n_arg)) * 4ULL;
    if (body_b > step_end - (spos + 16ULL)) { return 0ULL; }
    u32 opc = opc_fl & 0xFFFFu;
    if (s + 1u < n_steps) {
      if (opc == STEP_OP_ASSUME) {
        if (n_prem != 0u || n_arg != 1u) { return 0ULL; }
        u32 slot = read_u32_le(cert_ptr, spos + 16ULL);
        if (slot >= pv->n_asserts || pv->get_assert(slot) != concl) { return 0ULL; }
        fact_concl[s] = concl;
      } else if (opc == STEP_OP_CNF_AND_POS && n_prem == 0u && n_arg == 2u) {
        u32 atid = read_u32_le(cert_ptr, spos + 16ULL);
        u32 cidx = read_u32_le(cert_ptr, spos + 20ULL);
        bool prov = false;
        for (u32 k = 0u; k < s; k = k + 1u) {
          if (fact_concl[k] == atid) { prov = true; break; }
        }
        if (!prov || atid >= pv->n_nodes || pv->node_op(atid) != NOP_AND ||
            cidx >= pv->child_count(atid) || pv->child_at(atid, cidx) != concl) {
          return 0ULL;
        }
        fact_concl[s] = concl;
      } else {
        return 0ULL;
      }
    } else {
      for (u32 p = 0u; p < n_prem; p = p + 1u) {
        if (read_u32_le(cert_ptr, spos + 16ULL + static_cast<u64>(p) * 4ULL) >= s) {
          return 0ULL;
        }
      }
      final_opc = opc;
      final_concl = concl;
      final_n_prem = n_prem;
      final_n_arg = n_arg;
      final_prem_off = spos + 16ULL;
      final_arg_off = spos + 16ULL + static_cast<u64>(n_prem) * 4ULL;
    }
    spos = spos + 16ULL + body_b;
  }
  if (spos != step_end || final_concl >= tot_nodes || final_arg_off > 0xFFFFFFFFULL) {
    return 0ULL;
  }
  {
    u32 cop  = combined_node_op(*pv, cert_ptr, node_x_off, final_concl);
    u32 car  = combined_node_ar(*pv, cert_ptr, node_x_off, final_concl);
    u32 ca0  = combined_node_a0(*pv, cert_ptr, node_x_off, final_concl);
    u32 ca1  = combined_node_a1(*pv, cert_ptr, node_x_off, final_concl);
    u32 csid = combined_node_sid(*pv, cert_ptr, node_x_off, final_concl);
    if (cop != NOP_BOOL_FALSE || car != AR_INLINE0 || ca0 != 0u || ca1 != 0u ||
        combined_sort_kind(*pv, cert_ptr, sort_x_off, n_sorts_x, csid) != SORT_BOOL) {
      return 0ULL;
    }
  }

  // Materialize cited_asserts[0 ..< final_n_prem] after fact_concl.
  u64 cur_off = pv_sz + facts_bytes;
  u64 cited_bytes = align8_u64(static_cast<u64>(final_n_prem + 1u) * 4ULL);
  if (avail <= cur_off + cited_bytes + 1024ULL) { return 0ULL; }
  u32 *cited_asserts = reinterpret_cast<u32 *>(wbase + cur_off);
  cur_off = cur_off + cited_bytes;
  for (u32 p = 0u; p < final_n_prem; p = p + 1u) {
    u32 pid = read_u32_le(cert_ptr, final_prem_off + static_cast<u64>(p) * 4ULL);
    cited_asserts[p] = fact_concl[pid];
  }

  if (final_opc == STEP_OP_SUB_LRAT) {
    if (final_n_arg != 6u) { return 0ULL; }
    u64 pk = (final_arg_off << 32) | static_cast<u64>(final_n_prem);
    return kb_check_lrat_step(*pv, cert_ptr, pk, cited_asserts, wbase + cur_off, avail - cur_off);
  }

  // Reconstruct cited_prob from the cited premise assertions and tie CERT.AUX directly to it!
  u64 cprob_need = align8_u64(pv->total_bytes + static_cast<u64>(final_n_prem) * 4ULL + 16ULL);
  if (avail <= cur_off + cprob_need + 2048ULL) { return 0ULL; }
  u8 *cprob_buf = wbase + cur_off;
  u64 cprob_len = kb_build_cited_prob(*pv, cited_asserts, final_n_prem, cprob_buf, cprob_need);
  if (cprob_len == 0ULL) { return 0ULL; }
  cur_off = cur_off + cprob_need;

  u64 rem = avail - cur_off;
  u64 regen_cap = align8_u64(rem >> 2);
  if (regen_cap < 512ULL || rem <= regen_cap + 1024ULL) { return 0ULL; }
  u8 *regen_buf = wbase + cur_off;
  u8 *sub_work = regen_buf + regen_cap;
  u64 sub_wcap = rem - regen_cap;

  if (final_opc == STEP_OP_SUB_ART) {
    if (final_n_arg != 2u) { return 0ULL; }
    u64 prog_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 0ULL));
    u64 prog_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 4ULL));
    if (prog_off > static_cast<u64>(aux_bytes) ||
        prog_len > static_cast<u64>(aux_bytes) - prog_off) {
      return 0ULL;
    }
    u64 tail_off = align8_u64(prog_off + prog_len);
    if (tail_off > static_cast<u64>(aux_bytes) ||
        16ULL > static_cast<u64>(aux_bytes) - tail_off) {
      return 0ULL;
    }
    const u8 *prog_ptr = cert_ptr + aux_off + prog_off;
    const u8 *tail_ptr = cert_ptr + aux_off + tail_off;
    u64 n_vmap = static_cast<u64>(read_u32_le(tail_ptr, 0ULL));
    u64 n_tmap = static_cast<u64>(read_u32_le(tail_ptr, 4ULL));
    u64 lrat_off = static_cast<u64>(read_u32_le(tail_ptr, 8ULL));
    u64 lrat_len = static_cast<u64>(read_u32_le(tail_ptr, 12ULL));
    if (n_vmap > 0x1000000ULL || n_tmap > static_cast<u64>(pv->n_nodes)) { return 0ULL; }
    u64 map_bytes = (n_vmap + n_tmap) * 4ULL;
    if (16ULL + map_bytes > static_cast<u64>(aux_bytes) - tail_off) { return 0ULL; }
    if (lrat_off > static_cast<u64>(aux_bytes) ||
        lrat_len > static_cast<u64>(aux_bytes) - lrat_off) {
      return 0ULL;
    }
    u64 regen_need = align8_u64(align8_u64(prog_len) + 16ULL + map_bytes);
    if (regen_need > regen_cap) { return 0ULL; }
    u64 rlen = sundance_bv_lower_sub_art(cprob_buf, cprob_len, regen_buf, regen_cap,
                                         sub_work, sub_wcap);
    u64 r_tail = align8_u64(rlen);
    if (rlen == 0ULL || rlen != prog_len || !bytes_eq(regen_buf, prog_ptr, prog_len) ||
        read_u32_le(regen_buf, r_tail + 0ULL) != static_cast<u32>(n_vmap) ||
        read_u32_le(regen_buf, r_tail + 4ULL) != static_cast<u32>(n_tmap) ||
        !bytes_eq(regen_buf + r_tail + 16ULL, tail_ptr + 16ULL, map_bytes)) {
      return 0ULL;
    }
    return kb_verify_sub_art_lrat(prog_ptr, prog_len, cert_ptr + aux_off + lrat_off, lrat_len,
                                  sub_work, sub_wcap);
  }

  if (final_opc == STEP_OP_SUB_BVP) {
    if (final_n_arg != 4u) { return 0ULL; }
    u64 p_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 0ULL));
    u64 p_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 4ULL));
    u64 c_off = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 8ULL));
    u64 c_len = static_cast<u64>(read_u32_le(cert_ptr, final_arg_off + 12ULL));
    if (p_off + p_len > static_cast<u64>(aux_bytes) ||
        c_off + c_len > static_cast<u64>(aux_bytes)) {
      return 0ULL;
    }
    u64 elen = sundance_bvpoly_try_emit(cprob_buf, cprob_len, regen_buf, regen_cap,
                                        sub_work, sub_wcap);
    if (elen < 16ULL || read_u64_le(regen_buf, 0ULL) != p_len ||
        16ULL + p_len > elen ||
        !bytes_eq(regen_buf + 16ULL, cert_ptr + aux_off + p_off, p_len)) {
      return 0ULL;
    }
    u64 rc = bvpoly_check_bytes(cert_ptr + aux_off + p_off, p_len,
                                cert_ptr + aux_off + c_off, c_len,
                                sub_work, sub_wcap);
    return (rc == 1ULL) ? 1ULL : 0ULL;
  }

  return 0ULL;
}

} // namespace sundance::bv
"

/-! ## 3b. Unified `QF_BV` & SAT Solver Entrypoints (`kissat_bridge`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_bridge "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  bool bv_validate(const u8 *prog_ptr, u64 prog_len);
  bool bv_init_workspace(u8 *h, u8 *work_base, u64 avail, const u8 *prog_ptr);
  bool bv_eval_program(u8 *h);
  void bv_coi_mark(u8 *h, u32 root);
  bool bv_dimacs_write(u8 *h, u32 root);
  u64 bv_solve_bytes(const u8 *prog_ptr, u64 prog_len,
                     u8 *work_ptr, u64 work_cap, u64 fuel);
  u64 kissat_solve_bytes(const u8 *cnf_ptr, u64 cnf_len,
                         u8 *work_ptr, u64 work_cap, u64 fuel);
  u64 lrat_check_bytes(const u8 *cnf_ptr, u64 cnf_len, const u8 *prf_ptr, u64 prf_len,
                       u8 *work_ptr, u64 work_len);
  u64 sundance_bv_lower_sub_art(const u8 *prob_ptr, u64 prob_len,
                                u8 *out_ptr, u64 out_cap,
                                u8 *work_ptr, u64 work_cap);
  u64 sundance_bvpoly_try_emit(const u8 *prob_ptr, u64 prob_len,
                               u8 *out_ptr, u64 out_cap,
                               u8 *work_ptr, u64 work_cap);
  u64 sundance_bv_verify_step(u32 step_opc_flags, const u8 *aux_ptr, u64 aux_len,
                              u8 *work_ptr, u64 work_cap, u64 fuel);
}

namespace sundance::bv {

u64 capture_binary_lrat_fueled(const u8 *cnf_ptr, u64 cnf_len,
                               u8 *prf_out, u64 prf_cap_and_fuel,
                               u8 *work_ptr, u64 work_cap);
u32 kb_classify_bv_prob(ProbView const & pv, u8 *reach);
u32 kb_extract_bvp64_vmap(ProbView const & pv, u32 width,
                          u8 *scr, u64 scr_cap, u32 *out_vmap17);
u64 emit_cpcp_sub_cert(ProbView const & pv, u32 sub_step_opc,
                       const u8 *aux_src, u64 aux_len,
                       u8 *out_ptr, u64 out_cap);

u64 extract_bv_model_from_work(const u8 *bvp32_ptr, const u8 *work_base,
                               u8 *out_ptr, u64 out_cap) {
  u32 n_vars = read_u32_le(bvp32_ptr, 8ULL);
  bool is_triv = (read_u64_le(work_base, 0ULL) == BV_TRIVIAL_SAT_SENTINEL);
  u64 mv = 0ULL;
  const i8 *vals = nullptr;
  if (!is_triv) {
    const u8 *kh = work_base + KISSAT_M6_EXT_BYTES;
    mv = read_u64_le(kh, 0ULL);
    vals = reinterpret_cast<const i8 *>(read_u64_le(kh, KISSAT_VALUES_OFF));
  }
  u64 total = 16ULL;
  for (u32 k = 0u; k < n_vars; k = k + 1u) {
    u32 vw = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
    u32 n_limbs = (vw + 63u) >> 6;
    total = total + 16ULL + static_cast<u64>(n_limbs) * 8ULL;
  }
  if (out_ptr == nullptr || total > out_cap || total > 0xFFFFFFFFULL) { return 0ULL; }
  write_u32_le(out_ptr, 0ULL, BVMD_MODEL_MAGIC);
  write_u32_le(out_ptr, 4ULL, 1u);
  write_u32_le(out_ptr, 8ULL, n_vars);
  write_u32_le(out_ptr, 12ULL, static_cast<u32>(total));
  u64 pos = 16ULL;
  u32 cur_atom = 1u;
  for (u32 k = 0u; k < n_vars; k = k + 1u) {
    u32 sym_id = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL);
    u32 vw     = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
    u32 n_limbs = (vw + 63u) >> 6;
    write_u32_le(out_ptr, pos + 0ULL, sym_id);
    write_u32_le(out_ptr, pos + 4ULL, vw);
    write_u32_le(out_ptr, pos + 8ULL, n_limbs);
    write_u32_le(out_ptr, pos + 12ULL, 0u);
    pos = pos + 16ULL;
    for (u32 l = 0u; l < n_limbs; l = l + 1u) {
      u64 limb = 0ULL;
      u32 b_base = l << 6;
      for (u32 b = 0u; b < 64u && (b_base + b) < vw; b = b + 1u) {
        u64 atom = static_cast<u64>(cur_atom + b_base + b);
        if (!is_triv && vals != nullptr && atom < mv &&
            vals[atom << 1] > static_cast<i8>(0)) {
          limb = limb | (1ULL << b);
        }
      }
      write_u64_le(out_ptr, pos, limb);
      pos = pos + 8ULL;
    }
    cur_atom = cur_atom + vw;
  }
  return total;
}

u64 extract_bv_model_from_vmap(ProbView const & pv, const u8 *bvp32_ptr,
                               u64 bvp32_len, const u8 *work_base,
                               u8 *out_ptr, u64 out_cap) {
  u32 n_vars = read_u32_le(bvp32_ptr, 8ULL);
  const u8 *vmap_ptr = bvp32_ptr + align8_u64(bvp32_len) + 16ULL;
  bool is_triv = (read_u64_le(work_base, 0ULL) == BV_TRIVIAL_SAT_SENTINEL);
  u64 mv = 0ULL;
  const i8 *vals = nullptr;
  if (!is_triv) {
    const u8 *kh = work_base + KISSAT_M6_EXT_BYTES;
    mv = read_u64_le(kh, 0ULL);
    vals = reinterpret_cast<const i8 *>(read_u64_le(kh, KISSAT_VALUES_OFF));
  }
  u32 n_sym_vars = 0u;
  u64 total = 16ULL;
  for (u32 k = 0u; k < n_vars; k = k + 1u) {
    u32 vtid = read_u32_le(vmap_ptr, static_cast<u64>(k) * 4ULL);
    if (vtid < pv.n_nodes && pv.node_op(vtid) == NOP_SYM_REF && pv.node_ar(vtid) == AR_SYMREF) {
      u32 vw = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
      u32 n_limbs = (vw + 63u) >> 6;
      total = total + 16ULL + static_cast<u64>(n_limbs) * 8ULL;
      n_sym_vars = n_sym_vars + 1u;
    }
  }
  if (out_ptr == nullptr || total > out_cap || total > 0xFFFFFFFFULL) { return 0ULL; }
  write_u32_le(out_ptr, 0ULL, BVMD_MODEL_MAGIC);
  write_u32_le(out_ptr, 4ULL, 1u);
  write_u32_le(out_ptr, 8ULL, n_sym_vars);
  write_u32_le(out_ptr, 12ULL, static_cast<u32>(total));
  u64 pos = 16ULL;
  u32 cur_atom = 1u;
  for (u32 k = 0u; k < n_vars; k = k + 1u) {
    u32 vw = read_u32_le(bvp32_ptr, 32ULL + static_cast<u64>(k) * 8ULL + 4ULL);
    u32 vtid = read_u32_le(vmap_ptr, static_cast<u64>(k) * 4ULL);
    if (vtid < pv.n_nodes && pv.node_op(vtid) == NOP_SYM_REF && pv.node_ar(vtid) == AR_SYMREF) {
      u32 sym_id = pv.node_a0(vtid);
      u32 n_limbs = (vw + 63u) >> 6;
      write_u32_le(out_ptr, pos + 0ULL, sym_id);
      write_u32_le(out_ptr, pos + 4ULL, vw);
      write_u32_le(out_ptr, pos + 8ULL, n_limbs);
      write_u32_le(out_ptr, pos + 12ULL, 0u);
      pos = pos + 16ULL;
      for (u32 l = 0u; l < n_limbs; l = l + 1u) {
        u64 limb = 0ULL;
        u32 b_base = l << 6;
        for (u32 b = 0u; b < 64u && (b_base + b) < vw; b = b + 1u) {
          u64 atom = static_cast<u64>(cur_atom + b_base + b);
          if (!is_triv && vals != nullptr && atom < mv &&
              vals[atom << 1] > static_cast<i8>(0)) {
            limb = limb | (1ULL << b);
          }
        }
        write_u64_le(out_ptr, pos, limb);
        pos = pos + 8ULL;
      }
    }
    cur_atom = cur_atom + vw;
  }
  return total;
}

extern \"C\" u64 sundance_bv_solve_via_bitblast(const u8 *bvp32_ptr, u64 bvp32_len,
                                                u8 *model_out, u64 model_cap,
                                                u8 *work_ptr, u64 work_cap) {
  if (bvp32_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 256ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 rc = bv_solve_bytes(bvp32_ptr, bvp32_len, wbase, avail, DEFAULT_SOLVE_FUEL);
  if (rc == 10ULL && model_out != nullptr && model_cap > 0ULL) {
    if (extract_bv_model_from_work(bvp32_ptr, wbase, model_out, model_cap) == 0ULL) {
      return 0ULL;
    }
  }
  return rc;
}

extern \"C\" u64 sundance_bv_solve_prob_fueled(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                               u8 *out_ptr, u64 out_cap,
                                               u8 *work_ptr, u64 work_cap) {
  if (prob_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 prob_len = prob_len_and_fuel & 0xFFFFFFFFULL;
  u32 f32 = static_cast<u32>(prob_len_and_fuel >> 32);
  u64 eff_fuel = (f32 == 0u) ? DEFAULT_SOLVE_FUEL : static_cast<u64>(f32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  u64 pv_sz = align8_u64(static_cast<u64>(sizeof(ProbView)));
  if (work_cap <= pad + pv_sz + 8192ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  ProbView *pv = reinterpret_cast<ProbView *>(wbase);
  if (!parse_and_validate_prob(prob_ptr, prob_len, *pv)) { return 0ULL; }
  u8 *dyn = wbase + pv_sz;
  u64 avail = work_cap - pad - pv_sz;
  if (avail < static_cast<u64>(pv->n_nodes) + 1024ULL) { return 0ULL; }
  u32 route_cls = kb_classify_bv_prob(*pv, dyn);
  if (route_cls == 0u) { return 0ULL; }
  u64 aux_cap = align8_u64(avail >> 2);
  if (aux_cap < 1024ULL || avail <= aux_cap + 4096ULL) { return 0ULL; }
  u8 *aux_buf = dyn;
  u8 *sub_work = dyn + aux_cap;
  u64 sub_wcap = avail - aux_cap;
  if (route_cls == 1u) {
    u64 bvp64_len = sundance_bvpoly_try_emit(prob_ptr, prob_len, aux_buf, aux_cap,
                                             sub_work, sub_wcap);
    if (bvp64_len > 0ULL &&
        sundance_bv_verify_step(STEP_OP_SUB_BVP, aux_buf, bvp64_len,
                                sub_work, sub_wcap, eff_fuel) == 1ULL) {
      u64 clen = emit_cpcp_sub_cert(*pv, STEP_OP_SUB_BVP, aux_buf, bvp64_len, out_ptr, out_cap);
      if (clen > 0ULL && sub_wcap >= 128ULL) {
        u32 *vm17 = reinterpret_cast<u32 *>(sub_work);
        u32 width = static_cast<u32>(read_u64_le(aux_buf, 24ULL));
        u32 nv = kb_extract_bvp64_vmap(*pv, width, sub_work + 72ULL, sub_wcap - 72ULL, vm17);
        u64 vm_bytes = align8_u64(static_cast<u64>(1u + nv) * 4ULL);
        if (nv <= 16u && clen + vm_bytes <= out_cap) {
          for (u64 z = 0ULL; z < vm_bytes; z = z + 1ULL) { out_ptr[clen + z] = 0u; }
          for (u32 j = 0u; j <= nv; j = j + 1u) {
            write_u32_le(out_ptr, clen + static_cast<u64>(j) * 4ULL, vm17[j]);
          }
          u32 old_aux = read_u32_le(out_ptr, 44ULL);
          write_u32_le(out_ptr, 44ULL, old_aux + static_cast<u32>(vm_bytes));
          return 20ULL;
        }
      }
      if (clen > 0ULL) { return 20ULL; }
    }
  }
  u64 bvp32_len = sundance_bv_lower_sub_art(prob_ptr, prob_len, aux_buf, aux_cap,
                                            sub_work, sub_wcap);
  if (bvp32_len == 0ULL) { return 0ULL; }
  u64 tail_off = align8_u64(bvp32_len);
  u64 lrat_off = static_cast<u64>(read_u32_le(aux_buf, tail_off + 8ULL));
  if (sub_wcap < KB_BV_HDR_BYTES) { return 0ULL; }
  if (!bv_validate(aux_buf, bvp32_len) ||
      !bv_init_workspace(sub_work, sub_work, sub_wcap, aux_buf) ||
      !bv_eval_program(sub_work)) {
    return 0ULL;
  }
  KbBvHdr *h = reinterpret_cast<KbBvHdr *>(sub_work);
  u32 root_lit = reinterpret_cast<const u32 *>(h->slice_off_ptr)[h->root_node];
  if (root_lit == 0u) {
    write_u32_le(aux_buf, tail_off + 12ULL, 0u);
    u64 clen = emit_cpcp_sub_cert(*pv, STEP_OP_SUB_ART, aux_buf, lrat_off, out_ptr, out_cap);
    return (clen > 0ULL) ? 20ULL : 0ULL;
  }
  if (root_lit == 1u) {
    write_u64_le(sub_work, 0ULL, BV_TRIVIAL_SAT_SENTINEL);
    u64 mlen = extract_bv_model_from_vmap(*pv, aux_buf, bvp32_len, sub_work, out_ptr, out_cap);
    return (mlen > 0ULL) ? 10ULL : 0ULL;
  }
  h->marks_ptr = h->aig_ptr + (static_cast<u64>(h->aig_len) << 3);
  if (h->marks_ptr > h->work_end ||
      static_cast<u64>(h->aig_len) > h->work_end - h->marks_ptr) {
    return 0ULL;
  }
  bv_coi_mark(sub_work, root_lit);
  if (!bv_dimacs_write(sub_work, root_lit)) { return 0ULL; }
  const u8 *dptr = reinterpret_cast<const u8 *>(h->dimacs_start);
  u64 dlen = static_cast<u64>(h->dimacs_len);
  u64 kcap = h->dimacs_start - reinterpret_cast<u64>(sub_work);
  write_u64_le(sub_work, 0ULL, 0ULL);
  u64 rc = kissat_solve_bytes(dptr, dlen, sub_work, kcap, eff_fuel);
  if (rc == 10ULL) {
    u64 mlen = extract_bv_model_from_vmap(*pv, aux_buf, bvp32_len, sub_work, out_ptr, out_cap);
    return (mlen > 0ULL) ? 10ULL : 0ULL;
  }
  if (rc == 20ULL) {
    if (lrat_off >= aux_cap) { return 0ULL; }
    u64 lrat_cap = aux_cap - lrat_off;
    if (lrat_cap > 0x7FFFFFFFULL) { lrat_cap = 0x7FFFFFFFULL; }
    u64 pk_cap = lrat_cap | (static_cast<u64>(f32) << 32);
    u64 lrat_len = capture_binary_lrat_fueled(dptr, dlen, aux_buf + lrat_off, pk_cap,
                                              sub_work, kcap);
    if (lrat_len == 0ULL) { return 0ULL; }
    if (lrat_check_bytes(dptr, dlen, aux_buf + lrat_off, lrat_len, sub_work, kcap) != 1ULL) {
      return 0ULL;
    }
    u64 aux_end = align8_u64(lrat_off + lrat_len);
    if (aux_end > aux_cap) { return 0ULL; }
    for (u64 z = lrat_off + lrat_len; z < aux_end; z = z + 1ULL) { aux_buf[z] = 0u; }
    write_u32_le(aux_buf, tail_off + 12ULL, static_cast<u32>(lrat_len));
    u64 clen = emit_cpcp_sub_cert(*pv, STEP_OP_SUB_ART, aux_buf, aux_end, out_ptr, out_cap);
    return (clen > 0ULL) ? 20ULL : 0ULL;
  }
  return 0ULL;
}

extern \"C\" u64 sundance_bv_solve_prob(const u8 *prob_ptr, u64 prob_len,
                                        u8 *out_ptr, u64 out_cap,
                                        u8 *work_ptr, u64 work_cap) {
  if (prob_len > 0xFFFFFFFFULL) { return 0ULL; }
  return sundance_bv_solve_prob_fueled(prob_ptr, prob_len, out_ptr, out_cap, work_ptr, work_cap);
}

extern \"C\" u64 sundance_sat_solve_dimacs_fueled(const u8 *cnf_ptr, u64 cnf_len_and_fuel,
                                                  u8 *out_ptr, u64 out_cap,
                                                  u8 *work_ptr, u64 work_cap) {
  if (cnf_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 cnf_len = cnf_len_and_fuel & 0xFFFFFFFFULL;
  u32 f32 = static_cast<u32>(cnf_len_and_fuel >> 32);
  u64 eff_fuel = (f32 == 0u) ? DEFAULT_SOLVE_FUEL : static_cast<u64>(f32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 8192ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 rc = kissat_solve_bytes(cnf_ptr, cnf_len, wbase, avail, eff_fuel);
  if (rc == 10ULL) {
    const u8 *kh = wbase + KISSAT_M6_EXT_BYTES;
    u64 mv = read_u64_le(kh, 0ULL);
    const i8 *vals = reinterpret_cast<const i8 *>(read_u64_le(kh, KISSAT_VALUES_OFF));
    if (8ULL + mv > out_cap || vals == nullptr) { return 0ULL; }
    write_u32_le(out_ptr, 0ULL, SATM_MODEL_MAGIC);
    write_u32_le(out_ptr, 4ULL, static_cast<u32>(mv));
    for (u64 i = 0ULL; i < mv; i = i + 1ULL) {
      out_ptr[8ULL + i] = (vals[i << 1] > static_cast<i8>(0)) ? 1u : 0u;
    }
    return 10ULL;
  }
  if (rc == 20ULL) {
    if (out_cap <= 16ULL + cnf_len) { return 0ULL; }
    u8 *prf_dst = out_ptr + 16ULL + cnf_len;
    u64 prf_cap = out_cap - 16ULL - cnf_len;
    if (prf_cap > 0xFFFFFFFFULL) { prf_cap = 0xFFFFFFFFULL; }
    u64 pk_cap = prf_cap | (static_cast<u64>(f32) << 32);
    u64 prf_len = capture_binary_lrat_fueled(cnf_ptr, cnf_len, prf_dst, pk_cap, wbase, avail);
    if (prf_len == 0ULL) { return 0ULL; }
    if (lrat_check_bytes(cnf_ptr, cnf_len, prf_dst, prf_len, wbase, avail) != 1ULL) {
      return 0ULL;
    }
    write_u64_le(out_ptr, 0ULL, cnf_len);
    write_u64_le(out_ptr, 8ULL, prf_len);
    for (u64 i = 0ULL; i < cnf_len; i = i + 1ULL) { out_ptr[16ULL + i] = cnf_ptr[i]; }
    return 20ULL;
  }
  return 0ULL;
}

extern \"C\" u64 sundance_sat_solve_dimacs(const u8 *cnf_ptr, u64 cnf_len,
                                           u8 *out_ptr, u64 out_cap,
                                           u8 *work_ptr, u64 work_cap) {
  if (cnf_len > 0xFFFFFFFFULL) { return 0ULL; }
  return sundance_sat_solve_dimacs_fueled(cnf_ptr, cnf_len, out_ptr, out_cap, work_ptr, work_cap);
}

} // namespace sundance::bv
"

/-! ## 3d. End-to-End SMT-LIB2 Prop & BV Entrypoints (`kissat_prop_driver`) -/

cpp0_decl! (wf := true, prune_inline := true) kissat_prop_driver "
#include \"sundance_kissat_bridge.hpp\"

extern \"C\" {
  u64 sundance_frontend_query_bytes(const u8 *in_ptr, u64 in_len_and_query,
                                    u8 *out_ptr, u64 out_cap,
                                    u8 *heap_ptr, u64 heap_cap);
  u64 sundance_prop_close_frontend(const u8 *fe_ptr, u64 fe_len_and_fuel,
                                   u8 *out_ptr, u64 out_cap,
                                   u8 *work_ptr, u64 work_cap);
  u64 sundance_bv_solve_prob_fueled(const u8 *prob_ptr, u64 prob_len_and_fuel,
                                    u8 *out_ptr, u64 out_cap,
                                    u8 *work_ptr, u64 work_cap);
}

namespace sundance::bv {

// `in_len_and_query`: low 32 = in_len, high 32 = 0 (final check-sat) or (query_idx + 1).
// `out_cap_and_fuel`: low 32 = out_cap, high 32 = 0 (DEFAULT_SOLVE_FUEL) or solve_fuel.
extern \"C\" u64 sundance_prop_solve_smt2(const u8 *in_ptr, u64 in_len_and_query,
                                          u8 *out_ptr, u64 out_cap_and_fuel,
                                          u8 *work_ptr, u64 work_cap) {
  if (in_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 out_cap = out_cap_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(out_cap_and_fuel >> 32);
  u64 in_len = in_len_and_query & 0xFFFFFFFFULL;
  u32 q_enc = static_cast<u32>(in_len_and_query >> 32);
  u32 q_arg = (q_enc == 0u) ? CPC_NONE_ID : (q_enc - 1u);
  u64 fe_query = in_len | (static_cast<u64>(q_arg) << 32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 131072ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 fe_cap = align8_u64(avail >> 2);
  if (fe_cap < 16384ULL || avail <= fe_cap + 65536ULL) { return 0ULL; }
  u8 *fe_out = wbase;
  u8 *sub_work = wbase + fe_cap;
  u64 sub_wcap = avail - fe_cap;
  if (sundance_frontend_query_bytes(in_ptr, fe_query, fe_out, fe_cap,
                                    sub_work, sub_wcap) != 1ULL) {
    return 0ULL;
  }
  u64 pk_fe = (fe_cap > 0xFFFFFFFFULL ? 0xFFFFFFFFULL : fe_cap) |
              (static_cast<u64>(fuel32) << 32);
  return sundance_prop_close_frontend(fe_out, pk_fe, out_ptr, out_cap, sub_work, sub_wcap);
}

extern \"C\" u64 sundance_bv_solve_smt2(const u8 *in_ptr, u64 in_len_and_query,
                                        u8 *out_ptr, u64 out_cap_and_fuel,
                                        u8 *work_ptr, u64 work_cap) {
  if (in_ptr == nullptr || out_ptr == nullptr || work_ptr == nullptr) { return 0ULL; }
  u64 out_cap = out_cap_and_fuel & 0xFFFFFFFFULL;
  u32 fuel32 = static_cast<u32>(out_cap_and_fuel >> 32);
  u64 in_len = in_len_and_query & 0xFFFFFFFFULL;
  u32 q_enc = static_cast<u32>(in_len_and_query >> 32);
  u32 q_arg = (q_enc == 0u) ? CPC_NONE_ID : (q_enc - 1u);
  u64 fe_query = in_len | (static_cast<u64>(q_arg) << 32);
  u64 waddr = reinterpret_cast<u64>(work_ptr);
  u64 pad = (8ULL - (waddr & 7ULL)) & 7ULL;
  if (work_cap <= pad + 131072ULL || out_cap < 128ULL) { return 0ULL; }
  u8 *wbase = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 fe_cap = align8_u64(avail >> 2);
  if (fe_cap < 16384ULL || avail <= fe_cap + 65536ULL) { return 0ULL; }
  u8 *fe_out = wbase;
  u8 *sub_work = wbase + fe_cap;
  u64 sub_wcap = avail - fe_cap;
  if (sundance_frontend_query_bytes(in_ptr, fe_query, fe_out, fe_cap,
                                    sub_work, sub_wcap) != 1ULL) {
    return 0ULL;
  }
  if (read_u32_le(fe_out, 0ULL) != 1u || read_u32_le(fe_out, 84ULL) != 0u) { return 0ULL; }
  u64 p_off = static_cast<u64>(read_u32_le(fe_out, 48ULL));
  u64 p_len = static_cast<u64>(read_u32_le(fe_out, 52ULL));
  if (p_len == 0ULL || p_off + p_len > fe_cap || 32ULL + p_len >= out_cap) { return 0ULL; }
  for (u64 i = 0ULL; i < p_len; i = i + 1ULL) { out_ptr[32ULL + i] = fe_out[p_off + i]; }
  u64 pay_off = align8_u64(32ULL + p_len);
  for (u64 z = 32ULL + p_len; z < pay_off && z < out_cap; z = z + 1ULL) { out_ptr[z] = 0u; }
  if (pay_off >= out_cap) { return 0ULL; }
  u64 pk_plen = p_len | (static_cast<u64>(fuel32) << 32);
  u64 rc = sundance_bv_solve_prob_fueled(out_ptr + 32ULL, pk_plen,
                                         out_ptr + pay_off, out_cap - pay_off,
                                         sub_work, sub_wcap);
  if (rc != 10ULL && rc != 20ULL) { return 0ULL; }
  u32 pay_len = 0u;
  u32 n_steps = 0u;
  if (rc == 10ULL) {
    pay_len = read_u32_le(out_ptr + pay_off, 12ULL);
  } else {
    n_steps = read_u32_le(out_ptr + pay_off, 28ULL);
    u32 sw = read_u32_le(out_ptr + pay_off, 32ULL);
    u32 ab = read_u32_le(out_ptr + pay_off, 44ULL);
    u64 c_sz = align8_u64(align8_u64(64ULL + static_cast<u64>(sw) * 4ULL) + static_cast<u64>(ab));
    pay_len = static_cast<u32>(c_sz);
  }
  write_u32_le(out_ptr, 0ULL, SCPR_RES_MAGIC);
  write_u32_le(out_ptr, 4ULL, static_cast<u32>(rc));
  write_u32_le(out_ptr, 8ULL, 32u);
  write_u32_le(out_ptr, 12ULL, static_cast<u32>(p_len));
  write_u32_le(out_ptr, 16ULL, static_cast<u32>(pay_off));
  write_u32_le(out_ptr, 20ULL, pay_len);
  write_u32_le(out_ptr, 24ULL, n_steps);
  write_u32_le(out_ptr, 28ULL, (rc == 20ULL) ? 2u : 0u);
  return rc;
}

} // namespace sundance::bv
"

/-! ## 4. Module Assembly & Closed Linker (`Kissat` + `Bitblast` + `Lrat` + `BvPoly` + `Cnf`) -/

/-- Functions elaborated in `KissatBridge` (without `Cnf` frontend externs). -/
def kissatBridgeFns : List Fn :=
  kissat_lrat_cap_fns ++ kissat_bv_guard_fns ++ kissat_bridge_cert_fns ++
  kissat_bridge_chk_fns ++ kissat_bridge_fns ++
  kissat_prop_close_fns ++ kissat_prop_entry_fns

/-- Standalone bridge sub-module (`kissatBridgeModule`). -/
def kissatBridgeModule : LeanQbe.T.Module :=
  { fns := kissatBridgeFns
    externs :=
      [ ⟨"bv_validate", [i64, i64], [.bool]⟩
      , ⟨"bv_init_workspace", [i64, i64, i64, i64], [.bool]⟩
      , ⟨"bv_eval_program", [i64], [.bool]⟩
      , ⟨"bv_coi_mark", [i64, i32], []⟩
      , ⟨"bv_dimacs_write", [i64, i32], [.bool]⟩
      , ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"bvpoly_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"sundance_bv_lower_sub_art", [i64, i64, i64, i64, i64, i64], [i64]⟩
      , ⟨"sundance_bvpoly_try_emit", [i64, i64, i64, i64, i64, i64], [i64]⟩ ]
    exits := [] }

/-- Combined data-pure function list (`Kissat` `418` + `Bitblast` `64` + `LratBytes` `8` +
`BvLower` + `BvPolyEmit` + `KissatBridge`). -/
def sundanceBvBackendFns : List Fn :=
  kissatFns
  ++ bitblastFns
  ++ lratBytesFns
  ++ bvLowerFns
  ++ bvPolyEmitFns
  ++ kissatBridgeFns

/-- Data-pure Sundance BV/SAT backend module leaving only `bvpoly_check_bytes` as an extern slot so
`Sundance/Src/` stays 100% free of `*Spec*` imports. -/
def sundanceBvBackendModule : LeanQbe.T.Module :=
  { fns := sundanceBvBackendFns
    externs := [⟨"bvpoly_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]
    exits := [] }

/-- Link `bvPolyFns` (`GrindCheckers.BvPoly.bvpoly_fns`) ahead of `sundanceBvBackendFns` to form a
closed, `0`-extern, `0`-exit acyclic module. -/
def linkSundanceBvBackend (bvPolyFns : List Fn) : LeanQbe.T.Module :=
  { fns := bvPolyFns ++ sundanceBvBackendFns
    externs := []
    exits := [] }

/-- Combined SMT-LIB2 Prop + BV backend function list linking `Cnf.sundanceFrontendFns`. -/
def sundancePropBvFns : List Fn :=
  Cnf.sundanceFrontendFns ++ sundanceBvBackendFns ++ kissat_prop_driver_fns

/-- Data-pure SMT-LIB2 Prop + BV module (leaving only `bvpoly_check_bytes` as extern slot). -/
def sundancePropBvModule : LeanQbe.T.Module :=
  { fns := sundancePropBvFns
    externs := [⟨"bvpoly_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩]
    exits := [] }

/-- Link `bvPolyFns` ahead of `sundancePropBvFns` to form a closed `0`-extern, `0`-exit module. -/
def linkSundancePropBvBackend (bvPolyFns : List Fn) : LeanQbe.T.Module :=
  { fns := bvPolyFns ++ sundancePropBvFns
    externs := []
    exits := [] }

end

#guard kissatBridgeModule.checkAcyclic == true
#guard kissatBridgeModule.fns.all (fun f => f.as.length <= 6)
#guard sundanceBvBackendModule.checkAcyclic == true
#guard sundanceBvBackendModule.exits.isEmpty
#guard sundanceBvBackendModule.fns.all (fun f => f.as.length <= 6)
#guard (sundanceBvBackendModule.fns.map Fn.name).eraseDups.length ==
  sundanceBvBackendModule.fns.length
#guard sundancePropBvModule.checkAcyclic == true
#guard sundancePropBvModule.exits.isEmpty
#guard sundancePropBvModule.fns.all (fun f => f.as.length <= 6)
#guard (sundancePropBvModule.fns.map Fn.name).eraseDups.length ==
  sundancePropBvModule.fns.length

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

private theorem lb_parse_hdr_wf : Func.Wf lbParseDimacsHeader := c0_wf_of_reify rfl
private theorem lb_parse_body_wf : Func.Wf lbParseDimacsBody := c0_wf_of_reify rfl
private theorem lb_read_lits_wf : Func.Wf lbReadAddLits := c0_wf_of_reify rfl
private theorem lb_rat_exh_wf : Func.Wf lbRatExhaustive := c0_wf_of_reify rfl
private theorem lb_rat_chk_wf : Func.Wf lbRatCheck := c0_wf_of_reify rfl
private theorem lb_rup_chk_wf : Func.Wf lbRupCheck := c0_wf_of_reify rfl
private theorem lb_chk_prf_wf : Func.Wf lbCheckPrf := c0_wf_of_reify rfl
private theorem lb_chk_bytes_wf : Func.Wf lratCheckBytes := c0_wf_of_reify rfl

private theorem lratBytesFns_wf_local : ∀ f ∈ lratBytesFns, f.Wf := by
  intro f hf
  simp only [lratBytesFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_parse_hdr_wf
  · exact lb_parse_body_wf
  · exact lb_read_lits_wf
  · exact lb_rat_exh_wf
  · exact lb_rat_chk_wf
  · exact lb_rup_chk_wf
  · exact lb_chk_prf_wf
  · exact lb_chk_bytes_wf

/-- Every function in `kissatBridgeModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem kissatBridgeModule_wf : ∀ f ∈ kissatBridgeModule.fns, f.Wf := by
  have h := append_wf kissat_lrat_cap_fns_wf kissat_bv_guard_fns_wf
  have h := append_wf h kissat_bridge_cert_fns_wf
  have h := append_wf h kissat_bridge_chk_fns_wf
  have h := append_wf h kissat_bridge_fns_wf
  have h := append_wf h kissat_prop_close_fns_wf
  exact append_wf h kissat_prop_entry_fns_wf

/-- Every function in `sundanceBvBackendModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem sundanceBvBackendModule_wf : ∀ f ∈ sundanceBvBackendModule.fns, f.Wf := by
  have h := append_wf kissatModule_wf bitblastModule_wf
  have h := append_wf h lratBytesFns_wf_local
  have h := append_wf h bvLowerModule_wf
  have h := append_wf h bvPolyEmitModule_wf
  exact append_wf h kissatBridgeModule_wf

/-- Every function in `linkSundanceBvBackend bvPolyFns` is PHOAS well-formed whenever `bvPolyFns` is
well-formed (`<= std3`). -/
theorem linkSundanceBvBackend_wf {bvPolyFns : List Fn}
    (hbvp : ∀ f ∈ bvPolyFns, f.Wf) :
    ∀ f ∈ (linkSundanceBvBackend bvPolyFns).fns, f.Wf :=
  append_wf hbvp sundanceBvBackendModule_wf

/-- Every function in `sundancePropBvModule` is PHOAS well-formed (`Func.Wf`, `<= std3`). -/
theorem sundancePropBvModule_wf : ∀ f ∈ sundancePropBvModule.fns, f.Wf := by
  have h := append_wf Cnf.sundanceFrontendMod_wf sundanceBvBackendModule_wf
  exact append_wf h kissat_prop_driver_fns_wf

/-- Every function in `linkSundancePropBvBackend bvPolyFns` is PHOAS well-formed (`<= std3`). -/
theorem linkSundancePropBvBackend_wf {bvPolyFns : List Fn}
    (hbvp : ∀ f ∈ bvPolyFns, f.Wf) :
    ∀ f ∈ (linkSundancePropBvBackend bvPolyFns).fns, f.Wf :=
  append_wf hbvp sundancePropBvModule_wf

end

end LeanQbe.T.Examples.Sundance.Src.KissatBridge
