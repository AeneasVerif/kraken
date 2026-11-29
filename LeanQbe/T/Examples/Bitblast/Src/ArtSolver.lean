/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Bitblast.Src.Header
import LeanQbe.T.Examples.Bitblast.Src.HeaderElab
import LeanQbe.T.Examples.Arisca.Src.Header
meta import LeanQbe.T.Examples.Bitblast.Src.Split
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.Bitblast.Src.Header
meta import LeanQbe.T.Examples.Arisca.Src.Header

/-!
# Bitblast + ARiSCA `ART v1.5` (`SPEC_MITER`) C0 Bridge (`Bitblast/Src/ArtSolver.lean`)

Provides closed, acyclic, zero-extern C0 entrypoints combining `Bitblast/Src/Split` (`bbCoreFns`:
`bv_validate`, `bv_init_workspace`, `bv_eval_program`) with `Arisca/Src` (`arisca_check_aig`):
- `bv_solve_bytes_art(prog_ptr, prog_len, art_ptr, art_len, work_ptr, work_cap) -> u64`:
  validates `BVP1`, verifies root is unconditional `BNot (Eq lhs rhs)` (`1 <= w <= 128`),
  bitblasts into packed AoS `u64 *aig` + slices `outA[0..w)`, `outB[0..w)`, and checks `art`
  zero-copy via `arisca_check_aig` (`20ULL` on accept, `0ULL` on reject).
- `bv_bitblast_to_amit(prog_ptr, prog_len, work_ptr, work_cap, out_ptr, out_cap) -> u64`:
  runs the identical `BVP1` miter bitblaster and serializes the exact `Ref.Aig` miter in `AMIT` v1
  wire format (`0x54494D41`, `I`, `A`, `w`, interleaved `(rhs0, rhs1)`, `outA[0..w)`, `outB[0..w)`).
- `arisca_check_amit_bytes(amit_ptr, amit_len, art_ptr, art_len, work_ptr, work_cap) -> u64`:
  checks an `AMIT` v1 miter + `ART v1.5` certificate directly via `arisca_check_aig`.

Strictly data-pure (`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Src.ArtSolver

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Arisca.Src

@[expose] public section

bitblast_c0! art_solver "
#include \"bitblast_internal.h\"
#include \"arisca_internal.h\"

#define BV_AMIT_MAGIC        0x54494D41u
#define BV_ART_BB_INIT_BYTES 8388608ULL
#define BV_AMIT_NEED_BIT     0x8000000000000000ULL

extern u32 bv_read_u32(u64 prog_ptr, u64 idx);
extern bool bv_validate(u64 prog_ptr, u64 prog_len);
extern bool bv_init_workspace(BVHdr *h, u64 work_base, u64 avail, u64 prog_ptr);
extern bool bv_eval_program(BVHdr *h);

extern u8 *ar_aalloc(ArCtx *cx, u64 bytes);
extern bool arisca_check_aig(ArCtx *cx, u8 *art, u64 art_len);

void bv_write_u32_le(u64 buf_ptr, u64 idx, u32 v) {
  u8 *p = (u8 *)(buf_ptr + (idx << 2));
  p[0] = (u8)(v & 0xFFu);
  p[1] = (u8)((v >> 8) & 0xFFu);
  p[2] = (u8)((v >> 16) & 0xFFu);
  p[3] = (u8)((v >> 24) & 0xFFu);
}

bool bv_check_miter_root(u64 prog_ptr) {
  u32 n_vars = bv_read_u32(prog_ptr, 2ULL);
  u32 n_cwords = bv_read_u32(prog_ptr, 4ULL);
  u32 root = bv_read_u32(prog_ptr, 5ULL);
  u64 nodes_w = BV_NODES_OFF(n_vars, n_cwords);
  u64 rbase = nodes_w + (u64)root * 5ULL;
  u32 rop = bv_read_u32(prog_ptr, rbase);
  if (rop != BV_OP_BNOT) { return false; }
  u32 eq_node = bv_read_u32(prog_ptr, rbase + 2ULL);
  u64 ebase = nodes_w + (u64)eq_node * 5ULL;
  u32 eop = bv_read_u32(prog_ptr, ebase);
  if (eop != BV_OP_EQ) { return false; }
  u32 lhs_node = bv_read_u32(prog_ptr, ebase + 2ULL);
  u32 ew = bv_read_u32(prog_ptr, nodes_w + (u64)lhs_node * 5ULL + 1ULL);
  return ew >= 1u && ew <= 128u;
}

u64 bv_eval_miter_with_retry(u64 prog_ptr, u64 work_base, u64 max_bb_avail) {
  u64 bb = (max_bb_avail > BV_ART_BB_INIT_BYTES) ? BV_ART_BB_INIT_BYTES : max_bb_avail;
  while (bb >= BV_HDR_BYTES) {
    u8 *zp = (u8 *)work_base;
    u64 zi = 0ULL;
    while (zi < BV_HDR_BYTES) {
      zp[zi] = (u8)0;
      zi = zi + 1ULL;
    }
    BVHdr *h = (BVHdr *)work_base;
    if (bv_init_workspace(h, work_base, bb, prog_ptr)) {
      if (bv_eval_program(h)) {
        return bb;
      }
    }
    if (bb >= max_bb_avail) {
      return 0ULL;
    }
    if (bb > (max_bb_avail >> 1)) {
      bb = max_bb_avail;
    } else {
      bb = bb << 1;
    }
  }
  return 0ULL;
}

u64 bv_bitblast_to_amit(u64 prog_ptr, u64 prog_len, u64 work_ptr, u64 work_cap,
                        u64 out_ptr, u64 out_cap) {
  if (prog_ptr == 0ULL || work_ptr == 0ULL) { return 0ULL; }
  if (prog_len > 0xFFFFFFFFFFFFFFFFULL - prog_ptr) { return 0ULL; }
  if (work_cap > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return 0ULL; }
  if (out_ptr != 0ULL && out_cap > 0xFFFFFFFFFFFFFFFFULL - out_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + BV_HDR_BYTES) { return 0ULL; }
  if (!bv_validate(prog_ptr, prog_len)) { return 0ULL; }
  if (!bv_check_miter_root(prog_ptr)) { return 0ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 used_bb = bv_eval_miter_with_retry(prog_ptr, work_base, avail);
  if (used_bb == 0ULL) { return 0ULL; }
  BVHdr *h = (BVHdr *)work_base;
  u64 nodes_w = BV_NODES_OFF(h->n_vars, h->n_cwords);
  u32 eq_node = bv_read_u32(prog_ptr, nodes_w + (u64)h->root_node * 5ULL + 2ULL);
  u64 ebase = nodes_w + (u64)eq_node * 5ULL;
  u32 lhs_node = bv_read_u32(prog_ptr, ebase + 2ULL);
  u32 rhs_node = bv_read_u32(prog_ptr, ebase + 3ULL);
  u32 ew = bv_read_u32(prog_ptr, nodes_w + (u64)lhs_node * 5ULL + 1ULL);
  u32 I = h->num_atoms;
  if (h->aig_len < I + 1u) { return 0ULL; }
  u32 A = h->aig_len - (I + 1u);
  u64 total_words = 4ULL + 2ULL * (u64)A + 2ULL * (u64)ew;
  u64 total_bytes = total_words << 2;
  if (out_ptr == 0ULL || out_cap < total_bytes) {
    return BV_AMIT_NEED_BIT | total_bytes;
  }
  bv_write_u32_le(out_ptr, 0ULL, BV_AMIT_MAGIC);
  bv_write_u32_le(out_ptr, 1ULL, I);
  bv_write_u32_le(out_ptr, 2ULL, A);
  bv_write_u32_le(out_ptr, 3ULL, ew);
  u64 *aig = (u64 *)h->aig_ptr;
  u32 k = 0u;
  while (k < A) {
    u64 entry = aig[I + 1u + k];
    u64 widx = 4ULL + 2ULL * (u64)k;
    bv_write_u32_le(out_ptr, widx, (u32)(entry & 0xFFFFFFFFULL));
    bv_write_u32_le(out_ptr, widx + 1ULL, (u32)(entry >> 32));
    k = k + 1u;
  }
  u32 *slice_off = (u32 *)h->slice_off_ptr;
  u32 *lits = (u32 *)h->lits_ptr;
  u32 lhs_off = slice_off[lhs_node];
  u32 rhs_off = slice_off[rhs_node];
  u64 outA_base = 4ULL + 2ULL * (u64)A;
  u64 outB_base = outA_base + (u64)ew;
  u32 j = 0u;
  while (j < ew) {
    bv_write_u32_le(out_ptr, outA_base + (u64)j, lits[lhs_off + j]);
    bv_write_u32_le(out_ptr, outB_base + (u64)j, lits[rhs_off + j]);
    j = j + 1u;
  }
  return total_bytes;
}

u64 bv_solve_bytes_art(u64 prog_ptr, u64 prog_len, u64 art_ptr, u64 art_len,
                       u64 work_ptr, u64 work_cap) {
  if (prog_ptr == 0ULL || art_ptr == 0ULL || work_ptr == 0ULL) { return AR_REJECT; }
  if (prog_len > 0xFFFFFFFFFFFFFFFFULL - prog_ptr) { return AR_REJECT; }
  if (art_len > 0xFFFFFFFFFFFFFFFFULL - art_ptr) { return AR_REJECT; }
  if (work_cap > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return AR_REJECT; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + BV_HDR_BYTES + sizeof(ArCtx) + 8192ULL) { return AR_REJECT; }
  if (!bv_validate(prog_ptr, prog_len)) { return AR_REJECT; }
  if (!bv_check_miter_root(prog_ptr)) { return AR_REJECT; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 max_bb = avail >> 2;
  if (max_bb < BV_HDR_BYTES + 256ULL) { return AR_REJECT; }
  u64 used_bb = bv_eval_miter_with_retry(prog_ptr, work_base, max_bb);
  if (used_bb == 0ULL) { return AR_REJECT; }
  BVHdr *h = (BVHdr *)work_base;
  u32 *slice_off = (u32 *)h->slice_off_ptr;
  if (slice_off[h->root_node] == 0u) {
    return AR_ACCEPT;
  }
  u64 nodes_w = BV_NODES_OFF(h->n_vars, h->n_cwords);
  u32 eq_node = bv_read_u32(prog_ptr, nodes_w + (u64)h->root_node * 5ULL + 2ULL);
  u64 ebase = nodes_w + (u64)eq_node * 5ULL;
  u32 lhs_node = bv_read_u32(prog_ptr, ebase + 2ULL);
  u32 rhs_node = bv_read_u32(prog_ptr, ebase + 3ULL);
  u32 ew = bv_read_u32(prog_ptr, nodes_w + (u64)lhs_node * 5ULL + 1ULL);
  u32 I = h->num_atoms;
  if (h->aig_len < I + 1u) { return AR_REJECT; }
  u32 A = h->aig_len - (I + 1u);
  if ((u64)I + (u64)A > 0x3FFFFFF0ULL) { return AR_REJECT; }
  u64 bb_aligned = (used_bb + 7ULL) & ~7ULL;
  if (avail <= bb_aligned || avail - bb_aligned < sizeof(ArCtx) + 4096ULL) {
    return AR_REJECT;
  }
  u64 ar_base = work_base + bb_aligned;
  u64 ar_avail = avail - bb_aligned;
  u8 *zp = (u8 *)ar_base;
  u64 zi = 0ULL;
  while (zi < sizeof(ArCtx)) {
    zp[zi] = (u8)0;
    zi = zi + 1ULL;
  }
  ArCtx *cx = (ArCtx *)ar_base;
  cx->w = zp;
  cx->wlen = ar_avail;
  cx->top = sizeof(ArCtx);
  cx->I = I;
  cx->A = A;
  cx->M = I + A;
  cx->O = 2u * ew;
  cx->aig = (u64 *)h->aig_ptr;
  cx->olit = (u32 *)ar_aalloc(cx, 4ULL * (u64)cx->O);
  if (cx->olit == NULL) {
    return AR_REJECT;
  }
  u32 *lits = (u32 *)h->lits_ptr;
  u32 lhs_off = slice_off[lhs_node];
  u32 rhs_off = slice_off[rhs_node];
  u32 j = 0u;
  while (j < ew) {
    cx->olit[j] = lits[lhs_off + j];
    cx->olit[ew + j] = lits[rhs_off + j];
    j = j + 1u;
  }
  if (arisca_check_aig(cx, (u8 *)art_ptr, art_len)) {
    return AR_ACCEPT;
  }
  return AR_REJECT;
}

u64 arisca_check_amit_bytes(u64 amit_ptr, u64 amit_len, u64 art_ptr, u64 art_len,
                            u64 work_ptr, u64 work_cap) {
  if (amit_ptr == 0ULL || art_ptr == 0ULL || work_ptr == 0ULL) { return AR_REJECT; }
  if (amit_len < 16ULL || (amit_len & 3ULL) != 0ULL) { return AR_REJECT; }
  if (amit_len > 0xFFFFFFFFFFFFFFFFULL - amit_ptr) { return AR_REJECT; }
  if (art_len > 0xFFFFFFFFFFFFFFFFULL - art_ptr) { return AR_REJECT; }
  if (work_cap > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return AR_REJECT; }
  if (bv_read_u32(amit_ptr, 0ULL) != BV_AMIT_MAGIC) { return AR_REJECT; }
  u32 I = bv_read_u32(amit_ptr, 1ULL);
  u32 A = bv_read_u32(amit_ptr, 2ULL);
  u32 ew = bv_read_u32(amit_ptr, 3ULL);
  if (ew < 1u || ew > 128u) { return AR_REJECT; }
  if ((u64)I + (u64)A > 0x3FFFFFF0ULL) { return AR_REJECT; }
  u64 expected_bytes = (4ULL + 2ULL * (u64)A + 2ULL * (u64)ew) << 2;
  if (amit_len != expected_bytes) { return AR_REJECT; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + sizeof(ArCtx)) { return AR_REJECT; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u8 *zp = (u8 *)work_base;
  u64 zi = 0ULL;
  while (zi < sizeof(ArCtx)) {
    zp[zi] = (u8)0;
    zi = zi + 1ULL;
  }
  ArCtx *cx = (ArCtx *)work_base;
  cx->w = zp;
  cx->wlen = avail;
  cx->top = sizeof(ArCtx);
  cx->I = I;
  cx->A = A;
  cx->M = I + A;
  cx->O = 2u * ew;
  cx->aig = (u64 *)ar_aalloc(cx, 8ULL * ((u64)cx->M + 1ULL));
  cx->olit = (u32 *)ar_aalloc(cx, 4ULL * (u64)cx->O);
  if (cx->aig == NULL || cx->olit == NULL) {
    return AR_REJECT;
  }
  u32 k = 0u;
  while (k < A) {
    u64 widx = 4ULL + 2ULL * (u64)k;
    u32 r0 = bv_read_u32(amit_ptr, widx);
    u32 r1 = bv_read_u32(amit_ptr, widx + 1ULL);
    cx->aig[I + 1u + k] = ((u64)r0) | (((u64)r1) << 32);
    k = k + 1u;
  }
  u64 out_base = 4ULL + 2ULL * (u64)A;
  u32 j = 0u;
  while (j < cx->O) {
    cx->olit[j] = bv_read_u32(amit_ptr, out_base + (u64)j);
    j = j + 1u;
  }
  if (arisca_check_aig(cx, (u8 *)art_ptr, art_len)) {
    return AR_ACCEPT;
  }
  return AR_REJECT;
}
"

/-- Ordered live functions of `Bitblast/Src/ArtSolver.lean` (`6` fns). -/
def fns : List Fn := art_solver_fns

/-- Top-level C0 entry function `bv_solve_bytes_art` (`[i64 × 6] → [i64]`). -/
def bvSolveBytesArtFn : Fn := bv_solve_bytes_art

/-- Sub-module containing solely the `6` `ArtSolver` bridge functions. -/
def artSolverModule : LeanQbe.T.Module :=
  { fns := fns, externs := [], exits := [] }

/-- Flat topological concatenation of `bbCoreFns` (`63`), `ariscaFns` (`45`),
and `ArtSolver.fns` (`6`, total `114` fns). -/
def ariscaSolverFns : List Fn :=
  Split.bbCoreFns
  ++ LeanQbe.T.Examples.Arisca.Src.Module.ariscaFns
  ++ fns

/-- Closed, acyclic, zero-extern `LeanQbe.T.Module` for `libarisca_qbe`. -/
def ariscaSolverModule : LeanQbe.T.Module :=
  { fns := ariscaSolverFns, externs := [], exits := [] }

end

#guard fns.length == 6
#guard ariscaSolverModule.fns.length == 114
#guard (ariscaSolverModule.fns.map Fn.name).eraseDups.length == 114
#guard ariscaSolverModule.checkAcyclic == true
#guard ariscaSolverModule.exits.isEmpty
#guard ariscaSolverModule.externs.isEmpty
#guard ariscaSolverModule.fns.all (fun f => f.as.length <= 6)

public section

theorem bvSolveBytesArtFn_at_112 :
    ariscaSolverModule.fns[112]? = some bvSolveBytesArtFn := rfl

theorem bvSolveBytesArtFn_mem : bvSolveBytesArtFn ∈ ariscaSolverModule.fns :=
  List.mem_of_getElem? bvSolveBytesArtFn_at_112

theorem bvSolveBytesArtFn_name : bvSolveBytesArtFn.name = "bv_solve_bytes_art" := rfl

theorem bvSolveBytesArtFn_as :
    bvSolveBytesArtFn.as = [i64, i64, i64, i64, i64, i64] := rfl

theorem bvSolveBytesArtFn_rs : bvSolveBytesArtFn.rs = [i64] := rfl

theorem ariscaSolverModule_checkAcyclic : ariscaSolverModule.checkAcyclic = true := by
  bitblast_kernel_rfl

theorem bv_write_u32_le_wf : Func.Wf bv_write_u32_le_body := by bitblast_wf_reify
theorem bv_check_miter_root_wf : Func.Wf bv_check_miter_root_body := by bitblast_wf_reify
theorem bv_eval_miter_with_retry_wf : Func.Wf bv_eval_miter_with_retry_body := by bitblast_wf_reify
theorem bv_bitblast_to_amit_wf : Func.Wf bv_bitblast_to_amit_body := by bitblast_wf_reify
theorem bv_solve_bytes_art_wf : Func.Wf bv_solve_bytes_art_body := by bitblast_wf_reify
theorem arisca_check_amit_bytes_wf : Func.Wf arisca_check_amit_bytes_body := by bitblast_wf_reify

theorem fns_wf : ∀ f ∈ fns, f.Wf := by
  intro f hf
  simp only [fns, art_solver_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bv_write_u32_le_wf
  · exact bv_check_miter_root_wf
  · exact bv_eval_miter_with_retry_wf
  · exact bv_bitblast_to_amit_wf
  · exact bv_solve_bytes_art_wf
  · exact arisca_check_amit_bytes_wf

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem ariscaSolverModule_wf : ∀ f ∈ ariscaSolverModule.fns, f.Wf := by
  have h := append_wf Split.bbCoreModule_wf LeanQbe.T.Examples.Arisca.Src.Module.ariscaModule_wf
  exact append_wf h fns_wf

end

end LeanQbe.T.Examples.Bitblast.Src.ArtSolver
