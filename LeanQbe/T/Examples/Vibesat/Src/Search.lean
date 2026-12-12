/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Kissat.Src.Header
public import LeanQbe.T.Examples.Kissat.Src.Search
import LeanQbe.T.Examples.Kissat.Src.HeaderElab

/-!
# Vibesat C0 Preprocessing, Search & Top-Level Entry (`Vibesat.Src.Search`)

Reuses `Kissat.Src.Search.{kissat_simplify, kissat_search}` directly (eliminating the C0 fork of
`simplify` and `search`) alongside the `3` Vibesat-specific entry/preprocessing functions:
- `vibesat_preprocess_m6`: calls `vibesat_card_refute` and `vibesat_xorgauss_wasm` at level 0.
- `vibesat_simplify_m6`: direct alias of `Kissat.Src.Search.kissat_simplify`
  (`"vibesat_simplify_m6"` symbol so `fullPlan` keeps the exact `<= 2048 B` dual-arch stack budget).
- `vibesat_search_m6`: `Kissat.Src.Search.kissat_search` with `"kissat_simplify"` redirected to
  `"vibesat_simplify_m6"` via `renameCallFunc`.
- `vibesat_solve_bytes_wasm`: `6`-arg entry accepting caller-supplied `vm_ctx`.
- `vibesat_solve_bytes`: `5`-arg drop-in replacement for `kissat_solve_bytes` carving `WasmVmCtx`
  and page-aligned `wasm_mem` from `[work_ptr, work_ptr + work_cap)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Src.Search

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Src

@[expose] public section

/-- Pure structural byte-list equality avoiding `Quot.sound` in kernel `Wf` footprints. -/
def u8ListBeq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x.toNat y.toNat && u8ListBeq xs ys
  | _, _ => false

/-- Pure structural symbol equality avoiding `Quot.sound` in kernel `Wf` axiom footprints. -/
def symEq (a b : Sym) : Bool :=
  u8ListBeq a.toByteArray.data.toList b.toByteArray.data.toList

mutual
/-- Rename direct/table call targets matching `oldSym` to `newSym` in a PHOAS `Expr`. -/
def renameCallExpr (oldSym newSym : Sym) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    Expr V L rs → Expr V L rs
  | .let_ op k => .let_ op fun v => renameCallExpr oldSym newSym (k v)
  | .roAddr s k => .roAddr s fun v => renameCallExpr oldSym newSym (k v)
  | .fnAddr s k => .fnAddr s fun v => renameCallExpr oldSym newSym (k v)
  | .load t a k => .load t a fun v => renameCallExpr oldSym newSym (k v)
  | .store v a k => .store v a (renameCallExpr oldSym newSym k)
  | .call f args k h =>
      .call (if symEq f oldSym then newSym else f) args
        (fun v => renameCallExpr oldSym newSym (k v)) h
  | .callTable tbl idx args k =>
      .callTable
        { tbl with targets := tbl.targets.map fun f => if symEq f oldSym then newSym else f }
        idx args fun v => renameCallExpr oldSym newSym (k v)
  | .callInd fn args k => .callInd fn args fun v => renameCallExpr oldSym newSym (k v)
  | .stackalloc sz al body k =>
      .stackalloc sz al (fun p d => renameCallExpr oldSym newSym (body p d))
        (fun v => renameCallExpr oldSym newSym (k v))
  | .jnz c t e => .jnz c (renameCallExpr oldSym newSym t) (renameCallExpr oldSym newSym e)
  | .jump j args => .jump j args
  | .ret vs => .ret vs
  | .exit f args => .exit f args
  | .hlt => .hlt
  | .group bodies k =>
      .group (fun js => renameCallBlocks oldSym newSym (bodies js))
        (fun js => renameCallExpr oldSym newSym (k js))

/-- Rename direct/table call targets matching `oldSym` to `newSym` across PHOAS `Blocks`. -/
def renameCallBlocks (oldSym newSym : Sym) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → Blocks V L rs sig → Blocks V L rs sig
  | _, .nil => .nil
  | _, .cons b bs =>
      .cons (fun xs => renameCallExpr oldSym newSym (b xs)) (renameCallBlocks oldSym newSym bs)
end

/-- Rename direct/table call targets matching `oldSym` to `newSym` in a closed PHOAS `Func`. -/
def renameCallFunc (oldSym newSym : Sym) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  fun V L xs => renameCallExpr oldSym newSym (f V L xs)

kissat_c0! (postlude := false) searchOwn "
#include \"kissat_internal.h\"

extern u64 kissat_lucky(FullHdr *h);
extern u64 kissat_search_propagate(FullHdr *h);
extern u64 kissat_sparse_collect(FullHdr *h);
extern u64 kissat_compact(FullHdr *h);
extern u64 kissat_scale_delta_probe(FullHdr *h, u64 delta);
extern u64 kissat_probe(FullHdr *h, bool initial);
extern bool kissat_parse_header(u64 cnf_ptr, u64 cnf_end, KissatDimacs *d);
extern u64 kissat_fixed_bytes(u64 max_v);
extern u64 kissat_init_workspace(u64 cnf_ptr, u64 cnf_end, u64 work_base, u64 avail, u64 fuel);
extern u64 kissat_parse_dimacs_body(FullHdr *h, u64 cnf_end);
extern void kissat_extend(FullHdr *h);
extern u64 kissat_check_model(u64 cnf_ptr, u64 cnf_end, KissatDimacs *d, i8 *vals, u64 mv_max);
extern u64 vibesat_xorgauss_wasm(FullHdr *h, u64 vm_ctx);
extern u64 vibesat_card_refute(FullHdr *h);
extern u64 vibesat_search_m6(FullHdr *h);

u64 vibesat_preprocess_m6(FullHdr *h, u64 vm_ctx) {
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  u64 saved_lk_ticks = h->search_ticks;
  u64 lk = kissat_lucky(h);
  h->search_ticks = saved_lk_ticks;
  if (lk == 20ULL || lk == 10ULL) { return lk; }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (kissat_search_propagate(h) == 1ULL) { return 20ULL; }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
  if (vibesat_card_refute(h) == 20ULL) { return 20ULL; }
  u64 init_units_v10 = 0ULL;
  {
    i8 *fv = (i8 *)h->values; u32 *flvl = (u32 *)h->level;
    u64 fi = 0ULL;
    while (fi < h->cur_vars) { if (flvl[fi] == 0u && fv[fi << 1] != (i8)0) {
      init_units_v10 = init_units_v10 + 1ULL; } fi = fi + 1ULL;
    }
  }
  if (h->unflushed > 0ULL || h->trail_end > 0ULL || init_units_v10 > 0ULL) {
    while (true) {
      u64 sr2 = kissat_sparse_collect(h);
      if (sr2 == 2ULL) { return 20ULL; }
      if (sr2 == 3ULL || h->oom != 0ULL) { break; }
      u64 pr2 = kissat_search_propagate(h);
      if (pr2 == 1ULL) { return 20ULL; }
      if (pr2 == 2ULL) { break; }
      if (sr2 == 0ULL && h->propagated >= h->trail_end) { break; }
    }
    h->unflushed = 0ULL;
  }
  if ((h->trail_end > 0ULL || init_units_v10 > 0ULL) && h->unassigned > 0ULL) {
    u64 cr = kissat_compact(h);
    if (cr == 20ULL) { return 20ULL; }
    if (cr != 1ULL) { return 0ULL; }
  }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  if (h->unassigned == 0ULL) { return 10ULL; }
  if (vm_ctx != 0ULL && h->inconsistent == 0ULL && h->cur_level == 0ULL &&
      h->dense_mode == 0ULL && h->unassigned > 0ULL) {
    u64 xg = vibesat_xorgauss_wasm(h, vm_ctx);
    if (xg == 20ULL || xg == 10ULL) { return xg; }
    if (xg == 0ULL) { return 0ULL; }
    if (h->inconsistent != 0ULL) { return 20ULL; }
    if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }
    if (h->unassigned == 0ULL) { return 10ULL; }
  }
  h->probe_limit = kissat_scale_delta_probe(h, 100ULL);
  h->elim_limit = kissat_scale_delta_probe(h, 500ULL);
  if (kissat_probe(h, true) == 20ULL) { return 20ULL; }
  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL || h->fuel == 0ULL) { return 0ULL; }

  if (h->inconsistent != 0ULL) { return 20ULL; }
  if (h->oom != 0ULL) { return 0ULL; }
  if (h->unassigned == 0ULL) { return 10ULL; }
  h->probe_limit = kissat_scale_delta_probe(h, 100ULL);
  h->elim_limit = kissat_scale_delta_probe(h, 500ULL);
  return 1ULL;
}

u64 vibesat_solve_bytes_wasm(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                             u64 work_cap, u64 fuel, u64 vm_ctx) {
  if (fuel == 0ULL || cnf_ptr == 0ULL || work_ptr == 0ULL) { return 0ULL; }
  if (cnf_len > (~0ULL) - cnf_ptr || work_cap > (~0ULL) - work_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + M6_HDR_TOTAL_BYTES) { return 0ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 cnf_end = cnf_ptr + cnf_len;
  u64 hdr_addr = kissat_init_workspace(cnf_ptr, cnf_end, work_base, avail, fuel);
  if (hdr_addr == 0ULL) { return 0ULL; }
  FullHdr *h = (FullHdr *)hdr_addr;
  u64 pb = kissat_parse_dimacs_body(h, cnf_end);
  if (pb != 1ULL) { return pb; }
  u64 orig_mv = h->d.mv;
  u64 pp = vibesat_preprocess_m6(h, vm_ctx);
  if (pp == 20ULL) { return 20ULL; }
  u64 r = 0ULL;
  if (pp == 10ULL) {
    r = 10ULL;
  } else if (pp != 0ULL) {
    h->rng_state = 0ULL;
    r = vibesat_search_m6(h);
  }
  if (r == 10ULL) {
    kissat_extend(h);
    h->d.mv = orig_mv;
    h->bva_cap = h->max_vars - orig_mv;
    u64 ok = kissat_check_model(cnf_ptr, cnf_end, &h->d, (i8 *)h->values, orig_mv);
    return (ok == 1ULL) ? 10ULL : 0ULL;
  }
  return r;
}

u64 vibesat_solve_bytes(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                        u64 work_cap, u64 fuel) {
  if (fuel == 0ULL || cnf_ptr == 0ULL || work_ptr == 0ULL) { return 0ULL; }
  if (cnf_len > (~0ULL) - cnf_ptr || work_cap > (~0ULL) - work_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + M6_HDR_TOTAL_BYTES) { return 0ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 kissat_avail = avail;
  u64 vm_ctx = 0ULL;
  if (avail >= 1048576ULL) {
    u64 vm_ctx_addr = (work_base + avail - 32ULL) & (~31ULL);
    u64 wasm_bytes = (avail >> 2) & (~65535ULL);
    if (wasm_bytes < 524288ULL) { wasm_bytes = 524288ULL; }
    if (wasm_bytes > 16777216ULL) { wasm_bytes = 16777216ULL; }
    u64 need_kissat = M6_HDR_TOTAL_BYTES + 65536ULL;
    if (vm_ctx_addr > work_base + need_kissat + wasm_bytes) {
      u64 wasm_mem = (vm_ctx_addr - wasm_bytes) & (~15ULL);
      if (wasm_mem >= work_base + need_kissat && wasm_mem + wasm_bytes <= vm_ctx_addr) {
        u64 probe_hdr = work_base + M6_EXT_BYTES;
        u64 cand_avail = wasm_mem - work_base;
        FullHdr *ph = (FullHdr *)probe_hdr;
        if (kissat_parse_header(cnf_ptr, cnf_ptr + cnf_len, &ph->d)) {
          u64 mv = ph->d.mv;
          u64 nc = ph->d.nc;
          u64 f0 = kissat_fixed_bytes(mv);
          u64 body_avail = cand_avail - M6_EXT_BYTES;
          if (body_avail >= f0 && body_avail - f0 >= nc * 40ULL + 136ULL) {
            u64 *zp = (u64 *)wasm_mem;
            u64 zi = 0ULL;
            while (zi < 2048ULL) { zp[zi] = 0ULL; zi = zi + 1ULL; }
            u64 *vm = (u64 *)vm_ctx_addr;
            vm[0] = wasm_mem;
            vm[1] = wasm_bytes;
            vm[2] = wasm_bytes;
            vm_ctx = vm_ctx_addr;
            kissat_avail = cand_avail;
          }
        }
      }
    }
  }
  return vibesat_solve_bytes_wasm(cnf_ptr, cnf_len, work_base,
                                  kissat_avail, fuel, vm_ctx);
}
"

/-- Reused `Kissat.Src.Search.kissat_simplify_body` (`0` C0 duplication). -/
def vibesat_simplify_m6_body : Func [i64, .bool, .bool] [i64] :=
  Kissat.Src.Search.kissat_simplify_body

/-- Reused `Kissat.Src.Search.kissat_simplify` under symbol `"vibesat_simplify_m6"`. -/
def vibesat_simplify_m6 : Fn :=
  ⟨"vibesat_simplify_m6", [i64, .bool, .bool], [i64], vibesat_simplify_m6_body⟩

/-- Reused `Kissat.Src.Search.kissat_search_body` calling `"vibesat_simplify_m6"`. -/
def vibesat_search_m6_body : Func [i64] [i64] :=
  renameCallFunc "kissat_simplify" "vibesat_simplify_m6" Kissat.Src.Search.kissat_search_body

/-- Reused `Kissat.Src.Search.kissat_search` under symbol `"vibesat_search_m6"`. -/
def vibesat_search_m6 : Fn :=
  ⟨"vibesat_search_m6", [i64], [i64], vibesat_search_m6_body⟩

def search_fns : List Fn :=
  [vibesat_preprocess_m6, vibesat_simplify_m6, vibesat_search_m6,
   vibesat_solve_bytes_wasm, vibesat_solve_bytes]

def fns : List Fn := search_fns

end

public section

private theorem searchOwn_fns_wf : ∀ f ∈ searchOwn_fns, f.Wf :=
  fns_wf_cons (by kissat_wf_reify)
    (fns_wf_cons (by kissat_wf_reify)
      (fns_wf_cons (by kissat_wf_reify) fns_wf_nil))

theorem fns_wf : ∀ f ∈ fns, f.Wf :=
  fns_wf_cons (searchOwn_fns_wf _ (.head _))
    (fns_wf_cons (Kissat.Src.Search.fns_wf Kissat.Src.Search.kissat_simplify (.tail _ (.head _)))
      (fns_wf_cons (by kissat_wf_reify)
        (fns_wf_cons (searchOwn_fns_wf _ (.tail _ (.head _)))
          (fns_wf_cons (searchOwn_fns_wf _ (.tail _ (.tail _ (.head _)))) fns_wf_nil))))

end

end LeanQbe.T.Examples.Vibesat.Src.Search
