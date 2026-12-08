/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Arisca.Src.Module
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
import LeanQbe.T.Examples.Bitblast.Src.Header
import LeanQbe.T.Examples.Bitblast.Src.HeaderElab
import LeanQbe.T.Examples.Arisca.Src.Header
meta import LeanQbe.T.Examples.Bitblast.Src.Split
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.Arisca.WasmFull.Module
meta import LeanQbe.T.Examples.Bitblast.Src.Header
meta import LeanQbe.T.Examples.Arisca.Src.Header

/-!
# Bitblast + Bundled WasmFull ARiSCA Front Door (`Bitblast/Src/ArtSolver.lean`)

Provides the certificate-opaque 4-function C0 front door connecting `Bitblast/Src/Split`
(`bbCoreFns`: `bv_validate`, `bv_init_workspace`, `bv_eval_program`) directly to the verified
bundled WasmFull ARiSCA checker `arisca_full_solve_and_check_aig`:
- `bv_check_miter_root(prog_ptr) -> bool`: verifies root is `BNot (Eq lhs rhs)` with
  `1 <= ew <= 128`.
- `bv_eval_miter_with_retry(prog_ptr, work_base, max_bb_avail) -> u64`: bitblasts `BVP1` into
  `[work_base, work_base + used_bb)` via 8 MiB doubling retry.
- `bv_fill_miter_olit(olit, lits, lhs_off, rhs_off, ew)`: copies `outA[0..ew) ++ outB[0..ew)`
  into contiguous `u32 olit[2 * ew]`.
- `bv_solve_bytes_arisca(prog_ptr, prog_len, vm_ctx, fuel, work_ptr, work_cap) -> u64`:
  validates `BVP1`, checks miter root, bitblasts into `[work_base, work_base + used_bb)`, exits
  early with `20ULL` if `slice_off[root] == 0u`, otherwise populates `ArAigDesc` + `olit` and
  delegates to `arisca_full_solve_and_check_aig(desc_ptr, 2ULL, vm_ctx, fuel, ar_work, ar_avail)`.

Combines cleanly into `baHostMod` (`114` fns = `47` WasmFull + `63` Core + `4` ArtSolver) with
`externs := [wasmGuestExtern]`, plus `baNativeHostMod` (`115` fns). Strictly data-pure
(`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Src.ArtSolver

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.WasmFull

@[expose] public section

bitblast_c0! (postlude := false) art_solver "
#include \"bitblast_internal.h\"
#include \"arisca_internal.h\"
#include \"arisca_full.h\"

#define BV_ART_BB_INIT_BYTES 8388608ULL

extern u32 bv_read_u32(u64 prog_ptr, u64 idx);
extern bool bv_validate(u64 prog_ptr, u64 prog_len);
extern bool bv_init_workspace(BVHdr *h, u64 work_base, u64 avail, u64 prog_ptr);
extern bool bv_eval_program(BVHdr *h);
extern u64 arisca_full_solve_and_check_aig(u64 desc_ptr, u64 spec, u64 vm_ctx,
                                           u64 fuel, u64 work_ptr, u64 work_len);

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

void bv_fill_miter_olit(u32 *olit, const u32 *lits, u32 lhs_off, u32 rhs_off, u32 ew) {
  u32 j = 0u;
  while (j < ew) {
    olit[j] = lits[lhs_off + j];
    olit[ew + j] = lits[rhs_off + j];
    j = j + 1u;
  }
}

u64 bv_solve_bytes_arisca(u64 prog_ptr, u64 prog_len, u64 vm_ctx,
                          u64 fuel, u64 work_ptr, u64 work_cap) {
  if (prog_ptr == 0ULL || vm_ctx == 0ULL || work_ptr == 0ULL) { return AR_REJECT; }
  if (prog_len > 0xFFFFFFFFFFFFFFFFULL - prog_ptr) { return AR_REJECT; }
  if (work_cap > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return AR_REJECT; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + BV_HDR_BYTES) { return AR_REJECT; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  if (!bv_validate(prog_ptr, prog_len)) { return AR_REJECT; }
  if (!bv_check_miter_root(prog_ptr)) { return AR_REJECT; }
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
  if ((u64)h->aig_len < (u64)I + 1ULL) { return AR_REJECT; }
  u32 A = h->aig_len - (I + 1u);
  if ((u64)I + (u64)A > 0x3FFFFFF0ULL) { return AR_REJECT; }
  u64 bb_aligned = (used_bb + 7ULL) & ~7ULL;
  u64 olit_bytes = 8ULL * (u64)ew;
  u64 desc_plus_olit = sizeof(ArAigDesc) + olit_bytes;
  if (bb_aligned > avail || avail - bb_aligned < desc_plus_olit) {
    return AR_REJECT;
  }
  u64 desc_ptr = work_base + bb_aligned;
  u64 olit_ptr = desc_ptr + sizeof(ArAigDesc);
  u64 ar_work = desc_ptr + desc_plus_olit;
  u64 ar_avail = avail - bb_aligned - desc_plus_olit;
  u32 *lits = (u32 *)h->lits_ptr;
  u32 lhs_off = slice_off[lhs_node];
  u32 rhs_off = slice_off[rhs_node];
  bv_fill_miter_olit((u32 *)olit_ptr, (const u32 *)lits, lhs_off, rhs_off, ew);
  ArAigDesc *desc = (ArAigDesc *)desc_ptr;
  desc->aig = (u64 *)h->aig_ptr;
  desc->olit = (u32 *)olit_ptr;
  desc->M = I + A;
  desc->I = I;
  desc->A = A;
  desc->O = 2u * ew;
  return arisca_full_solve_and_check_aig(desc_ptr, 2ULL, vm_ctx, fuel, ar_work, ar_avail);
}
"

/-- Ordered live functions of the bundled ARiSCA front door (`4` fns). -/
def artSolverFns : List Fn := art_solver_fns

/-- Top-level C0 entry function `bv_solve_bytes_arisca` (`[i64 × 6] → [i64]`). -/
def bvSolveBytesAriscaFn : Fn := bv_solve_bytes_arisca

/-- Extern signatures required by `artSolverFns` from `bbCoreFns` and `hostAriscaFullMod`. -/
def bvAriscaExterns : List Extern :=
  [ ⟨"bv_read_u32", [i64, i64], [i32]⟩
  , ⟨"bv_validate", [i64, i64], [.bool]⟩
  , ⟨"bv_init_workspace", [i64, i64, i64, i64], [.bool]⟩
  , ⟨"bv_eval_program", [i64], [.bool]⟩
  , ⟨"arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]⟩ ]

/-- Front-door sub-module containing solely the `4` certificate-opaque bridge functions. -/
def bvAriscaModule : LeanQbe.T.Module :=
  { fns := artSolverFns, externs := bvAriscaExterns, exits := [] }

/-- Flat topological concatenation of `hostAriscaFullMod.fns` (`47`), `bbCoreFns` (`63`),
and `artSolverFns` (`4`, total `114` fns). -/
def baHostFns : List Fn :=
  hostAriscaFullMod.fns
  ++ Split.bbCoreFns
  ++ artSolverFns

/-- Unified bundled host `LeanQbe.T.Module` (`114` fns, `1` Wasm guest extern, `0` exits). -/
def baHostMod : LeanQbe.T.Module :=
  { fns := baHostFns
    externs := [wasmGuestExtern]
    exits := [] }

end

#guard artSolverFns.length == 4
#guard bvAriscaModule.fns.length == 4
#guard bvAriscaModule.checkAcyclic == true
#guard baHostMod.fns.length == 114
#guard (baHostMod.fns.map Fn.name).eraseDups.length == 114
#guard baHostMod.checkAcyclic == true
#guard baHostMod.exits.isEmpty
#guard baHostMod.externs == [wasmGuestExtern]
#guard baHostMod.fns.all (fun f => f.as.length <= 6)

public section

theorem bvSolveBytesAriscaFn_at_113 :
    baHostMod.fns[113]? = some bvSolveBytesAriscaFn := rfl

theorem bvSolveBytesAriscaFn_mem : bvSolveBytesAriscaFn ∈ baHostMod.fns :=
  List.mem_of_getElem? bvSolveBytesAriscaFn_at_113

theorem bvSolveBytesAriscaFn_name :
    bvSolveBytesAriscaFn.name = "bv_solve_bytes_arisca" := rfl

theorem bvSolveBytesAriscaFn_as :
    bvSolveBytesAriscaFn.as = [i64, i64, i64, i64, i64, i64] := rfl

theorem bvSolveBytesAriscaFn_rs : bvSolveBytesAriscaFn.rs = [i64] := rfl

theorem baHostMod_checkAcyclic : baHostMod.checkAcyclic = true := by
  bitblast_kernel_rfl

theorem bv_check_miter_root_wf : Func.Wf bv_check_miter_root_body := by bitblast_wf_reify
theorem bv_eval_miter_with_retry_wf : Func.Wf bv_eval_miter_with_retry_body := by
  bitblast_wf_reify
theorem bv_fill_miter_olit_wf : Func.Wf bv_fill_miter_olit_body := by bitblast_wf_reify
theorem bv_solve_bytes_arisca_wf : Func.Wf bv_solve_bytes_arisca_body := by bitblast_wf_reify

theorem artSolverFns_wf : ∀ f ∈ artSolverFns, f.Wf := by
  intro f hf
  simp only [artSolverFns, art_solver_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact bv_check_miter_root_wf
  · exact bv_eval_miter_with_retry_wf
  · exact bv_fill_miter_olit_wf
  · exact bv_solve_bytes_arisca_wf

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem baHostMod_wf : ∀ f ∈ baHostMod.fns, f.Wf := by
  have h := append_wf hostAriscaFullMod_wf Split.bbCoreModule_wf
  exact append_wf h artSolverFns_wf

end

/-! ## Closed-Native ABI Wrapper (`bv_solve_bytes_arisca_native` & `baNativeHostMod`)

Carves the 24-byte (`32`-byte reserved) `vm_ctx = { wmem_ptr, mem_len, wmem_cap }` out of the
aligned front of `[work_ptr, work_ptr + work_cap)`, computes tier `mem_len` & `fuel` from
`wmem_cap`, and delegates to `bv_solve_bytes_arisca`. Keeps `baHostMod` (`114` fns) intact while
exposing `baNativeHostMod` (`115` fns, `externs := [wasmGuestExtern]`) for `NativeProc`. -/

@[expose] public section

bitblast_c0! (postlude := false) art_solver_native "
#include \"bitblast_internal.h\"
#include \"arisca_internal.h\"
#include \"arisca_full.h\"

extern u64 bv_solve_bytes_arisca(u64 prog_ptr, u64 prog_len, u64 vm_ctx,
                                 u64 fuel, u64 work_ptr, u64 work_cap);

u64 bv_solve_bytes_arisca_native(u64 prog_ptr, u64 prog_len,
                                 u64 wmem_ptr, u64 wmem_cap,
                                 u64 work_ptr, u64 work_cap) {
  if (prog_ptr == 0ULL || wmem_ptr == 0ULL || work_ptr == 0ULL) { return AR_REJECT; }
  if (prog_len > 0xFFFFFFFFFFFFFFFFULL - prog_ptr) { return AR_REJECT; }
  if (wmem_cap > 0xFFFFFFFFFFFFFFFFULL - wmem_ptr) { return AR_REJECT; }
  if (work_cap > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return AR_REJECT; }
  if (wmem_cap < 0x120000ULL) { return 3ULL; }
  if (wmem_cap > 0xFFFF0000ULL) { return 3ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + 16384ULL) { return 3ULL; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_cap - pad;
  u64 mem_len = (wmem_cap >> 1) & 0xFFFFFFFFFFFF0000ULL;
  if (mem_len < 0x120000ULL) { mem_len = 0x120000ULL; }
  u64 fuel = 2000000000ULL;
  if (wmem_cap >= 536870912ULL) {
    fuel = 16000000000ULL;
  } else {
    if (wmem_cap >= 268435456ULL) {
      fuel = 4000000000ULL;
    }
  }
  u64 *ctx = (u64 *)work_base;
  ctx[0] = wmem_ptr;
  ctx[1] = mem_len;
  ctx[2] = wmem_cap;
  return bv_solve_bytes_arisca(prog_ptr, prog_len, work_base, fuel,
                               work_base + 32ULL, avail - 32ULL);
}
"

/-- Ordered live functions of the native host wrapper (`1` fn). -/
def artSolverNativeFns : List Fn := art_solver_native_fns

/-- Top-level C0 native-ABI wrapper function `bv_solve_bytes_arisca_native`
(`[i64 × 6] → [i64]`). -/
def bvSolveBytesAriscaNativeFn : Fn := bv_solve_bytes_arisca_native

/-- Extended bundled host function list (`baHostFns` `114` + `artSolverNativeFns` `1` = `115`). -/
def baNativeHostFns : List Fn :=
  baHostFns ++ artSolverNativeFns

/-- Extended bundled host `LeanQbe.T.Module` (`115` fns, `1` Wasm guest extern, `0` exits). -/
def baNativeHostMod : LeanQbe.T.Module :=
  { fns := baNativeHostFns
    externs := [wasmGuestExtern]
    exits := [] }

end

#guard artSolverNativeFns.length == 1
#guard baNativeHostMod.fns.length == 115
#guard (baNativeHostMod.fns.map Fn.name).eraseDups.length == 115
#guard baNativeHostMod.checkAcyclic == true
#guard baNativeHostMod.exits.isEmpty
#guard baNativeHostMod.externs == [wasmGuestExtern]
#guard baNativeHostMod.fns.all (fun f => f.as.length <= 6)

public section

theorem bvSolveBytesAriscaNativeFn_at_114 :
    baNativeHostMod.fns[114]? = some bvSolveBytesAriscaNativeFn := rfl

theorem bvSolveBytesAriscaNativeFn_mem : bvSolveBytesAriscaNativeFn ∈ baNativeHostMod.fns :=
  List.mem_of_getElem? bvSolveBytesAriscaNativeFn_at_114

theorem bvSolveBytesAriscaNativeFn_name :
    bvSolveBytesAriscaNativeFn.name = "bv_solve_bytes_arisca_native" := rfl

theorem bvSolveBytesAriscaNativeFn_as :
    bvSolveBytesAriscaNativeFn.as = [i64, i64, i64, i64, i64, i64] := rfl

theorem bvSolveBytesAriscaNativeFn_rs : bvSolveBytesAriscaNativeFn.rs = [i64] := rfl

theorem baNativeHostMod_checkAcyclic : baNativeHostMod.checkAcyclic = true := by
  bitblast_kernel_rfl

theorem bv_solve_bytes_arisca_native_wf : Func.Wf bv_solve_bytes_arisca_native_body := by
  bitblast_wf_reify

theorem artSolverNativeFns_wf : ∀ f ∈ artSolverNativeFns, f.Wf := by
  intro f hf
  simp only [artSolverNativeFns, art_solver_native_fns, List.mem_cons, List.not_mem_nil,
    or_false] at hf
  rcases hf with rfl
  exact bv_solve_bytes_arisca_native_wf

theorem baNativeHostMod_wf : ∀ f ∈ baNativeHostMod.fns, f.Wf :=
  append_wf baHostMod_wf artSolverNativeFns_wf

end

end LeanQbe.T.Examples.Bitblast.Src.ArtSolver
