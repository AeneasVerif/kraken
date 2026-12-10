/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.C0Extern
public import LeanQbe.T.LeanLCNF.LcnfC0Full
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
public import LeanQbe.T.LeanLCNF.Runtime.SoftFloat.Cert
public import LeanQbe.T.Std.BigNum.Src.BigInt
public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Verified `Std.BigNum` `BigRat` Bridge for `LeanLCNF` (`Runtime/BigRatBridge.lean`)

Strictly additive verified bridge connecting `LeanQbe.T.Std.BigNum` (`BigInt`, `BigRat`, `QDelta`)
into `LeanLCNF` on top of `rtC0FullMod` (`38/38` `Lower.rtCalls`, `0` externs):

1. **`bigRatC0Externs` (`24` `C0Extern` descriptors)**: exposes `bi_*`, `br_*`, and `qd_*` entry
   points (`passRt := false`, `≤ 4` SysV/AAPCS64 args) with kernel-checked ABI parity against
   both `bigNumMod` and `rtC0FullWithBigRatMod`.
2. **Zero-duplication module composition (`rtC0FullWithBigRatMod`, `143` functions)**:
   reuses the `8` `LcnfC0BigNum` unsigned limb primitives (`bn_trim`, `bn_copy`, `bn_zero`,
   `bn_cmp_fixed`, `bn_cmp`, `bn_add`, `bn_add_one`, `bn_sub`) already inside `rtC0CoreMod` and
   appends only the `36` additional `Std.BigNum` functions (`biLimbOps_fns ++ biCore_fns ++
   brCore_fns`) alongside `rtC0FullMod` (`80 + 27 + 36 = 143` functions, `0` externs,
   `exits = ["lcnf_panic"]`).
3. **Closed `ModuleOk` & Lean `Rat` corollaries (`<= std3`)**:
   - `bigRatDelta_cert`, `rtC0FullWithBigRat_cert`, `rtC0FullWithBigRatMod_moduleOk`
   - `rtC0FullWithBigRat_br_{add,mul,floor}_atRat_sound` linking `br_*` directly to Lean core `Rat`
     inside `rtC0FullWithBigRatEnv`
   - Concrete `Mem 64` combined `BigRat` + `SoftFloat` non-vacuity witness
     (`nv_bigRatBridge_nonvacuous`, `XPost := False`) and `#assert_std3` guards.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.BigRatBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
open LeanQbe.T.LeanLCNF.Runtime.SoftFloat
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs

/-! ## 1. `C0Extern` Descriptors for `Std.BigNum` (`BigInt` / `BigRat` / `QDelta`) -/

/-- Pure C0 `Std.BigNum` `BigInt` / `BigRat` / `QDelta` entry points exposed as `C0Extern`
descriptors for `LeanLCNF` (`passRt := false`, `≤ 4` arguments). -/
@[expose] public def bigRatC0Externs : List C0Extern :=
  [ { leanName := "LeanQbe.T.LeanLCNF.BigRat.poolInit"
      c0Sym := "bi_pool_init"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biIsNeg"
      c0Sym := "bi_is_neg"
      params := [.usize, .usize]
      borrows := [false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biFromI64"
      c0Sym := "bi_from_i64"
      params := [.usize, .uint64]
      borrows := [false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biCmp"
      c0Sym := "bi_cmp"
      params := [.usize, .usize, .usize]
      borrows := [false, false, false]
      retTy := .uint64
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biNeg"
      c0Sym := "bi_neg"
      params := [.usize, .usize]
      borrows := [false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biAdd"
      c0Sym := "bi_add"
      params := [.usize, .usize, .usize]
      borrows := [false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biSub"
      c0Sym := "bi_sub"
      params := [.usize, .usize, .usize]
      borrows := [false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biMul"
      c0Sym := "bi_mul"
      params := [.usize, .usize, .usize]
      borrows := [false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biDivMod"
      c0Sym := "bi_divmod"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.biGcd"
      c0Sym := "bi_gcd"
      params := [.usize, .usize, .usize]
      borrows := [false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.normalize"
      c0Sym := "br_normalize"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.fromI64"
      c0Sym := "br_from_i64"
      params := [.usize, .usize, .uint64]
      borrows := [false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.fromI64Pair"
      c0Sym := "br_from_i64_pair"
      params := [.usize, .usize, .uint64, .uint64]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.add"
      c0Sym := "br_add"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.sub"
      c0Sym := "br_sub"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.mul"
      c0Sym := "br_mul"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.div"
      c0Sym := "br_div"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.cmp"
      c0Sym := "br_cmp"
      params := [.usize, .usize, .usize]
      borrows := [false, false, false]
      retTy := .uint64
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.floor"
      c0Sym := "br_floor"
      params := [.usize, .usize]
      borrows := [false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.qdAdd"
      c0Sym := "qd_add"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.qdSub"
      c0Sym := "qd_sub"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.qdCmp"
      c0Sym := "qd_cmp"
      params := [.usize, .usize, .usize]
      borrows := [false, false, false]
      retTy := .uint64
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.qdMulRat"
      c0Sym := "qd_mul_rat"
      params := [.usize, .usize, .usize, .usize]
      borrows := [false, false, false, false]
      retTy := .usize
      passRt := false }
  , { leanName := "LeanQbe.T.LeanLCNF.BigRat.qdFloor"
      c0Sym := "qd_floor"
      params := [.usize, .usize]
      borrows := [false, false]
      retTy := .usize
      passRt := false } ]

/-! ## 2. Unified `rtC0FullWithBigRatMod` (`143` fns: `80` Core + `27` SoftFloat + `36` BigRat) -/

/-- The `8` shared unsigned limb primitive rows from `LcnfC0BigNum` (`bn_trim`..`bn_sub`). -/
@[expose] public def sharedBnSpecs : List SpecEntry :=
  limbPrimSpecs.take 8

/-- The `36` `Std.BigNum` functions not already present in `rtC0CoreMod`:
`6` `bi_bn_*` + `16` `bi_*` + `14` `br_*`/`qd_*`. -/
@[expose] public def bigRatDeltaFns : List Fn :=
  biLimbOps_fns ++ biCore_fns ++ brCore_fns

/-- The `36` specification rows aligned 1-to-1 with `bigRatDeltaFns`. -/
@[expose] public def bigRatDeltaSpecs : List SpecEntry :=
  limbPrimSpecs.drop 8 ++ biCoreSpecs ++ brCoreSpecs

/-- All `143` verified pure-C0 runtime + SoftFloat + `BigRat`/`QDelta` functions. -/
@[expose] public def rtC0FullWithBigRatFns : List Fn :=
  rtC0FullFns ++ bigRatDeltaFns

/-- Closed unified `LeanLCNF` runtime + IEEE-754 SoftFloat + `Std.BigNum` `BigRat`/`QDelta`
module (`143` functions, `0` externs, `exits = ["lcnf_panic"]`, `38/38` `Lower.rtCalls`). -/
@[expose] public def rtC0FullWithBigRatMod : Module :=
  { fns := rtC0FullWithBigRatFns, externs := [], exits := rtC0CoreMod.exits }

/-- Link lowered `LeanLCNF` program functions (`tfs`) with the unified runtime + SoftFloat +
`BigRat` module (`0` externs). -/
@[expose] public def linkLcnfWithRtC0FullBigRat (tfs : List Frontend.C0.TFlatFn) : Module :=
  { fns := rtC0FullWithBigRatFns ++ Frontend.C0.tflatFnsToFns tfs
    externs := []
    exits := rtExitSyms }

/-- Canonical `143`-row specification table for `rtC0FullWithBigRatMod`. -/
@[expose] public def rtC0FullWithBigRatSpecs : List SpecEntry :=
  rtC0FullSpecs ++ bigRatDeltaSpecs

/-- Canonical `143`-row specification environment for `rtC0FullWithBigRatMod`. -/
@[expose] public def rtC0FullWithBigRatEnv : Env :=
  Env.ofTable rtC0FullWithBigRatSpecs

/-! ## 3. Structural, `SegCert`, `ModuleOk` & Lean `Rat` Soundness Proofs (`<= std3`) -/

private theorem tableImpl_drop_prefix {Γ : Env} :
    ∀ {f₁ f₂ : List Fn} {r₁ r₂ : List SpecEntry},
      f₁.length = r₁.length →
      TableImpl Γ (f₁ ++ f₂) (r₁ ++ r₂) →
      TableImpl Γ f₂ r₂
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, hlen, h =>
    tableImpl_drop_prefix (by simpa using hlen) h.2

private theorem allFns_drop_prefix {P : Fn → Prop} :
    ∀ {f₁ f₂ : List Fn}, AllFns P (f₁ ++ f₂) → AllFns P f₂
  | [], _, h => h
  | _ :: _, _, h => allFns_drop_prefix h.2

private theorem sat_sharedBnSpecs_of_core {Γ : Env} (hCore : Γ.Sat rtC0CoreSpecEntries) :
    Γ.Sat sharedBnSpecs := by
  have hBn : Γ.Sat Runtime.Spec.BigNum.specs := hCore.left.left.right
  intro e he
  simp only [sharedBnSpecs, limbPrimSpecs, List.take, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_trim
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_copy
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_zero
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_cmp_fixed
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_cmp
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_add
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_add_one
  · exact hBn _ Runtime.Spec.BigNum.mem_bn_sub

public theorem bigRatC0Externs_check_bigNum :
    checkC0Externs bigRatC0Externs (some bigNumMod) = true := by
  decide

public theorem bigRatC0Externs_check_full :
    checkC0Externs bigRatC0Externs (some rtC0FullWithBigRatMod) = true := by
  have hDelta :
      checkC0Externs bigRatC0Externs (some ⟨bigRatDeltaFns, [], [], []⟩) = true := by
    decide
  simp only [checkC0Externs, Bool.and_eq_true, List.all_eq_true] at hDelta ⊢
  refine ⟨hDelta.1, fun e he => ?_⟩
  have hmem := hDelta.2 e he
  simp only [rtC0FullWithBigRatMod, rtC0FullWithBigRatFns, List.any_append, hmem, Bool.or_true]

public theorem rtC0FullWithBigRatFns_length : rtC0FullWithBigRatFns.length = 143 := by
  have hDelta : bigRatDeltaFns.length = 36 := by decide
  simp only [rtC0FullWithBigRatFns, List.length_append, rtC0FullFns_length, hDelta]

public theorem rtC0FullWithBigRatMod_checkAcyclic :
    rtC0FullWithBigRatMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem bigRatDelta_allFns_wf : AllFns Fn.Wf bigRatDeltaFns := by
  have hMod : bigNumMod.fns =
      ([bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp, bn_add, bn_add_one, bn_sub] ++
        bigRatDeltaFns) := by
    simp only [bigNumMod, biLimbPrims, bigRatDeltaFns, List.append_assoc]
  exact allFns_drop_prefix (hMod ▸ bigNumMod_allFns_wf)

public theorem rtC0FullWithBigRatMod_allFns_wf :
    AllFns Fn.Wf rtC0FullWithBigRatMod.fns :=
  AllFns.append rtC0FullMod_allFns_wf bigRatDelta_allFns_wf

public theorem bigRatDeltaSpecs_sigs :
    bigRatDeltaSpecs.map SpecEntry.sig = bigRatDeltaFns.map Fn.sig := by
  decide

public theorem rtC0FullWithBigRatSpecs_sigs :
    rtC0FullWithBigRatSpecs.map SpecEntry.sig = rtC0FullWithBigRatMod.fns.map Fn.sig := by
  simp only [rtC0FullWithBigRatSpecs, rtC0FullWithBigRatMod, rtC0FullWithBigRatFns,
    List.map_append, rtC0FullSpecs_sigs, bigRatDeltaSpecs_sigs, rtC0FullMod]

public theorem rtC0FullWithBigRatSpecs_nodup :
    (rtC0FullWithBigRatSpecs.map SpecEntry.name).Nodup :=
  nodup_of_checkAcyclic rtC0FullWithBigRatMod_checkAcyclic
    (names_eq_of_sigs_eq rtC0FullWithBigRatSpecs_sigs)

public theorem rtC0FullWithBigRatEnv_sat :
    rtC0FullWithBigRatEnv.Sat rtC0FullWithBigRatSpecs :=
  Env.Sat.ofTable_self rtC0FullWithBigRatSpecs_nodup

/-- `Γ`-parametric segment certificate for the `36` delta `Std.BigNum` (`BigInt`/`BigRat`/
`QDelta`) functions, consuming only the `8` shared `LcnfC0BigNum` limb specs from `rtC0CoreMod`. -/
public theorem bigRatDelta_cert : SegCert sharedBnSpecs bigRatDeltaFns bigRatDeltaSpecs := by
  intro Γ hShared hDelta
  have hBigNum : Γ.Sat bigNumSpecs := by
    have hEq : bigNumSpecs = sharedBnSpecs ++ bigRatDeltaSpecs := by
      simp only [bigNumSpecs, sharedBnSpecs, bigRatDeltaSpecs, limbPrimSpecs, List.take, List.drop,
        List.cons_append, List.nil_append]
    rw [hEq]
    exact Env.Sat.append hShared hDelta
  have hAll := bigNumSegCert Γ (Env.Sat.nil Γ) hBigNum
  have hFnsEq : bigNumMod.fns =
      ([bn_trim, bn_copy, bn_zero, bn_cmp_fixed, bn_cmp, bn_add, bn_add_one, bn_sub] ++
        bigRatDeltaFns) := by
    simp only [bigNumMod, biLimbPrims, bigRatDeltaFns, List.append_assoc]
  have hSpecsEq : bigNumSpecs = sharedBnSpecs ++ bigRatDeltaSpecs := by
    simp only [bigNumSpecs, sharedBnSpecs, bigRatDeltaSpecs, limbPrimSpecs, List.take, List.drop,
      List.cons_append, List.nil_append]
  rw [hFnsEq, hSpecsEq] at hAll
  exact tableImpl_drop_prefix rfl hAll

/-- `Γ`-parametric segment certificate for all `143` functions of `rtC0FullWithBigRatMod`. -/
public theorem rtC0FullWithBigRat_cert :
    SegCert [] rtC0FullWithBigRatMod.fns rtC0FullWithBigRatSpecs := by
  intro Γ _ hSat
  have tFull := rtC0Full_cert Γ (Env.Sat.nil Γ) hSat.left
  have hShared := sat_sharedBnSpecs_of_core hSat.left.left
  have tBr := bigRatDelta_cert Γ hShared hSat.right
  simpa only [rtC0FullWithBigRatMod, rtC0FullWithBigRatFns, rtC0FullWithBigRatSpecs, rtC0FullMod]
    using TableImpl.append_sigs tFull rtC0FullSpecs_sigs tBr

/-- Closed whole-module soundness certificate (`143` functions, `0` externs, `38/38` `rtCalls`,
`24` verified `BigInt`/`BigRat`/`QDelta` `C0Extern`s, `<= std3`). -/
public theorem rtC0FullWithBigRatMod_moduleOk :
    ModuleOk rtC0FullWithBigRatEnv rtC0FullWithBigRatMod :=
  ModuleOk.ofCanonicalSigs rtC0FullWithBigRatMod_checkAcyclic rtC0FullWithBigRatMod_allFns_wf
    rtC0FullWithBigRatSpecs_sigs (fun Γ hOwn => rtC0FullWithBigRat_cert Γ (Env.Sat.nil Γ) hOwn)

public theorem rtC0FullWithBigRatMod_fn_sound {fn : Fn} (hfn : fn ∈ rtC0FullWithBigRatMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : rtC0FullWithBigRatEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp rtC0FullWithBigRatEnv fn.body xs m Q X :=
  Env.ofTable_sound
    (Module.fns_namesNodup_of_checkAcyclic rtC0FullWithBigRatMod_checkAcyclic)
    (rtC0FullWithBigRat_cert rtC0FullWithBigRatEnv (Env.Sat.nil _) rtC0FullWithBigRatEnv_sat)
    fn hfn xs m Q X hspec

public theorem rtC0FullWithBigRatMod_rtCalls_all_38 :
    ∀ entry ∈ rtCalls, entry ∈ rtC0FullWithBigRatMod.fns.map Fn.sig := by
  intro entry hmem
  have hFull := rtC0FullMod_rtCalls_all_38.2.2.2 entry hmem
  simp only [rtC0FullWithBigRatMod, rtC0FullWithBigRatFns, List.map_append, List.mem_append]
  exact Or.inl hFull

/-! ## 4. Lean Core `Rat` (`BigRat.AtRat`) Corollaries Inside `rtC0FullWithBigRatEnv` -/

private theorem sat_bigNumSpecs_full : rtC0FullWithBigRatEnv.Sat bigNumSpecs := by
  have hShared := sat_sharedBnSpecs_of_core rtC0FullWithBigRatEnv_sat.left.left
  have hDelta := rtC0FullWithBigRatEnv_sat.right
  have hEq : bigNumSpecs = sharedBnSpecs ++ bigRatDeltaSpecs := by
    simp only [bigNumSpecs, sharedBnSpecs, bigRatDeltaSpecs, limbPrimSpecs, List.take, List.drop,
      List.cons_append, List.nil_append]
  rw [hEq]
  exact Env.Sat.append hShared hDelta

public theorem rtC0FullWithBigRat_br_add_atRat_sound
    {pool out a b : BitVec 64} {st : PoolState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hsLim : max (BigRat.ofRat qa).size (BigRat.ofRat qb).size ≤ brSizeLimit)
    (hfree : 20 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 18 ≤ st.freeLimbs)
    (hscr : 12 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 7 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
      BigRat.AtRat st b qb ⋆ R) m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 20 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 18 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qb) ⋆
       BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    Func.wp rtC0FullWithBigRatEnv br_add.body (pool, out, a, b, ()) m Q X := by
  refine rtC0FullWithBigRatMod_fn_sound
    (fn := br_add)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 3) rfl)))
    (has_br_add sat_bigNumSpecs_full _ _ _ _
      ⟨st, BigRat.ofRat qa, BigRat.ofRat qb, R, hwf, hsLim, hfree, hscr, hm, ?_⟩)
  intro st' m' hwf' hExt' hlen' hm'
  have hsum : (BigRat.ofRat qa).add (BigRat.ofRat qb) = BigRat.ofRat (qa + qb) := by
    have h1 := BigRat.toRat_add (BigRat.ofRat qa) (BigRat.ofRat qb)
    rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
    have h2 := congrArg BigRat.ofRat h1
    simpa [BigRat.ofRat_toRat] using h2
  rw [hsum] at hm'
  exact hQ st' m' hwf' hExt' hlen' hm'

public theorem rtC0FullWithBigRat_br_mul_atRat_sound
    {pool out a b : BitVec 64} {st : PoolState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hsLim : max (BigRat.ofRat qa).size (BigRat.ofRat qb).size ≤ brSizeLimit)
    (hfree : 16 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 12 ≤ st.freeLimbs)
    (hscr : 12 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 7 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
      BigRat.AtRat st b qb ⋆ R) m)
    (hQ : ∀ st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 16 * max (BigRat.ofRat qa).size (BigRat.ofRat qb).size + 12 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qb) ⋆
       BigRat.AtRat st' a qa ⋆ BigRat.AtRat st' b qb ⋆ R) m' → Q (1#64, ()) m') :
    Func.wp rtC0FullWithBigRatEnv br_mul.body (pool, out, a, b, ()) m Q X := by
  refine rtC0FullWithBigRatMod_fn_sound
    (fn := br_mul)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl)))
    (has_br_mul sat_bigNumSpecs_full _ _ _ _
      ⟨st, BigRat.ofRat qa, BigRat.ofRat qb, R, hwf, hsLim, hfree, hscr, hm, ?_⟩)
  intro st' m' hwf' hExt' hlen' hm'
  have hprod : (BigRat.ofRat qa).mul (BigRat.ofRat qb) = BigRat.ofRat (qa * qb) := by
    have h1 := BigRat.toRat_mul (BigRat.ofRat qa) (BigRat.ofRat qb)
    rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
    have h2 := congrArg BigRat.ofRat h1
    simpa [BigRat.ofRat_toRat] using h2
  rw [hprod] at hm'
  exact hQ st' m' hwf' hExt' hlen' hm'

public theorem rtC0FullWithBigRat_br_floor_atRat_sound
    {pool a : BitVec 64} {st : PoolState} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf)
    (hsLim : (BigRat.ofRat qa).size ≤ brSizeLimit)
    (hfree : 2 * (BigRat.ofRat qa).size + 2 ≤ st.freeLimbs)
    (hscr : 6 * (BigRat.ofRat qa).size + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st a qa ⋆ R) m)
    (hQ : ∀ res st' m', st'.Wf → st.Extends st' →
      st'.len ≤ st.len + 2 * (BigRat.ofRat qa).size + 2 →
      res ≠ 0#64 → BigInt.Denotes st' res qa.floor →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' a qa ⋆ R) m' → Q (res, ()) m') :
    Func.wp rtC0FullWithBigRatEnv br_floor.body (pool, a, ()) m Q X := by
  refine rtC0FullWithBigRatMod_fn_sound
    (fn := br_floor)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 8) rfl)))
    (has_br_floor sat_bigNumSpecs_full _ _ _ _
      ⟨st, BigRat.ofRat qa, R, hwf, hsLim, hfree, hscr, hm, ?_⟩)
  intro res st' m' hwf' hExt' hlen' hne hden hm'
  have hfl : (BigRat.ofRat qa).floor = qa.floor := by
    rw [BigRat.toRat_floor, BigRat.toRat_ofRat]
  rw [hfl] at hden
  exact hQ res st' m' hwf' hExt' hlen' hne hden hm'

/-! ## 5. Concrete `Mem 64` Combined `BigRat` + `SoftFloat` Non-Vacuity Witness -/

/-- Non-vacuity witness inside the unified `rtC0FullWithBigRatEnv` (`XPost := False`):
initializes a `BiPool` on a concrete 80-byte `Mem 64`, writes `BigRat = 42` via `br_from_i64`,
and executes `lcnf_float_bin` (`1.5 * 2.0 = 3.0`) on the resulting state without disturbing heap
memory. -/
public theorem nv_bigRatBridge_nonvacuous :
    let pool : BitVec 64 := 0x1000#64
    let buf : BitVec 64 := pool + 40#64
    let out : BitVec 64 := pool + 64#64
    let m0 : Mem 64 := (List.replicate 80 (0 : UInt8)).At pool
    Func.wp rtC0FullWithBigRatEnv bi_pool_init.body (pool, buf, 3#64, 1#64, ()) m0
      (fun r m1 => r = (1#64, ()) ∧
        ∃ st, st.Wf ∧ 2 ≤ st.freeLimbs ∧ (BiPool.At pool st ⋆ BigRat.Slot out) m1 ∧
        Func.wp rtC0FullWithBigRatEnv br_from_i64.body (pool, out, 42#64, ()) m1
          (fun r2 m2 => r2 = (1#64, ()) ∧
            ∃ st', st'.Wf ∧ (BiPool.At pool st' ⋆ BigRat.AtRat st' out (42 : Rat)) m2 ∧
            Func.wp rtC0FullWithBigRatEnv lcnf_float_bin.body
              (0#64, 2#64, 0x3FF8000000000000#64, 0x4000000000000000#64, ()) m2
              (fun r3 m3 => r3 = (0x4008000000000000#64, ()) ∧
                (BiPool.At pool st' ⋆ BigRat.AtRat st' out (42 : Rat)) m3)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  dsimp only
  let pool : BitVec 64 := 0x1000#64
  let buf : BitVec 64 := pool + 40#64
  let out : BitVec 64 := pool + 64#64
  let m0 : Mem 64 := (List.replicate 80 (0 : UInt8)).At pool
  have hreg : region pool (8 * 10) m0 := ⟨List.replicate 80 (0 : UInt8), by decide, rfl⟩
  obtain ⟨xs, hxsL, harr⟩ := region_to_array64 10 (by decide) hreg
  have h5 : (xs.take 5).length = 5 := List.length_take_of_le (by omega)
  have h3 : ((xs.drop 5).take 3).length = 3 := by simp [List.length_take, List.length_drop, hxsL]
  have h2 : (xs.drop 8).length = 2 := by simp [List.length_drop, hxsL]
  have hsp : xs = xs.take 5 ++ (xs.drop 5).take 3 ++ xs.drop 8 := by
    rw [List.append_assoc, show xs.drop 8 = (xs.drop 5).drop 3 by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  rw [hsp, array64_append, array64_append, h5,
    show (xs.take 5 ++ (xs.drop 5).take 3).length = 8 by simp [h5, h3]] at harr
  rcases hhdr : xs.take 5 with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | _⟩⟩⟩⟩⟩ <;>
    simp [hhdr] at h5
  rcases hout : xs.drop 8 with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp [hout] at h2
  rw [hhdr, hout] at harr
  have hslot : ∀ m', array64 (pool + BitVec.ofNat 64 (8 * 8)) [w0, w1] m' →
      BigRat.Slot out m' := by
    intro m' h
    simp only [array64, sep_emp] at h
    have h8 : pool + BitVec.ofNat 64 (8 * 8) = out := by decide
    have h8b : out + 8 = out + 8#64 := rfl
    rw [h8, h8b] at h
    exact ⟨w0, w1, h⟩
  have hm0' : (cell64 pool p0 ⋆ cell64 (pool + 8#64) p1 ⋆ cell64 (pool + 16#64) p2 ⋆
      cell64 (pool + 24#64) p3 ⋆ cell64 (pool + 32#64) p4 ⋆
      array64 buf ((xs.drop 5).take 3) ⋆ BigRat.Slot out) m0 := by
    have h1 := sep_mono_r hslot harr
    simp only [array64, sep_emp] at h1
    have hbuf : pool + BitVec.ofNat 64 (8 * 5) = buf := by decide
    have ha1 : pool + 8 = pool + 8#64 := rfl
    have ha2 : pool + 8#64 + 8 = pool + 16#64 := by decide
    have ha3 : pool + 16#64 + 8 = pool + 24#64 := by decide
    have ha4 : pool + 24#64 + 8 = pool + 32#64 := by decide
    rw [hbuf, ha1, ha2, ha3, ha4] at h1
    simpa [sep_assoc] using h1
  refine rtC0FullWithBigRatMod_fn_sound
    (fn := bi_pool_init)
    (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 0) rfl))))
    (has_bi_pool_init (sat_biSpecs_of_bigNumSpecs sat_bigNumSpecs_full) _ _ _ _
      ⟨p0, p1, p2, p3, p4, (xs.drop 5).take 3, BigRat.Slot out,
        by rw [h3]; rfl, by rw [h3]; decide, hm0',
        fun hgt => absurd hgt (by decide), fun _ m1 hwf1 hm1 => ?_⟩)
  let st1 : PoolState :=
    PoolState.mk buf 0 (((xs.drop 5).take 3).take (3 - 1))
      (buf + BitVec.ofNat 64 (8 * (3 - 1))) (((xs.drop 5).take 3).drop (3 - 1))
  have hfree1 : 2 ≤ st1.freeLimbs := by
    dsimp only [st1]; unfold PoolState.freeLimbs; simp [h3]
  refine ⟨rfl, st1, hwf1, hfree1, hm1, ?_⟩
  refine rtC0FullWithBigRatMod_fn_sound
    (fn := br_from_i64)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 1) rfl)))
    (has_br_from_i64 sat_bigNumSpecs_full _ _ _ _ ⟨st1, emp, hwf1, hfree1, by rwa [sep_emp], ?_⟩)
  intro st' m2 hwf2 _ _ hm2
  rw [sep_emp] at hm2
  have h42 : BigRat.ofInt (42#64 : BitVec 64).toInt = BigRat.ofRat (42 : Rat) := rfl
  rw [h42] at hm2
  refine ⟨rfl, st', hwf2, hm2, ?_⟩
  have hSfSat : rtC0FullWithBigRatEnv.Sat softFloatSpecs := rtC0FullWithBigRatEnv_sat.left.right
  refine rtC0FullWithBigRatMod_fn_sound
    (fn := lcnf_float_bin)
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? (i := 24) rfl)))
    (has_lcnf_float_bin hSfSat _ _ _ _ ?_)
  exact ⟨Prod.ext (by decide) rfl, hm2⟩

/-! ## 6. `<= std3` Axiom Hygiene Guards -/

#assert_std3 bigRatDelta_cert
#assert_std3 rtC0FullWithBigRat_cert
#assert_std3 rtC0FullWithBigRatMod_moduleOk
#assert_std3 rtC0FullWithBigRatMod_rtCalls_all_38
#assert_std3 rtC0FullWithBigRat_br_add_atRat_sound
#assert_std3 rtC0FullWithBigRat_br_mul_atRat_sound
#assert_std3 rtC0FullWithBigRat_br_floor_atRat_sound
#assert_std3 nv_bigRatBridge_nonvacuous

end LeanQbe.T.LeanLCNF.Runtime.BigRatBridge
