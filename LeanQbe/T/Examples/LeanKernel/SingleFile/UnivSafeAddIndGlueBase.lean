/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeTc
public import LeanQbe.T.Examples.LeanKernel.Env.Std3CleanCacheWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Foundation for AddInd-StepSafe Glue & Proof-Gate Total Safety
(`SingleFile/UnivSafeAddIndGlueBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shared
foundation powering both:
- Bridge 1 (`SingleFile/UnivSafeAddIndGlueInd`): snapping `#64` (`UnivAddIndTotalSafe*`) into
  `#65`'s `SfTcCoreTotalSafe.hAddIndSafe`, and
- Bridge 2 (`SingleFile/UnivSafeAddIndGlueProofGate`): total memory-safe termination of
  `lk_sf_mode_v_check_proof` and `lk_sf_nb_check_proof` with pinned `werr0 := 0#32`.

Contents:
1. **`sfSafeMvTcInv`, Preservation & Arbitrary-`mvEnv` Sync + Inlined TC Alloc/Free**:
   - `sfSafeMvTcInv` (exact `SF-E5-ModeVSafe` invariant), bidirectional `sfSafeTcInv` conversion,
   - `sfSafeTc_syncCtxEnv_anyEnv_step` (handles `mvEnv = 0#64`, `mvEnv ≠ envRaw`, and matching
     `mvEnv = envRaw` with stale or fresh `envVer`),
   - `sfSafeTc_mallocInit_step` & `sfSafeTc_destFree_step` (inlined `c0_mheap_malloc(120)` +
     `lk_tc_init` and `lk_tc_destroy` + `c0_mheap_free` used in both proof gates).
2. **Reachability-Preserving `lkDecodeModel` Constructors (`LkDecodePreservesReach`)**:
   - `lkNatFromU64ReachSpec`, `lkLitMkNatReachSpec`, `lkExprMkLitReachSpec`, `lkExprMkAppReachSpec`,
     `lkCpp0MkNatLitExprReachSpec` and their compiled WP / `sfCanonΓL1` lifters.
3. **Zero-Alloc `lk_sc_fast_app_lit_eq` & `lk_env_const_proof_fastpath` Total Safety**:
   - `lkScFastAppLitEqRoSpec` + `lk_sc_fast_app_lit_eq_wp` (bounded 16-step read-only loop),
   - `SfExprEqualTotalSafe` + `sfExprEqualTotalSafe_of_heapTcWf` (`UnivTcCicUnifiedWpExprEq`),
   - `lkEnvConstProofFastpath_total_safe` over `lkDecodeModel.inv` + `sfSafeEnvInv`. -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsMpzBridge
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsDecl Env.ProofsUpstreamBase
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpBadHdr FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL1Clean FullWpL2Plain
open FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWpSpecs
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivTcCicRuntimeWpCore UnivTcCicUnifiedWpExprEq
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSafeAddIndGlueBase leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

private theorem list_sublist_of_filter_eq_gl {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys := h ▸ List.filter_sublist

private theorem exprMapMem_mono_gl {st st' : DecodeSt} {d : LkDecodeExprMapData} {a : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st a m) : d.mem st' a m := by
  unfold LkDecodeExprMapData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨hm.1, hm.2.1, hRaw _ _ _ hm.2.2.1, hm.2.2.2⟩

private theorem exprPsetMem_mono_gl {st st' : DecodeSt} {d : LkDecodeExprPsetData} {a : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st a m) : d.mem st' a m := by
  unfold LkDecodeExprPsetData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨hm.1, hm.2.1, hRaw _ _ _ hm.2.2.1, hm.2.2.2⟩

public section

/-! ## 1. `sfSafeMvTcInv`, Preservation & Arbitrary-`mvEnv` Sync + Inlined TC Alloc/Free -/

theorem envMem_mono_gl {st st' : DecodeSt} {d : LkDecodeEnvData} {envRaw : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st envRaw m) : d.mem st' envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases h0 : d.es = 0#64
  · rw [ite_eq_left h0] at hm ⊢; exact hm
  · rw [ite_eq_right h0] at hm ⊢
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ => rw [htk] at hm; exact ⟨hm.1, hRaw _ _ _ hm.2.1, hm.2.2⟩

theorem tcMem_mono_gl {st st' : DecodeSt} {d : LkDecodeTcStateData}
    {stRaw rt pool envRaw : BitVec 64}
    (hRaw : ∀ p sz tk, lkDecodeModel.rawLive st p sz tk → lkDecodeModel.rawLive st' p sz tk)
    {m : Mem 64} (hm : d.mem st stRaw rt pool envRaw m) : d.mem st' stRaw rt pool envRaw m := by
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h1 := sep_mono (fun _ => exprMapMem_mono_gl (d := d.c0) (a := stRaw + 40#64) hRaw)
    (by fperm hm)
  have h2 := sep_mono (fun _ => exprMapMem_mono_gl (d := d.c1) (a := stRaw + 64#64) hRaw)
    (by fperm h1)
  have h3 := sep_mono (fun _ => exprMapMem_mono_gl (d := d.c2) (a := stRaw + 88#64) hRaw)
    (by fperm h2)
  have h4 := sep_mono (fun _ => exprMapMem_mono_gl (d := d.c3) (a := stRaw + 112#64) hRaw)
    (by fperm h3)
  have h5 := sep_mono (fun _ => exprMapMem_mono_gl (d := d.c4) (a := stRaw + 136#64) hRaw)
    (by fperm h4)
  have h6 := sep_mono (fun _ => exprPsetMem_mono_gl (d := d.s0) (a := stRaw + 160#64) hRaw)
    (by fperm h5)
  have h7 := sep_mono (fun _ => exprPsetMem_mono_gl (d := d.s1) (a := stRaw + 184#64) hRaw)
    (by fperm h6)
  fperm h7

theorem lkDecodeEnvData_mem_base_gl {d : LkDecodeEnvData} {st : DecodeSt}
    {envRaw : BitVec 64} {m : Mem 64} (hm : d.mem st envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw 0#64 ⋆ _) m) fun _ => cell64_mem_base
  · rw [ite_eq_right hes] at hm
    cases htk : d.tokEs with
    | none => rw [htk] at hm; exact False.elim hm
    | some _ =>
      rw [htk] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
      exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw d.es ⋆ _) m) fun _ => cell64_mem_base

theorem lkSfCtxMem_mem_base_gl {ctx c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32} {m : Mem 64}
    (hm : lkSfCtxMem ctx c0 c1 c2 c3 c4 c5 m) : ctx ∈ m := by
  unfold lkSfCtxMem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 ctx c0 ⋆ _) m) fun _ => cell64_mem_base

theorem lkSfIndTcOpsMem_mem_base_gl {ops o0 o1 o2 o3 o4 o5 o6 : BitVec 64} {m : Mem 64}
    (hm : lkSfIndTcOpsMem ops o0 o1 o2 o3 o4 o5 o6 m) : ops ∈ m := by
  unfold lkSfIndTcOpsMem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 ops o0 ⋆ _) m) fun _ => cell64_mem_base

/-- Exact Mode-V embedded `LkTcState` invariant matching `SF-E5-ModeVSafe`'s `sfSafeMvTcInv`:
identical to `sfSafeTcInv` plus `mvEnv = 0#64 → d.envVer = 0#64`. -/
@[expose] def sfSafeMvTcInv (st : DecodeSt) (blk mvEnv : BitVec 64)
    (d : LkDecodeTcStateData) : Prop :=
  blk ≠ 0#64 ∧ d.ngPfx ≠ 0#64 ∧
  (∃ nmVal : LkName, lkDecodeModel.denName st d.ngPfx nmVal) ∧
  (mvEnv = 0#64 → d.envVer = 0#64) ∧
  sfSafeExprMapInv st d.c0 ∧ sfSafeExprMapInv st d.c1 ∧ sfSafeExprMapInv st d.c2 ∧
  sfSafeExprMapInv st d.c3 ∧ sfSafeExprMapInv st d.c4 ∧
  sfSafeExprPsetInv st d.s0 ∧ sfSafeExprPsetInv st d.s1

theorem sfSafeMvTcInv_init (st : DecodeSt) (blk nm : BitVec 64) (hblk : blk ≠ 0#64)
    (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    sfSafeMvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64) :=
  ⟨hblk, lkDecodeModel.den_ne_zero st _ _ hNm, ⟨lkKernelFreshName, hNm⟩, fun _ => rfl,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprPsetInv_empty st, sfSafeExprPsetInv_empty st⟩

theorem sfSafeMvTcInv_to_sfSafeTcInv {st : DecodeSt} {blk mvEnv envRaw : BitVec 64}
    {d : LkDecodeTcStateData} (h : sfSafeMvTcInv st blk mvEnv d) :
    sfSafeTcInv st blk envRaw d :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

theorem sfSafeTcInv_to_sfSafeMvTcInv {st : DecodeSt} {blk envRaw : BitVec 64}
    {d : LkDecodeTcStateData} (henv : envRaw ≠ 0#64) (h : sfSafeTcInv st blk envRaw d) :
    sfSafeMvTcInv st blk envRaw d :=
  ⟨h.1, h.2.1, h.2.2.1, fun h0 => absurd h0 henv, h.2.2.2⟩

theorem sfSafeMvTcInv_preserve {stA stB : DecodeSt} {blk mvEnv : BitVec 64}
    {d : LkDecodeTcStateData} {KeepRaw : BitVec 64 → Prop}
    (hTc : sfSafeMvTcInv stA blk mvEnv d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw) : sfSafeMvTcInv stB blk mvEnv d := by
  have h1 := sfSafeTcInv_preserve (sfSafeMvTcInv_to_sfSafeTcInv (envRaw := mvEnv) hTc) hp
  exact ⟨h1.1, h1.2.1, h1.2.2.1, hTc.2.2.2.1, h1.2.2.2⟩

/-- Discharges `lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec (stRaw, envRaw, ())` for ANY initial
stored `curEnv` in `td.mem st stRaw rt pool curEnv` (including `curEnv = 0#64` in Mode-V /
NativeBin!), updating `td.mem` to `envRaw` with `td'.envVer = lkTcEnvVerTag envRaw envData.ver`! -/
theorem sfSafeTc_syncCtxEnv_anyEnv_step {rt pool curEnv envRaw stRaw : BitVec 64}
    {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw curEnv td)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           td.mem st stRaw rt pool curEnv ⋆ envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (ex' : Bag) (td' : LkDecodeTcStateData) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag rest) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      td'.envVer = lkTcEnvVerTag envRaw envData.ver →
      sfSafeEnvInv st' envRaw envData →
      sfSafeTcInv st' stRaw envRaw td' →
      sfSafeMvTcInv st' stRaw envRaw td' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd td'.bag (bagAdd envData.bag rest))) ⋆
       td'.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      Q () m') :
    lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec (stRaw, envRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  have hEnvSep : ∃ Re, (cell64 (stRaw + 16#64) curEnv ⋆ cell64 (stRaw + 208#64) td.envVer ⋆
      cell64 (envRaw + 40#64) envData.ver ⋆ Re) m := by
    obtain ⟨mT, mER, hu1, hd1, hTm, hER⟩ := sep_iff.mp (by fperm hm :
      (td.mem st stRaw rt pool curEnv ⋆ (envData.mem st envRaw ⋆ _)) m)
    obtain ⟨mE, mR, hu2, hd2, hEm, _⟩ := sep_iff.mp hER
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : envData.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mT, mER, hu1, hd1, hTm,
        sep_iff.mpr ⟨mE, mR, hu2, hd2, hEm.2.2, rfl⟩⟩
      unfold LkDecodeTcStateData.mem lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Re, hRe⟩ := hEnvSep
  have hMixEq : lkSfMixEnvVer envRaw envData.ver = lkTcEnvVerTag envRaw envData.ver := rfl
  refine ⟨curEnv, td.envVer, envData.ver, Re, by rw [ite_eq_right hEnv.1]; exact hRe, ?_⟩
  dsimp only; rw [hMixEq]
  by_cases hce : curEnv ≠ envRaw
  · rw [ite_eq_left hce]
    refine sfSafeTc_clearCaches_step hTc (by fperm hm) fun st1 ex1 td1 m1 hp1 hle1 _ hTc1 hm1 => ?_
    have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
    have hEnv1 : sfSafeEnvInv st1 envRaw envData :=
      sfSafeEnvInv_preserve hEnv
        (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
          (hp1.mono fun _ hq => bagAdd_pos_left hq)) hwf1
    have hEnvM1 : (lkDecodeModel.inv rt st1
        (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest))) ⋆
        td1.mem st1 stRaw rt pool curEnv ⋆ envData.mem st1 envRaw ⋆ F) m1 := by
      have h0 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envRaw) hp1.2)
        (by fperm hm1)
      fperm h0
    refine ⟨curEnv, td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
      fun m2 hm2 => ?_⟩
    let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw envData.ver }
    have hTc2 : sfSafeTcInv st1 stRaw envRaw td2 := hTc1
    have hm2' : (lkDecodeModel.inv rt st1 (bagAdd ex1 (bagAdd td2.bag (bagAdd envData.bag rest))) ⋆
        td2.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ F) m2 := by
      have hbag : td2.bag = td1.bag := rfl
      rw [hbag]; unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2
    exact hQ st1 ex1 td2 m2 hp1 hle1 rfl hEnv1 hTc2
      (sfSafeTcInv_to_sfSafeMvTcInv hEnv.1 hTc2) hm2'
  · rw [ite_eq_right hce]
    have heqEnv : curEnv = envRaw := Classical.not_not.mp hce; subst curEnv
    by_cases hv : td.envVer ≠ lkTcEnvVerTag envRaw envData.ver
    · rw [ite_eq_left hv]
      refine sfSafeTc_clearCaches_step hTc (by fperm hm)
        fun st1 ex1 td1 m1 hp1 hle1 _ hTc1 hm1 => ?_
      have hwf1 : LkHeapWf st1.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm1)).2.2.1
      have hEnv1 : sfSafeEnvInv st1 envRaw envData :=
        sfSafeEnvInv_preserve hEnv
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp1.mono fun _ hq => bagAdd_pos_left hq)) hwf1
      have hEnvM1 : (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd td1.bag (bagAdd envData.bag rest))) ⋆
          td1.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ F) m1 := by
        have h0 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envRaw) hp1.2)
          (by fperm hm1)
        fperm h0
      refine ⟨td1.envVer, _, by unfold LkDecodeTcStateData.mem at hEnvM1; fperm hEnvM1,
        fun m2 hm2 => ?_⟩
      let td2 : LkDecodeTcStateData := { td1 with envVer := lkTcEnvVerTag envRaw envData.ver }
      have hTc2 : sfSafeTcInv st1 stRaw envRaw td2 := hTc1
      have hm2' : (lkDecodeModel.inv rt st1
          (bagAdd ex1 (bagAdd td2.bag (bagAdd envData.bag rest))) ⋆
          td2.mem st1 stRaw rt pool envRaw ⋆ envData.mem st1 envRaw ⋆ F) m2 := by
        have hbag : td2.bag = td1.bag := rfl
        rw [hbag]; unfold LkDecodeTcStateData.mem; dsimp only [td2]; fperm hm2
      exact hQ st1 ex1 td2 m2 hp1 hle1 rfl hEnv1 hTc2
        (sfSafeTcInv_to_sfSafeMvTcInv hEnv.1 hTc2) hm2'
    · rw [ite_eq_right hv]
      exact hQ st bagEmpty td m (DecodeModel.PreservesRoots.refl _ _) (LkHeapLeOn.refl _ st.1)
        (Classical.not_not.mp hv) hEnv hTc (sfSafeTcInv_to_sfSafeMvTcInv hEnv.1 hTc)
        (by rw [bagAdd_empty_left]; exact hm)

/-- Inlined `c0_mheap_malloc(rt, 120)` + `lk_tc_init(tcRaw, stRaw, safety, mrd, fuel, hooks)`
step used directly by `lk_sf_mode_v_check_proof` and `lk_sf_nb_check_proof`. -/
theorem sfSafeTc_mallocInit_step {rt pool envRaw stRaw mrd fuel hooks : BitVec 64}
    {safety : BitVec 32} {envData : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {K : BitVec 64 → Mem 64 → Prop}
    (hEnv : sfSafeEnvInv st envRaw envData) (hTc : sfSafeTcInv st stRaw envRaw td)
    (hm : (lkDecodeModel.inv rt st (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
           td.mem st stRaw rt pool envRaw ⋆ envData.mem st envRaw ⋆ F) m)
    (hOom : ∀ (st' : DecodeSt) (m' : Mem 64),
      lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag rest) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td →
      (lkDecodeModel.inv rt st' (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       td.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      K 0#64 m')
    (hOk : ∀ (tcRaw : BitVec 64) (tcCap : Nat) (st' : DecodeSt) (m' : Mem 64),
      tcRaw ≠ 0#64 → 120 ≤ tcCap → lkDecodeModel.rawLive st' tcRaw 120 tcCap →
      lkDecodeModel.PreservesRoots st st' (bagAdd envData.bag rest) →
      LkHeapLeOn (HeapReach st.1 (fun q => 0 < bagAdd envData.bag rest q)) st.1 st'.1 →
      sfSafeEnvInv st' envRaw envData → sfSafeTcInv st' stRaw envRaw td →
      let mrd' := if mrd = 0#64 then 4096#64 else mrd
      let fuel' := if fuel = 0#64 then 100000000#64 else fuel
      (lkDecodeModel.inv rt st' (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
       sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64 mrd' fuel'
         0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
       lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
       td.mem st' stRaw rt pool envRaw ⋆ envData.mem st' envRaw ⋆ F) m' →
      K tcRaw m') :
    lkCps c0MheapMallocSpec (rt, 120#64, ()) (fun (tcRaw, ()) m1 =>
      if tcRaw = 0#64 then K 0#64 m1
      else lkCps lkTcInitSpec (tcRaw, stRaw, safety, mrd, fuel, hooks, ())
        (fun () m2 => K tcRaw m2) m1) m := by
  refine lkDecodeInv_mheap_malloc_eqH (sz := 120#64) (by decide) (by fperm hm)
    (fun stO m2 hHO hpO hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hwfO : LkHeapWf stO.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
      have hEnvO : sfSafeEnvInv stO envRaw envData :=
        sfSafeEnvInv_preserve hEnv
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwfO
      have hTcO : sfSafeTcInv stO stRaw envRaw td :=
        sfSafeTcInv_preserve hTc
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hpO.mono fun _ hq => bagAdd_pos_left hq))
      have h1 := sep_mono (fun _ => tcMem_mono_gl (d := td) (stRaw := stRaw) (rt := rt)
        (pool := pool) (envRaw := envRaw) hpO.2) (by fperm hm2)
      have h2 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envRaw) hpO.2)
        (by fperm h1)
      exact hOom stO m2 (hpO.mono fun _ hq => bagAdd_pos_right hq)
        (by rw [hHO]; exact LkHeapLeOn.refl _ st.1) hEnvO hTcO (by fperm h2))
    fun tcRaw st2 tcCap m2 htcNe hH2 hp2 hliveTc _ hm2 => by
      dsimp only; rw [ite_eq_right htcNe]
      have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm2)).2.2.1
      have hEnv2 : sfSafeEnvInv st2 envRaw envData :=
        sfSafeEnvInv_preserve hEnv
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq))) hwf2
      have hTc2 : sfSafeTcInv st2 stRaw envRaw td :=
        sfSafeTcInv_preserve hTc
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp2.mono fun _ hq => bagAdd_pos_left hq))
      have hm2Up : (lkDecodeModel.inv rt st2 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
          region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
          td.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ F) m2 := by
        change (lkDecodeModel.inv rt st2 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
          region tcRaw 120 ⋆ lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
          (td.mem st stRaw rt pool envRaw ⋆ (envData.mem st envRaw ⋆ F))) m2 at hm2
        have h1 := sep_mono (fun _ => tcMem_mono_gl (d := td) (stRaw := stRaw) (rt := rt)
          (pool := pool) (envRaw := envRaw) hp2.2) (by fperm hm2)
        have h2 := sep_mono (fun _ => envMem_mono_gl (d := envData) (envRaw := envRaw) hp2.2)
          (by fperm h1)
        fperm h2
      dsimp only [lkCps, lkTcInitSpec]
      refine ⟨pool, _, by unfold LkDecodeTcStateData.mem at hm2Up; fperm hm2Up, fun m3 hm3 => ?_⟩
      have hm3' : (lkDecodeModel.inv rt st2 (bagAdd td.bag (bagAdd envData.bag rest)) ⋆
          sfTcMem tcRaw stRaw 1#64 0#64 pool safety 0#32 0#64 0#64
            (if mrd = 0#64 then 4096#64 else mrd)
            (if fuel = 0#64 then 100000000#64 else fuel)
            0#32 0#32 0#64 0#64 0#64 hooks (128#64 * 1024#64 * 1024#64) ⋆
          lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆
          td.mem st2 stRaw rt pool envRaw ⋆ envData.mem st2 envRaw ⋆ F) m3 := by
        unfold LkDecodeTcStateData.mem sfTcMem sfLocalCtxMem sfKernelDiagMem
        unfold lkTypeCheckerMem lkLocalCtxMem lkKernelDiagMem at hm3; fperm hm3
      exact hOk tcRaw tcCap st2 m3 htcNe hliveTc.2.2.1 hliveTc
        (hp2.mono fun _ hq => bagAdd_pos_right hq)
        (by rw [hH2]; exact LkHeapLeOn.refl _ st.1)
        hEnv2 hTc2 hm3'

/-- Clean inlined `lk_tc_destroy(tcRaw)` + `c0_mheap_free(rt, tcRaw)` teardown step derived
directly from `sfSafeTc_freeTc_step`! -/
theorem sfSafeTc_destFree_step {rt tcRaw stRaw lh ln lp : BitVec 64} {ds er : BitVec 32}
    {lps rd mrd fuel : BitVec 64} {err pad : BitVec 32} {de1 de2 dnm hooks nms : BitVec 64}
    {tcCap : Nat} {st : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {K : Mem 64 → Prop}
    (htcNe : tcRaw ≠ 0#64) (hge120 : 120 ≤ tcCap)
    (hliveTc : lkDecodeModel.rawLive st tcRaw 120 tcCap)
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagOfTcTmp lh de1 de2 dnm) rest) ⋆
           sfTcMem tcRaw stRaw lh ln lp ds er lps rd mrd fuel err pad de1 de2 dnm hooks nms ⋆
           lkDecodeModel.rawSlack tcRaw 120 tcCap ⋆ cell64 stRaw rt ⋆ F) m)
    (hK : ∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach st st' rest (fun q => q ≠ tcRaw) →
      (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ cell64 stRaw rt ⋆ F) m' → K m') :
    lkCps lkTcDestroyExtSpec (tcRaw, ()) (fun () m1 =>
      lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m2 => K m2) m1) m := by
  have hFr := sfSafeTc_freeTc_step (Q := fun () m' => K m') htcNe hge120 hliveTc hm hK
  dsimp only [lkSfFreeTcExtSpec, lkSfFreeTcSpec] at hFr
  rw [ite_eq_right htcNe] at hFr
  rcases hFr with ⟨st1, rt1, R1, hm1, hk1⟩
  have hstEq : st1 = stRaw :=
    Option.some.inj ((loadVal_cell64 (by fperm hm1 : (cell64 tcRaw st1 ⋆ _) m)).symm.trans
      (loadVal_cell64 (by unfold sfTcMem at hm; fperm hm : (cell64 tcRaw stRaw ⋆ _) m)))
  subst st1
  have hrtEq : rt1 = rt :=
    Option.some.inj ((loadVal_cell64 (by fperm hm1 : (cell64 stRaw rt1 ⋆ _) m)).symm.trans
      (loadVal_cell64 (by fperm hm : (cell64 stRaw rt ⋆ _) m)))
  subst rt1
  exact hk1

/-! ## 2. Reachability-Preserving `lkDecodeModel` Constructors (`LkDecodePreservesReach`) -/

/-- Reachability-preserving `lk_nat_from_u64(rt, n)` contract over `lkDecodeModel.inv`. -/
@[expose] def lkNatFromU64ReachSpec : Spec [i64, i64] [i64] :=
  fun (rt, n, ()) m Q _ =>
    ∃ (st : DecodeSt) (roots : Bag) (R : Mem 64 → Prop),
      (lkDecodeModel.inv rt st roots ⋆ R) m ∧
      (∀ (st' : DecodeSt) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' roots →
        (st.1 ⊆_heap st'.1) →
        (lkDecodeModel.inv rt st' roots ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' roots →
        (st.1 ⊆_heap st'.1) →
        lkDecodeModel.denNat st' res n.toNat →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) roots) ⋆ R) m' → Q (res, ()) m')

theorem lkNatFromU64ReachSpec_mono : SpecMono lkNatFromU64ReachSpec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, roots, R, hm, hoom, hok⟩ hi
  exact ⟨st, roots, R, hm,
    fun st' m' hp hle hm' => hi _ _ (hoom st' m' hp hle hm'),
    fun res st' m' hr hp hle hd hm' => hi _ _ (hok res st' m' hr hp hle hd hm')⟩

theorem lkNatFromU64Spec_of_reach {rt n : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : lkNatFromU64ReachSpec (rt, n, ()) m Q X) :
    lkNatFromU64Spec (rt, n, ()) m Q X := by
  rcases hspec with ⟨⟨H, raw⟩, roots, R, hm, hoom, hok⟩
  dsimp only [lkNatFromU64Spec]
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm]
    have hbox : lkBox n ≠ 0#64 := lkBox_ne_zero n
    have hsc : isTaggedScalar (lkBox n) = true := lkBox_isTaggedScalar n
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
    have hinv' : (lkDecodeModel.inv rt (H, raw) (bagAdd (bagSingle (lkBox n)) roots) ⋆ R) m := by
      refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hR⟩
      · dsimp only [bagAdd, bagSingle] at hq
        by_cases hqeq : q = lkBox n
        · subst q; exact Or.inr (Or.inl hsc)
        · rw [ite_eq_right hqeq, Nat.zero_add] at hq; exact hrl q hq
      · have hwq := w.objWf q eo (Or.inl heo)
        have hne : q ≠ lkBox n := fun heq => by subst q; rw [hsc] at hwq; cases hwq.2.1
        have hb : bagAdd (bagSingle (lkBox n)) roots q = roots q := by
          simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
        rw [hb]; exact hrc q eo heo
    have hboxEq : lkBox n = lkBox (BitVec.ofNat 64 n.toNat) := by
      congr 1; exact BitVec.eq_of_toNat_eq (by simp)
    have hden : lkDecodeModel.denNat (H, raw) (lkBox n) n.toNat :=
      ⟨hbox, Or.inl (Or.inl ⟨hsm, hboxEq⟩)⟩
    exact hok (lkBox n) (H, raw) m hbox (DecodeModel.PreservesRoots.refl _ _) (LkHeapLe.refl H)
      hden hinv'
  · rw [ite_eq_right hsm]
    obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
    refine ⟨w.regs, w.live, w.rm,
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by have h0 : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
         dsimp only [LkDecodeZoneData.mem] at h0; framecalc using h0,
      fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, regs', _, hm'⟩ |
        ⟨regs', lp, lcap, zcap, _, hp_ne, hp_sc, hp_al, hlp_ne, hlp_p, hlp_al,
         hlcap8, hzcap24, hlp_none, hp_none, hm'⟩
    · let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
        { w with regs := regs' }
      have hinv' : (lkDecodeModel.inv rt (H, raw) roots ⋆ R) m' :=
        sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩)
          (by dsimp only [LkDecodeZoneData.mem, w']; framecalc using hm')
      exact hoom (H, raw) m' (DecodeModel.PreservesRoots.refl _ _) (LkHeapLe.refl H) hinv'
    · have hmh_live :
          ∃ F', (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆ F') m' :=
        ⟨_, by framecalc using hm'⟩
      have hlcap_lt : lcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh
          (by rw [AllocMap.insert_ne _ hlp_p]; exact AllocMap.insert_self _ _ _)
      have hzcap_lt : zcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
      let eo : LkHeapObj := { hdr := lkMkMpzHdr, cap := zcap, pay := .mpz 1#32 1#32 lp [n] lcap }
      have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp_ne, fun _ => ?_⟩
        exact ⟨by simp, by simp, by simp; omega, by omega⟩
      have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
      have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
        intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
      have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
        rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
      have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
        (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
        w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf heo_cs
        (fun ma ms md ls lc h => by
          dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
          exact ⟨by simp, by simp, fun _ => ⟨by simp, by simp⟩⟩)
        hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
        (Or.inr ⟨lp, lcap, by simp [eo, LkObjPayload.mpzBuf?, hlp_ne], hlp_ne, hlp_p, hlp_none,
          rfl⟩)
        (by
          have hm1 : (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆
            lkRtMetaMem rt { w.rm with
              liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            eo.atPtr p ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m' := by
            dsimp only [eo]; framecalc using hm'
          exact hm1)
      have hnNe0 : n ≠ 0#64 := fun h => by
        subst h; exact hsm (by unfold lkMaxSmallNat; decide)
      exact hok p (H.insert p eo, raw) m' hp_ne
        ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩ hres.2.1
        ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, 1#32, 1#32, lp, [n], lcap,
          lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
          hlp_ne, by simp, by simp, by simpa using hnNe0, by simp [limbsVal]⟩)⟩
        hres.2.2

/-- Reachability-preserving `lk_lit_mk_nat(rt, natObj)` contract over `lkDecodeModel.inv`. -/
@[expose] def lkLitMkNatReachSpec : Spec [i64, i64] [i64] :=
  fun (rt, a, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (n : Nat) (R : Mem 64 → Prop),
      lkDecodeModel.denNat st a n ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest →
        (st.1 ⊆_heap st'.1) →
        lkDecodeModel.den st' res (.lit (.natVal n)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lkLitMkNatReachSpec_mono : SpecMono lkLitMkNatReachSpec := by
  rintro ⟨rt, a, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, n, R, ha, hm, hoom, hok⟩ hi
  exact ⟨st, rest, n, R, ha, hm,
    fun st' ex m' hp hle hm' => hi _ _ (hoom st' ex m' hp hle hm'),
    fun res st' m' hr hp hle hd hm' => hi _ _ (hok res st' m' hr hp hle hd hm')⟩

/-- Reachability-preserving `lk_expr_mk_lit(rt, litObj)` contract over `lkDecodeModel.inv`. -/
@[expose] def lkExprMkLitReachSpec : Spec [i64, i64] [i64] :=
  fun (rt, a, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (l : LkLiteral) (R : Mem 64 → Prop),
      lkDecodeModel.den st a (.lit l) ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest →
        (st.1 ⊆_heap st'.1) →
        lkDecodeModel.denExpr st' res (.lit l) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lkExprMkLitReachSpec_mono : SpecMono lkExprMkLitReachSpec := by
  rintro ⟨rt, a, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, l, R, ha, hm, hoom, hok⟩ hi
  exact ⟨st, rest, l, R, ha, hm,
    fun st' ex m' hp hle hm' => hi _ _ (hoom st' ex m' hp hle hm'),
    fun res st' m' hr hp hle hd hm' => hi _ _ (hok res st' m' hr hp hle hd hm')⟩

/-- Reachability-preserving `lk_expr_mk_app(rt, fn, arg)` contract over `lkDecodeModel.inv`. -/
@[expose] def lkExprMkAppReachSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, f, x, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (ef ex : LkExpr) (R : Mem 64 → Prop),
      lkDecodeModel.denExpr st f ef ∧ lkDecodeModel.denExpr st x ex ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle f) (bagAdd (bagSingle x) rest)) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest →
        (st.1 ⊆_heap st'.1) →
        lkDecodeModel.denExpr st' res (.app ef ex) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lkExprMkAppReachSpec_mono : SpecMono lkExprMkAppReachSpec := by
  rintro ⟨rt, f, x, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, ef, ex, R, hf, hx, hm, hoom, hok⟩ hi
  exact ⟨st, rest, ef, ex, R, hf, hx, hm,
    fun st' ex' m' hp hle hm' => hi _ _ (hoom st' ex' m' hp hle hm'),
    fun res st' m' hr hp hle hd hm' => hi _ _ (hok res st' m' hr hp hle hd hm')⟩

/-- Reachability-preserving `lk_cpp0_mk_nat_lit_expr(rt, natObj)` contract over `lkDecodeModel.inv`:
consumes `bagSingle natObj`, returning `0#64` on OOM (cleanly dropping `natObj`) or a newly owned
`LkExpr.lit (.natVal n)` rooted in `bagSingle res`! -/
@[expose] def lkCpp0MkNatLitExprReachSpec : Spec [i64, i64] [i64] :=
  fun (rt, a, ()) m Q _ =>
    ∃ (st : DecodeSt) (rest : Bag) (n : Nat) (R : Mem 64 → Prop),
      lkDecodeModel.denNat st a n ∧
      (lkDecodeModel.inv rt st (bagAdd (bagSingle a) rest) ⋆ R) m ∧
      (∀ (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' rest →
        LkHeapLeOn (HeapReach st.1 (fun q => 0 < rest q)) st.1 st'.1 →
        (lkDecodeModel.inv rt st' (bagAdd ex' rest) ⋆ R) m' → Q (0#64, ()) m') ∧
      (∀ (res : BitVec 64) (st' : DecodeSt) (m' : Mem 64),
        res ≠ 0#64 → lkDecodeModel.PreservesRoots st st' rest →
        (st.1 ⊆_heap st'.1) →
        lkDecodeModel.denExpr st' res (.lit (.natVal n)) →
        (lkDecodeModel.inv rt st' (bagAdd (bagSingle res) rest) ⋆ R) m' → Q (res, ()) m')

theorem lkCpp0MkNatLitExprReachSpec_mono : SpecMono lkCpp0MkNatLitExprReachSpec := by
  rintro ⟨rt, a, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rest, n, R, ha, hm, hoom, hok⟩ hi
  exact ⟨st, rest, n, R, ha, hm,
    fun st' ex' m' hp hle hm' => hi _ _ (hoom st' ex' m' hp hle hm'),
    fun res st' m' hr hp hle hd hm' => hi _ _ (hok res st' m' hr hp hle hd hm')⟩

theorem lkCpp0MkNatLitExprSpec_of_reach {rt a : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hspec : lkCpp0MkNatLitExprReachSpec (rt, a, ()) m Q X) :
    lkCpp0MkNatLitExprSpec lkLitMkNatReachSpec lkExprMkLitReachSpec (rt, a, ()) m Q X := by
  rcases hspec with ⟨st, rest, n, R, ha, hm, hoom, hok⟩
  refine ⟨st, rest, n, R, ha, hm,
    fun st1 ex1 m1 hp1 hle1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]; exact hoom st1 ex1 m1 hp1 hle1 hm1,
    fun lit st1 m1 hlitNe hp1 hle1 hdenLit hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hlitNe]
  refine ⟨st1, rest, .natVal n, R, hdenLit, hm1,
    fun st2 ex2 m2 hp2 hle2 hm2 =>
      hoom st2 ex2 m2 (hp1.trans hp2)
        (lkHeapLeOn_reach_trans (fun p o _ ho => hle1 p o trivial ho) hle2) hm2,
    fun res st2 m2 hresNe hp2 hle2 hdenE hm2 =>
      hok res st2 m2 hresNe (hp1.trans hp2) (hle1.trans hle2) hdenE hm2⟩

/-! ## 3. Zero-Alloc `lk_sc_fast_app_lit_eq` & `lk_env_const_proof_fastpath` Total Safety -/

/-- Zero-alloc read-only spec of `lk_sc_fast_app_lit_eq(pool, a, b)` over `lkDecodeModel.inv`:
for ANY two live heap expressions `(a, ea)` and `(b, eb)`, terminates safely in at most 16 steps
without modifying memory (`m` unchanged), returning `0#32` or `1#32`! -/
@[expose] def lkScFastAppLitEqRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (rt : BitVec 64) (st : DecodeSt) (roots : Bag) (ea eb : LkExpr) (F : Mem 64 → Prop),
      LiveExprIn st.1 a ea ∧ LiveExprIn st.1 b eb ∧
      (lkDecodeModel.inv rt st roots ⋆ F) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lkScFastAppLitEqRoSpec_mono : ScSpecMono lkScFastAppLitEqRoSpec := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, st, roots, ea, eb, F, ha, hb, hm, hQ⟩ hi
  exact ⟨rt, st, roots, ea, eb, F, ha, hb, hm, fun r hr => hi _ _ (hQ r hr)⟩

/-- Clean read-only / `SameRegionsGeom`-preserving total-safety boundary for
`lk_expr_equal(rt, 0#64, a, b)` over `lkDecodeModel.inv` (discharged unconditionally by
`sfExprEqualTotalSafe_of_heapTcWf` via `UnivTcCicUnifiedWpExprEq.lk_expr_equal_heap_wp`!). -/
@[expose] def SfExprEqualTotalSafe (S_eq : Spec [i64, i64, i64, i64] [i32]) (rt : BitVec 64) :
    Prop :=
  ∀ {st : DecodeSt} {roots : Bag} {a b : BitVec 64} {ea eb : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]},
    rt ≠ 0#64 → LiveExprIn st.1 a ea → LiveExprIn st.1 b eb →
    (lkDecodeModel.inv rt st roots ⋆ F) m →
    (∀ (r : BitVec 32) (m' : Mem 64), (lkDecodeModel.inv rt st roots ⋆ F) m' → Q (r, ()) m') →
    S_eq (rt, 0#64, a, b, ()) m Q (fun _ _ _ _ => False)

/-- Unconditional discharge of `SfExprEqualTotalSafe lkExprEqualHeapSpec rt` whenever
`∃ M, LkHeapTcWf M st.1` (from `UnivTcCicUnifiedWpExprEq.lk_expr_equal_heap_wp`!). -/
theorem lkExprEqualHeapSpec_of_decodeInv {rt a b : BitVec 64} {st : DecodeSt} {roots : Bag}
    {ea eb : LkExpr} {M : Nat} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hTcWf : LkHeapTcWf M st.1) (ha : LiveExprIn st.1 a ea) (hb : LiveExprIn st.1 b eb)
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hQ : ∀ (r : BitVec 32) (m' : Mem 64), (lkDecodeModel.inv rt st roots ⋆ F) m' → Q (r, ()) m') :
    lkExprEqualHeapSpec (rt, 0#64, a, b, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hF⟩ := sep_iff.mp hm
  dsimp only [LkDecodeZoneData.mem] at hwmem
  obtain ⟨mMH, mRest, hu2, hd2, hMH, hRest⟩ := sep_iff.mp (by
    have h0 : (MultiHeapInv rt w.regs w.live ⋆
        (lkHeapObjsMem st.1 w.addrs ⋆
         (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m := by
      have t : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hF⟩
      dsimp only [LkDecodeZoneData.mem] at t; fperm t
    exact h0)
  have hwfH : LkHeapWf st.1 := fun p o ho =>
    let hw := w.objWf p o (Or.inl ho); ⟨hw.1, hw.2.1⟩
  have hwfO : ∀ p o, st.1 p = some o → o.pay.Wf o.hdr o.cap := fun p o ho =>
    (w.objWf p o (Or.inl ho)).2.2.2.2.2.1
  refine ⟨M, st.1, w.addrs, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ F,
    ea, eb, w.regs, w.live, mRest, w.nd, w.domH, hwfH, hwfO, hTcWf,
    sep_iff.mpr ⟨mMH, mRest, hu2, hd2, hMH, rfl⟩, hRest, ha, hb,
    fun res regs' m' _ hm' _ => ?_⟩
  obtain ⟨mMH', mRest', hu', hd', hMH', hEqR⟩ := sep_iff.mp hm'
  subst hEqR
  let w' : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty :=
    { w with regs := regs' }
  have hComb : (w'.mem ⋆ F) m' := by
    have t : (MultiHeapInv rt regs' w.live ⋆
        (lkHeapObjsMem st.1 w.addrs ⋆
         (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m' :=
      sep_iff.mpr ⟨mMH', mRest, hu', hd', hMH', hRest⟩
    dsimp only [LkDecodeZoneData.mem, w']; fperm t
  exact hQ res m' (sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hComb)

/-- **Total Memory-Safe Termination of `lk_env_const_proof_fastpath`** over `lkDecodeModel.inv` +
`sfSafeEnvInv` on ANY live `proofO` and `expTy`, preserving `st` (`LkDecodePreservesReach.refl`)
and `sfSafeEnvInv` untouched! -/
theorem lkEnvConstProofFastpath_total_safe {rt envRaw proofO expTy : BitVec 64}
    {S_eq : Spec [i64, i64, i64, i64] [i32]}
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    {st : DecodeSt} {roots : Bag} {envData : LkDecodeEnvData}
    {proofE expE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hEnv : sfSafeEnvInv st envRaw envData)
    (hPrf : LiveExprIn st.1 proofO proofE) (hExp : LiveExprIn st.1 expTy expE)
    (hm : (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆
           envData.mem st envRaw ⋆ F) m)
    (hQ : ∀ (fp : BitVec 32) (m' : Mem 64),
      (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆
       envData.mem st envRaw ⋆ F) m' → Q (fp, ()) m') :
    lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq
      (rt, 0#64, envRaw, proofO, expTy, ()) m Q (fun _ _ _ _ => False) := by
  have hEnvFields : ∃ (Re : Mem 64 → Prop),
      (cell64 envRaw envData.es ⋆ cell64 (envRaw + 8#64) envData.cap ⋆
       cell (t := i32) (envRaw + 32#64) envData.qi ⋆ cell64 (envRaw + 48#64) 0#64 ⋆ Re) m := by
    obtain ⟨mE, mR, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm : (envData.mem st envRaw ⋆ _) m)
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : envData.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, rfl⟩
      unfold lkEnvFullMem lkEnvStructMem at t; rw [hes]; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, rfl⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Re, hRe⟩ := hEnvFields
  dsimp only [lkEnvConstProofFastpathSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right hEnv.1]
  refine ⟨0#64, _, by fperm hRe, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨envData.qi, _, by fperm hRe, ?_⟩
  let cv : BitVec 32 := if (envData.qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32
  by_cases hbad : cv = 0#32 ∨ proofO = 0#64 ∨ (proofO &&& 1#64) ≠ 0#64 ∨
      expTy = 0#64 ∨ (expTy &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hbad]; exact hQ 0#32 m hm
  rw [ite_eq_right hbad]
  have ⟨_, hb1⟩ := not_or.mp hbad
  have ⟨_, hb2⟩ := not_or.mp hb1
  have ⟨hpoNsN, _⟩ := not_or.mp hb2
  have hpoNs : isTaggedScalar proofO = false := by
    unfold isTaggedScalar; simp [Classical.not_not.mp hpoNsN]
  obtain ⟨m1, m2, hu1, hd1, ⟨w, hrl, hnd, hrc, hwmem⟩, hF1⟩ := sep_iff.mp
    (by fperm hm : (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆
      (envData.mem st envRaw ⋆ F)) m)
  have hObjsM : (lkHeapObjsMem st.1 w.addrs ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       envData.mem st envRaw ⋆ F)) m := by
    have h0 : (w.mem ⋆ (envData.mem st envRaw ⋆ F)) m := sep_iff.mpr ⟨m1, m2, hu1, hd1, hwmem, hF1⟩
    dsimp only [LkDecodeZoneData.mem] at h0; fperm h0
  have hExtObj : ∀ {p : BitVec 64} {o : LkHeapObj}, st.1 p = some o →
      ∃ Fobj, (o.atPtr p ⋆ Fobj) m := fun {p o} ho => by
    have go : ∀ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
        p ∈ addrs → (lkHeapObjsMem st.1 addrs ⋆ F0) m → ∃ Fobj, (o.atPtr p ⋆ Fobj) m := by
      intro addrs; induction addrs with
      | nil => intro _ hm0; cases hm0
      | cons a as ih =>
        intro F0 hmA h0; dsimp only [lkHeapObjsMem] at h0
        rcases List.mem_cons.mp hmA with rfl | htl
        · rw [ho] at h0; exact ⟨_, by fperm h0⟩
        · exact ih (F0 := _ ⋆ F0) htl (by fperm h0)
    exact go w.addrs _ ((w.domH p).mp ⟨o, ho⟩) hObjsM
  have hArrGet : ∀ {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length),
      (∃ R, (array64 base xs ⋆ R) m) →
      ∃ Ri, (cell64 (base + BitVec.ofNat 64 (i * 8)) (xs[i]'hi) ⋆ Ri) m := by
    intro base xs; induction xs generalizing base with
    | nil => intro i hi; cases hi
    | cons x xs ih =>
      intro i hi ⟨R, hR⟩; simp only [array64] at hR
      cases i with
      | zero =>
        exact ⟨array64 (base + 8#64) xs ⋆ R,
          by simpa using (by fperm hR : (cell64 base x ⋆ (array64 (base + 8#64) xs ⋆ R)) m)⟩
      | succ j =>
        obtain ⟨Rj, hRj⟩ := ih (base := base + 8#64) (i := j) (by simp at hi; omega)
          ⟨cell64 base x ⋆ R, by fperm hR⟩
        have hoff : base + 8#64 + BitVec.ofNat 64 (j * 8) =
            base + BitVec.ofNat 64 ((j + 1) * 8) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [Nat.add_mul, Nat.add_comm]
        exact ⟨Rj, by simpa only [hoff, List.getElem_cons_succ] using hRj⟩
  have htagCtor : ∀ {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs sc →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Rh) m ∧ hdr.tag.toNat = tag ∧
        (∀ i (hi : i < objs.length),
          ∃ Ri, (cell64 (p + 8#64 + BitVec.ofNat 64 (i * 8)) (objs[i]'hi) ⋆ Ri) m) := by
    intro p tag objs sc hc
    rcases hc with ⟨hpNe, hpNs, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨Fobj, hmObj⟩ := hExtObj ho
      dsimp only [LkHeapObj.atPtr] at hmObj; rw [hpay] at hmObj
      dsimp only [LkObjPayload.atPtr] at hmObj
      exact ⟨hpNe, hpNs, o.hdr, _, by fperm hmObj, ht,
        fun i hi => hArrGet hi ⟨LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
          region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
            (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ Fobj,
          by fperm hmObj⟩⟩
    · cases hp
  have hPrfTag : ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr proofO hdr ⋆ Rh) m ∧
      (hdr.tag.setWidth 32 = 4#32 →
        ∃ (cNm usP : BitVec 64) (nmVal : LkName) (usVal : List LkLevel),
          proofE = .const nmVal usVal ∧
          (∃ R0, (cell64 (proofO + 8#64) cNm ⋆ R0) m) ∧
          (∃ R1, (cell64 (proofO + 16#64) usP ⋆ R1) m) ∧
          LiveNameIn st.1 cNm nmVal) := by
    have mkNe4 : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
        t ≠ 4 → LkTwoZoneCtor st.1 LkPersistMap.empty proofO t objs sc →
        ∃ (hdr : LeanObjHdr) (Rh : Mem 64 → Prop),
          (LeanObjHdr.bytesRep.atPtr proofO hdr ⋆ Rh) m ∧
          (hdr.tag.setWidth 32 = 4#32 → False) := fun {t objs sc} hne hc => by
      obtain ⟨_, _, hdr, Rh, hmH, ht, _⟩ := htagCtor hc
      refine ⟨hdr, Rh, hmH, fun h4 => hne ?_⟩
      have h4n := congrArg BitVec.toNat h4; simp at h4n; omega
    cases proofE with
    | const nmVal usVal =>
      rcases hPrf with ⟨cNm, usP, hc, hnm, _, _⟩
      obtain ⟨_, _, hdr, Rh, hmH, _, hget⟩ := htagCtor hc
      refine ⟨hdr, Rh, hmH, fun _ => ⟨cNm, usP, nmVal, usVal, rfl, ?_, ?_, hnm⟩⟩
      · obtain ⟨R0, hR0⟩ := hget 0 (by simp); exact ⟨R0, by simpa using hR0⟩
      · obtain ⟨R1, hR1⟩ := hget 1 (by simp)
        exact ⟨R1, by simpa [BitVec.add_assoc] using hR1⟩
    | bvar _ =>
      rcases hPrf with ⟨_, hc, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | fvar _ =>
      rcases hPrf with ⟨_, hc, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | mvar _ =>
      rcases hPrf with ⟨_, hc, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | sort _ =>
      rcases hPrf with ⟨_, hc, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | app _ _ =>
      rcases hPrf with ⟨_, _, hc, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | lam _ _ _ _ =>
      rcases hPrf with ⟨_, _, _, hc, _, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | forallE _ _ _ _ =>
      rcases hPrf with ⟨_, _, _, hc, _, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | letE _ _ _ _ _ =>
      rcases hPrf with ⟨_, _, _, _, hc, _, _, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | lit _ =>
      rcases hPrf with ⟨_, hc, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | mdata _ _ =>
      rcases hPrf with ⟨_, _, hc, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
    | proj _ _ _ =>
      rcases hPrf with ⟨_, _, _, hc, _, _, _⟩
      obtain ⟨hdr, Rh, hmH, hne⟩ := mkNe4 (by decide) hc
      exact ⟨hdr, Rh, hmH, fun h4 => False.elim (hne h4)⟩
  obtain ⟨hdr, Rh, hmHdr, hConst4⟩ := hPrfTag
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hpoNs]; decide)]
  refine ⟨hdr, Rh, hmHdr, ?_⟩
  by_cases htg : hdr.tag.setWidth 32 ≠ 4#32
  · rw [ite_eq_left htg]; exact hQ 0#32 m hm
  rw [ite_eq_right htg]
  obtain ⟨cNm, usP, nmVal, usVal, _, ⟨R0, hmCnm⟩, ⟨R1, hmUsP⟩, hNmLive⟩ :=
    hConst4 (Classical.not_not.mp htg)
  dsimp only [lkCtorGetSpec]
  refine ⟨usP, R1, by
    rw [show ((1#32 : BitVec 32).setWidth 64 <<< 3) = 8#64 by decide, BitVec.add_assoc,
      show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]; exact hmUsP, ?_⟩
  by_cases hus : usP ≠ 1#64
  · rw [ite_eq_left hus]; exact hQ 0#32 m hm
  rw [ite_eq_right hus]
  refine ⟨cNm, R0, by
    simpa only [show ((0#32 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide,
      BitVec.add_zero] using hmCnm, ?_⟩
  dsimp only [lkEnvFindCleanCinfoSpec, scCps, lkEnvCleanValidSpec]
  rw [ite_eq_right hEnv.1]
  refine ⟨0#64, _, by fperm hRe, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨envData.qi, _, by fperm hRe, ?_⟩
  by_cases hcv0 : cv = 0#32 ∨ cNm = 0#64
  · rw [ite_eq_left hcv0]; rw [ite_eq_left rfl]; exact hQ 0#32 m hm
  rw [ite_eq_right hcv0]
  refine ⟨envData.es, envData.cap, _, by fperm hRe, ?_⟩
  by_cases hce : envData.cap = 0#64 ∨ envData.es = 0#64
  · rw [ite_eq_left hce]; rw [ite_eq_left rfl]; exact hQ 0#32 m hm
  rw [ite_eq_right hce]
  have hesNe : envData.es ≠ 0#64 := fun h => hce (Or.inr h)
  have hmSep : (lkDecodeModel.inv rt st (bagAdd envData.bag roots) ⋆
      (envData.mem st envRaw ⋆ F)) m := by fperm hm
  have hUpQ : UpNameAt m cNm nmVal := lkDecodeInv_liveName_to_upNameAt hmSep hNmLive
  obtain ⟨hcapPos, hpow2, hcapLt, _, _, htokEq, hlenEq, _, _, _, hocc, _⟩ := hEnv.2.2 hesNe
  obtain ⟨kns, hMeta, _⟩ := sfSafeEnvInv_to_slotsMeta hmSep hEnv hesNe
  have hSlotsMem : ∃ Rs, (lkEnvSlots envData.es envData.slots ⋆ Rs) m := by
    obtain ⟨mE, mR, hu, hd, hEm, _⟩ := sep_iff.mp (by fperm hm : (envData.mem st envRaw ⋆ _) m)
    unfold LkDecodeEnvData.mem at hEm; rw [ite_eq_right hesNe, htokEq] at hEm
    have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, rfl⟩
    unfold lkEnvFullMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨Rs, hRs⟩ := hSlotsMem
  refine ⟨envData.slots, kns, nmVal, Rs, hpow2, hcapLt, hlenEq, hRs, hUpQ, hMeta, ?_⟩
  have hFindProp : ∀ (fuel : Nat) (idx : BitVec 64) (j : Nat),
      lkEnvFindSlot envData.slots kns nmVal.hash nmVal (envData.cap - 1#64) idx fuel = some j →
      j < envData.slots.length ∧ (envData.slots[j]!).state &&& 3#64 = 1#64 := by
    intro fuel; induction fuel with
    | zero => intro _ _ h; cases h
    | succ f ih =>
      intro idx j h; unfold lkEnvFindSlot at h
      cases hget : envData.slots[idx.toNat]? with
      | none => rw [hget] at h; cases h
      | some sl =>
        rw [hget] at h; dsimp only at h
        by_cases hs0 : sl.state &&& 3#64 = 0#64
        · rw [ite_eq_left hs0] at h; cases h
        · rw [ite_eq_right hs0] at h
          by_cases hs1 : sl.state &&& 3#64 = 1#64 ∧ sl.hash = nmVal.hash ∧
              kns idx.toNat = some nmVal
          · rw [ite_eq_left hs1] at h; cases h
            have hlt : idx.toNat < envData.slots.length :=
              (List.getElem?_eq_some_iff.mp hget).1
            have hslEq : envData.slots[idx.toNat]'hlt = sl :=
              (List.getElem?_eq_some_iff.mp hget).2
            refine ⟨hlt, ?_⟩; simpa [hlt, hslEq] using hs1.1
          · rw [ite_eq_right hs1] at h; exact ih _ _ h
  cases hpr : lkEnvFindSlot envData.slots kns nmVal.hash nmVal (envData.cap - 1#64)
      (nmVal.hash &&& (envData.cap - 1#64)) envData.cap.toNat with
  | none =>
    dsimp only; rw [ite_eq_left rfl]; exact hQ 0#32 m hm
  | some j =>
    dsimp only
    by_cases hcl : ((envData.slots[j]!).state &&& 0x0000000100000000#64) ≠ 0#64
    · rw [ite_eq_left hcl]
      let ci := (envData.slots[j]!).cinfo
      by_cases hci0 : ci = 0#64
      · rw [ite_eq_left hci0]; exact hQ 0#32 m hm
      rw [ite_eq_right hci0]
      obtain ⟨hjLt, hjSt1⟩ := hFindProp _ _ _ hpr
      have hjMem : envData.slots[j]'hjLt ∈ envData.slots := List.getElem_mem hjLt
      have hjSt1' : (envData.slots[j]'hjLt).state &&& 3#64 = 1#64 := by
        simpa [hjLt] using hjSt1
      obtain ⟨_, ciVal, _, _, hCiLive, _⟩ := hocc (envData.slots[j]'hjLt) hjMem hjSt1'
      have hCiEq : (envData.slots[j]'hjLt).cinfo = ci := by simp [ci, hjLt]
      rw [hCiEq] at hCiLive
      have hFromCval : ∀ {vp cvp : BitVec 64} {cval : LkConstantVal}
          {tag0 : Nat} {vpTail : List (BitVec 64)} {vpSc : List UInt8},
          LkTwoZoneCtor st.1 LkPersistMap.empty ci tag0 [vp] [] →
          LkTwoZoneCtor st.1 LkPersistMap.empty vp 0 (cvp :: vpTail) vpSc →
          LkConstantVal.Realizes st.1 LkPersistMap.empty cval cvp →
          ∃ (lpsP ctyP : BitVec 64) (R1 R2 R3 R4 : Mem 64 → Prop),
            (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cvp ⋆ R2) m ∧
            (cell64 (cvp + 16#64) lpsP ⋆ R3) m ∧ (cell64 (cvp + 24#64) ctyP ⋆ R4) m ∧
            LiveExprIn st.1 ctyP cval.type := by
        intro vp cvp cval tag0 vpTail vpSc hciC hvpC hcvR
        obtain ⟨_, _, _, _, _, _, hciGet⟩ := htagCtor hciC
        obtain ⟨_, _, _, _, _, _, hvpGet⟩ := htagCtor hvpC
        rcases hcvR with ⟨np, lp, tp, hcvC, _, _, htyLive⟩
        obtain ⟨_, _, _, _, _, _, hcvGet⟩ := htagCtor hcvC
        obtain ⟨R1, hR1⟩ := hciGet 0 (by simp)
        obtain ⟨R2, hR2⟩ := hvpGet 0 (by simp)
        obtain ⟨R3, hR3⟩ := hcvGet 1 (by simp)
        obtain ⟨R4, hR4⟩ := hcvGet 2 (by simp)
        exact ⟨lp, tp, R1, R2, R3, R4, by simpa using hR1, by simpa using hR2,
          by simpa [BitVec.add_assoc] using hR3, by simpa [BitVec.add_assoc] using hR4, htyLive⟩
      have hCiFields : ∃ (vp cvp lpsP ctyP : BitVec 64) (R1 R2 R3 R4 : Mem 64 → Prop)
          (tyE : LkExpr),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cvp ⋆ R2) m ∧
          (cell64 (cvp + 16#64) lpsP ⋆ R3) m ∧ (cell64 (cvp + 24#64) ctyP ⋆ R4) m ∧
          LiveExprIn st.1 ctyP tyE := by
        cases ciVal with
        | axInfo v =>
          rcases hCiLive with ⟨vp, hciC, cvp, hvpC, hcvR⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
        | defnInfo v =>
          rcases hCiLive with ⟨vp, hciC, cvp, _, _, _, hvpC, hcvR, _⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
        | thmInfo v =>
          rcases hCiLive with ⟨vp, hciC, cvp, _, _, hvpC, hcvR, _⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
        | opaqueInfo v =>
          rcases hCiLive with ⟨vp, hciC, cvp, _, _, hvpC, hcvR, _⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
        | quotInfo v =>
          rcases hCiLive with ⟨vp, hciC, cvp, hvpC, hcvR⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
        | inductInfo v =>
          rcases hCiLive with ⟨vp, hciC, _, cvp, _, _, _, _, _, hvpC, hcvR, _⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
        | ctorInfo v =>
          rcases hCiLive with ⟨vp, hciC, cvp, _, _, _, _, hvpC, hcvR, _⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
        | recInfo v =>
          rcases hCiLive with ⟨vp, hciC, cvp, _, _, _, _, _, _, hvpC, hcvR, _⟩
          obtain ⟨lp, tp, R1, R2, R3, R4, h1, h2, h3, h4, ht⟩ := hFromCval hciC hvpC hcvR
          exact ⟨vp, cvp, lp, tp, R1, R2, R3, R4, _, h1, h2, h3, h4, ht⟩
      obtain ⟨vp, cvp, lpsP, ctyP, R1, R2, R3, R4, tyE, h1, h2, h3, h4, hCtyLive⟩ := hCiFields
      dsimp only [lkCinfoCValFieldSpec]
      refine ⟨vp, cvp, lpsP, R1, R2, R3, h1, h2, h3, ?_⟩
      by_cases hlps : lpsP ≠ 1#64
      · rw [ite_eq_left hlps]; exact hQ 0#32 m hm
      rw [ite_eq_right hlps]
      refine ⟨vp, cvp, ctyP, R1, R2, R4, h1, h2, h4, ?_⟩
      refine ⟨rt, st, bagAdd envData.bag roots, tyE, expE,
        envData.mem st envRaw ⋆ F, hCtyLive, hExp, hmSep, fun feq _ => ?_⟩
      dsimp only
      by_cases hfe : feq ≠ 0#32
      · rw [ite_eq_left hfe]; exact hQ 1#32 m hm
      rw [ite_eq_right hfe, ite_eq_right hrtNe]
      exact hEqSafe hrtNe hCtyLive hExp hmSep fun eq m' hm' => hQ _ m' (by fperm hm')
    · rw [ite_eq_right hcl, ite_eq_left rfl]; exact hQ 0#32 m hm

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 envMem_mono_gl
#assert_std3 tcMem_mono_gl
#assert_std3 lkDecodeEnvData_mem_base_gl
#assert_std3 lkSfCtxMem_mem_base_gl
#assert_std3 lkSfIndTcOpsMem_mem_base_gl
#assert_std3 sfSafeMvTcInv
#assert_std3 sfSafeMvTcInv_init
#assert_std3 sfSafeMvTcInv_to_sfSafeTcInv
#assert_std3 sfSafeTcInv_to_sfSafeMvTcInv
#assert_std3 sfSafeMvTcInv_preserve
#assert_std3 sfSafeTc_syncCtxEnv_anyEnv_step
#assert_std3 sfSafeTc_mallocInit_step
#assert_std3 sfSafeTc_destFree_step
#assert_std3 lkNatFromU64ReachSpec
#assert_std3 lkNatFromU64ReachSpec_mono
#assert_std3 lkNatFromU64Spec_of_reach
#assert_std3 lkLitMkNatReachSpec
#assert_std3 lkLitMkNatReachSpec_mono
#assert_std3 lkExprMkLitReachSpec
#assert_std3 lkExprMkLitReachSpec_mono
#assert_std3 lkExprMkAppReachSpec
#assert_std3 lkExprMkAppReachSpec_mono
#assert_std3 lkCpp0MkNatLitExprReachSpec
#assert_std3 lkCpp0MkNatLitExprReachSpec_mono
#assert_std3 lkCpp0MkNatLitExprSpec_of_reach
#assert_std3 lkScFastAppLitEqRoSpec
#assert_std3 lkScFastAppLitEqRoSpec_mono
#assert_std3 SfExprEqualTotalSafe
#assert_std3 lkExprEqualHeapSpec_of_decodeInv
#assert_std3 lkEnvConstProofFastpath_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
