/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugRo3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 `lk_sf_check_expr_std3` Gate over `lkEnvLiveMemVerCov`
(`SingleFile/UnivV2AccelTcPlugStd3`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) discharge of REAL compiled
`lk_sf_check_expr_std3` (`lkSfCheckExprStd3Mr128Spec`) directly over MR 128's
`LkTwoZoneExtInv + LkAlgHeapInvLe + lkEnvLiveMemVerCov + LkMpzAllocClosedOn` (ZERO `depth ≤ 64`,
ZERO `mpAlloc < 2^31` on `proofO`!).

1. `lkSfDfsScanMr128Specs` & `lkSfStd3Mr128Specs` (`lkSfCheckExprStd3Mr128Spec`, `_mono`):
   wires `lk_sf_check_expr_std3_wp` directly to MR 128 safe-miss RO specs (`PlugRo2` + `PlugRo3`),
   `UpNameAt`-based `lkEnvIsEntryCleanSpec` & `lkSfEnvFindLocalSpec`, and `RoConstInfo` gates.
2. `plug_checkExprStd3_mr128`: proves total memory safety of `lkSfCheckExprStd3Mr128Spec` over
   ANY `LkTwoZoneExtInv` + `lkEnvLiveMemVerCov`, preserving `H`, `mEnv`, and `F` untouched!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugStd3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp Env.ProofsUpstreamBase
open TypeChecker.EngineWpState (SpecMono lkCps lkCps_mono)
open Accel.Hook.Spec Accel.Hook.ProofGateSpec
open FullWpBadHdr (sf_region_split sf_region_merge)
open FullWpL1Check (sf_region_split_u64s sf_array64_to_region)
open Wp WpDecode
open UnivHeapDen hiding LkHeapDen
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivCanonAxiomsWp (lkSfCheckCanonStd3AxiomRoSpec)
open UnivModeVTotalSafeBase (lkConstInfoToRo)
open UnivModeVTotalSafeRo
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugBridge

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugStd3 leaked arch imports: {arch.toList}"


/-! ## 1. MR 128 `LkSfStd3Specs` Bundle & Monotonicity -/

public section

/-- MR 128 `LkSfDfsScanSpecs` bundle wired directly to `PlugRo2` + `PlugRo3` safe-miss C0 WPs. -/
@[expose] def lkSfDfsScanMr128Specs : LkSfDfsScanSpecs where
  S_enq := lkRoEnqueueCinfoNamesSafeSpec
  S_push := lkRoPushCinfoExprsSafeSpec
  S_cget := lkRoCtorGetSpec
  S_scan := lkRoScanExprStkSafeSpec
  S_pdeps := lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec)

/-- MR 128 `LkSfStd3Specs` bundle wired directly to `PlugRo2` + `PlugRo3` safe-miss C0 WPs and
`UpNameAt`-based `lkEnvIsEntryCleanSpec` + `lkSfEnvFindLocalSpec`. -/
@[expose] def lkSfStd3Mr128Specs : LkSfStd3Specs where
  S_isPtr := lkRoIsPtrSpec
  S_isGnd := lkRoExprIsGroundSpec
  S_cleanValid := lkEnvCleanValidSpec
  S_cget := lkRoCtorGetSpec
  S_isClean := lkEnvIsEntryCleanSpec
  S_mal := c0MheapMallocSpec
  S_free := c0MheapFreeSpec
  S_scan := lkRoScanExprStkSafeSpec
  S_find := lkSfEnvFindLocalSpec
  S_safe := lkRoCinfoIsSafeDeclSpec
  S_cinm := lkCinfoCValFieldSpec 0
  S_neq := lkRoNameEqSafeSpec
  S_tag := lkRoObjTagSpec
  S_canonAx := lkSfCheckCanonStd3AxiomRoSpec
  S_quot := lkRoNameIsStdQuotSafeSpec
  S_scanCi := lkSfDfsScanCinfoSpec lkSfDfsScanMr128Specs

/-- MR 128 zero-mock contract for REAL compiled `lk_sf_check_expr_std3`! -/
@[expose] def lkSfCheckExprStd3Mr128Spec : Spec [i64, i64, i64] [i32] :=
  lkSfCheckExprStd3Spec lkSfStd3Mr128Specs

end

private theorem ps_roExprIsGround_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, h1, h2, hm, h3, hq⟩ | ⟨hdr, d, R, h1, h2, hm, h3, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, h1, h2, hm, h3, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, h1, h2, hm, h3, hi _ _ hq⟩)

private theorem ps_roCinfoIsSafe_mono : SpecMono lkRoCinfoIsSafeDeclSpec :=
  fun _ _ _ _ _ _ ⟨mr, ci, qk, R, h1, h2, hm, hq⟩ hi => ⟨mr, ci, qk, R, h1, h2, hm, hi _ _ hq⟩

private theorem ps_cinfoName_mono : SpecMono (lkCinfoCValFieldSpec 0) :=
  fun _ _ _ _ _ _ ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩

private theorem ps_canonAx_mono : SpecMono lkSfCheckCanonStd3AxiomRoSpec := by
  rintro ⟨ciO, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨mr, hd, R, h1, h2, h3, h4, hm, hq⟩ | ⟨mr, cv, iu, R, h1, hm, hk⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨mr, hd, R, h1, h2, h3, h4, hm, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨mr, cv, iu, R, h1, hm, fun r a b c => hi _ _ (hk r a b c)⟩)

private theorem ps_envCleanValid_mono : SpecMono lkEnvCleanValidSpec := by
  rintro ⟨env, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvCleanValidSpec] at h ⊢
  by_cases h0 : env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, R0, hm0, h1⟩
  refine ⟨up, R0, hm0, ?_⟩
  by_cases hu : up ≠ 0#64; · rw [ite_eq_left hu] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hu] at h1 ⊢; rcases h1 with ⟨qi, R1, hm1, h2⟩
  refine ⟨qi, R1, hm1, ?_⟩
  by_cases hc : (qi &&& 0x100#32) ≠ 0#32
  · rw [ite_eq_left hc] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right hc] at h2 ⊢; exact hi _ _ h2

private theorem ps_envFindEntryState_mono : SpecMono lkEnvFindEntryStateSpec := by
  rintro ⟨p, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvFindEntryStateSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, Ru, hmU, h1⟩
  refine ⟨up, Ru, hmU, ?_⟩
  by_cases hu : up ≠ 0#64; · rw [ite_eq_left hu] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hu] at h1 ⊢; rcases h1 with ⟨es, cap, R1, hm1, h2⟩
  refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hc : cap = 0#64 ∨ es = 0#64; · rw [ite_eq_left hc] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hc] at h2 ⊢
  rcases h2 with ⟨sl, kns, qnm, Rs, hp, hl, hlen, hmS, hup, hmeta, hres⟩
  refine ⟨sl, kns, qnm, Rs, hp, hl, hlen, hmS, hup, hmeta, ?_⟩
  cases hf : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64)) cap.toNat
    with
  | none => rw [hf] at hres; exact hi _ _ hres
  | some j => rw [hf] at hres; exact hi _ _ hres

private theorem ps_envIsEntryClean_mono : SpecMono lkEnvIsEntryCleanSpec := by
  rintro ⟨p, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvIsEntryCleanSpec] at h ⊢
  refine lkCps_mono ps_envCleanValid_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hc : cv = 0#32; · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hc] at h1 ⊢
  refine lkCps_mono ps_envFindEntryState_mono h1 fun ⟨stW, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hb : (stW &&& 0x0000000100000000#64) ≠ 0#64
  · rw [ite_eq_left hb] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right hb] at h2 ⊢; exact hi _ _ h2

private theorem ps_sfEnvFindLocal_mono : SpecMono lkSfEnvFindLocalSpec := by
  rintro ⟨p, env, nm, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfEnvFindLocalSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ nm = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨es, cap, R1, hm1, h1⟩
  refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hc] at h1 ⊢
    rcases h1 with ⟨sl, kns, qnm, Rs, hp, hl, hlen, hmS, hup, hmeta, hres⟩
    refine ⟨sl, kns, qnm, Rs, hp, hl, hlen, hmS, hup, hmeta, ?_⟩
    cases hf : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64)) cap.toNat
      with
    | none => rw [hf] at hres; exact hi _ _ hres
    | some j => rw [hf] at hres; exact hi _ _ hres
  · rw [ite_eq_right hc] at h1 ⊢; exact hi _ _ h1

private theorem ps_roIsPtr_mono : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hi => hi _ _ h

private theorem ps_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h0, hQ⟩ | ⟨h1, hQ⟩ | ⟨hdr, R, h0, h1, hm, hQ⟩
  · exact Or.inl ⟨h0, hi _ _ hQ⟩
  · exact Or.inr (Or.inl ⟨h1, hi _ _ hQ⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, h0, h1, hm, hi _ _ hQ⟩)

private theorem ps_roCtorGet_mono : SpecMono lkRoCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hQ⟩ hi => ⟨v, R, hm, hi _ _ hQ⟩

private theorem ps_seenFind_mono : SpecMono (lkSfSeenFindSpec lkRoNameEqSafeSpec) := by
  have hlp : ∀ xs idx seen nm sl m K1 K2, (∀ r m', K1 r m' → K2 r m') →
      lkSfSeenFindLoopSpec lkRoNameEqSafeSpec seen nm sl idx xs m K1 →
      lkSfSeenFindLoopSpec lkRoNameEqSafeSpec seen nm sl idx xs m K2 := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ _ _ hi h; exact hi _ _ h
    | cons cur rest ih =>
      intro idx seen nm sl m K1 K2 hi ⟨hmc, hstep⟩
      refine ⟨hmc, ?_⟩
      by_cases hxe : cur = nm
      · rw [ite_eq_left hxe] at hstep ⊢; exact hi _ _ hstep
      · rw [ite_eq_right hxe] at hstep ⊢
        refine lkCps_mono lkRoNameEqSafeSpec_mono hstep fun ⟨eq, ⟨⟩⟩ m1 h1 => ?_
        dsimp only at h1 ⊢
        by_cases he : eq ≠ 0#32
        · rw [ite_eq_left he] at h1 ⊢; exact hi _ _ h1
        · rw [ite_eq_right he] at h1 ⊢; exact ih _ _ _ _ _ _ _ hi h1
  rintro ⟨seen, sl, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨xs, h1, h2, h3⟩ hi
  exact ⟨xs, h1, h2, hlp xs 0 seen nm sl m Q1 Q2 hi h3⟩

private theorem ps_dfsPushDeps_mono :
    SpecMono (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec)) := by
  have hlp : ∀ fuel raw vl sl ds k m K1 K2, (∀ r m', K1 r m' → K2 r m') →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec) raw vl fuel sl ds k m K1 →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec) raw vl fuel sl ds k m K2 := by
    intro fuel; induction fuel with
    | zero =>
      intro raw vl sl ds k m K1 K2 hi ⟨h1, oS, oD, Rw, hmw, hk⟩
      exact ⟨h1, oS, oD, Rw, hmw, fun m1 hm1 => hi _ _ (hk m1 hm1)⟩
    | succ f ih =>
      intro raw vl sl ds k m K1 K2 hi h
      dsimp only [lkSfDfsPushLoopSpec] at h ⊢
      by_cases hult : k.ult vl = false
      · rw [ite_eq_left hult] at h ⊢
        rcases h with ⟨oS, oD, Rw, hmw, hk⟩
        exact ⟨oS, oD, Rw, hmw, fun m1 hm1 => hi _ _ (hk m1 hm1)⟩
      rw [ite_eq_right hult] at h ⊢
      rcases h with ⟨dep, Rd, hmd, hsf⟩
      refine ⟨dep, Rd, hmd, lkCps_mono ps_seenFind_mono hsf fun ⟨j, ⟨⟩⟩ m1 h1 => ?_⟩
      dsimp only at h1 ⊢
      by_cases hj : j.ult sl = true
      · rw [ite_eq_left hj] at h1 ⊢; rcases h1 with ⟨st, Rs, hms, hbr⟩
        refine ⟨st, Rs, hms, ?_⟩
        by_cases hs1 : st = 1#64; · rw [ite_eq_left hs1] at hbr ⊢; exact hi _ _ hbr
        rw [ite_eq_right hs1] at hbr ⊢
        by_cases hs0 : st = 0#64
        · rw [ite_eq_left hs0] at hbr ⊢
          by_cases hc : (512#64 : BitVec 64).ule ds = true
          · rw [ite_eq_left hc] at hbr ⊢; exact hi _ _ hbr
          rw [ite_eq_right hc] at hbr ⊢
          rcases hbr with ⟨oK, Rk, hmk, hk2⟩
          exact ⟨oK, Rk, hmk, fun m2 hm2 => ih _ _ _ _ _ _ _ _ hi (hk2 m2 hm2)⟩
        · rw [ite_eq_right hs0] at hbr ⊢; exact ih _ _ _ _ _ _ _ _ hi hbr
      · rw [ite_eq_right hj] at h1 ⊢
        by_cases hc : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
        · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
        rw [ite_eq_right hc] at h1 ⊢
        rcases h1 with ⟨oN, oS, oK, Rn, hmn, hk2⟩
        exact ⟨oN, oS, oK, Rn, hmn, fun m2 hm2 => ih _ _ _ _ _ _ _ _ hi (hk2 m2 hm2)⟩
  rintro ⟨raw, vl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨sl, ds, R0, fuel, hm0, hlp0⟩ hi
  exact ⟨sl, ds, R0, fuel, hm0, hlp fuel raw vl sl ds 0#64 m Q1 Q2 hi hlp0⟩

private theorem ps_dfsScanCinfo_mono : SpecMono (lkSfDfsScanCinfoSpec lkSfDfsScanMr128Specs) := by
  rintro ⟨raw, ci, steps, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ov, Rvl, hmv, hk1⟩ hi
  dsimp only [lkSfDfsScanCinfoSpec, lkSfDfsScanMr128Specs, lkCps] at hk1 ⊢
  refine ⟨ov, Rvl, hmv, fun mC1 hmC1 =>
    lkCps_mono lkRoEnqueueCinfoNamesSafeSpec_mono (hk1 mC1 hmC1) fun ⟨eok, ⟨⟩⟩ mE hE => ?_⟩
  dsimp only at hE ⊢; by_cases he : eok = 0#32; · rw [ite_eq_left he] at hE ⊢; exact hi _ _ hE
  rw [ite_eq_right he] at hE ⊢; rcases hE with ⟨osp, Rsp, hms, hkE1⟩
  refine ⟨osp, Rsp, hms, fun mE1 hmE1 =>
    lkCps_mono lkRoPushCinfoExprsSafeSpec_mono (hkE1 mE1 hmE1) fun ⟨pok, ⟨⟩⟩ mP hP => ?_⟩
  dsimp only at hP ⊢; by_cases hp : pok = 0#32; · rw [ite_eq_left hp] at hP ⊢; exact hi _ _ hP
  rw [ite_eq_right hp] at hP ⊢
  refine lkCps_mono ps_roCtorGet_mono hP fun ⟨v, ⟨⟩⟩ _ hV =>
    lkCps_mono ps_roCtorGet_mono hV fun ⟨cv, ⟨⟩⟩ _ hCv =>
    lkCps_mono ps_roCtorGet_mono hCv fun ⟨lps, ⟨⟩⟩ _ hLp =>
    lkCps_mono lkRoScanExprStkSafeSpec_mono hLp fun ⟨st2, ⟨⟩⟩ mSc ⟨esp2, Re2, hmE2, hbr⟩ =>
      ⟨esp2, Re2, hmE2, ?_⟩
  by_cases hsp : esp2 ≠ 0#64; · rw [ite_eq_left hsp] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsp] at hbr ⊢; rcases hbr with ⟨vl2, Rvl2, hmV2, hpd⟩
  refine ⟨vl2, Rvl2, hmV2, lkCps_mono ps_dfsPushDeps_mono hpd fun ⟨dok, ⟨⟩⟩ mD hD => ?_⟩
  dsimp only at hD ⊢; by_cases hd : dok = 0#32
  · rw [ite_eq_left hd] at hD ⊢; exact hi _ _ hD
  · rw [ite_eq_right hd] at hD ⊢; exact hi _ _ hD

public section

/-- Postcondition monotonicity (`SpecMono`) for `lkSfCheckExprStd3Mr128Spec`. -/
theorem lkSfCheckExprStd3Mr128Spec_mono : SpecMono lkSfCheckExprStd3Mr128Spec := by
  have hSeedM : ∀ fuel raw sl ds k0 m Kf1 Kf2 Kd1 Kd2,
      (∀ m', Kf1 m' → Kf2 m') → (∀ s d m', Kd1 s d m' → Kd2 s d m') →
      lkSfSeedLoopSpec raw fuel sl ds k0 m Kf1 Kd1 →
      lkSfSeedLoopSpec raw fuel sl ds k0 m Kf2 Kd2 := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _ _ _ _ _ _ hkd ⟨vl, Rv, hm, hu, h⟩; exact ⟨vl, Rv, hm, hu, hkd _ _ _ h⟩
    | succ f ih =>
      intro raw sl ds k0 m Kf1 Kf2 Kd1 Kd2 hkf hkd ⟨vl, Rv, hm, hbr⟩
      refine ⟨vl, Rv, hm, ?_⟩
      by_cases hu : k0.ult vl = false; · rw [ite_eq_left hu] at hbr ⊢; exact hkd _ _ _ hbr
      rw [ite_eq_right hu] at hbr ⊢
      by_cases hc : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
      · rw [ite_eq_left hc] at hbr ⊢; exact hkf _ hbr
      rw [ite_eq_right hc] at hbr ⊢
      rcases hbr with ⟨dep, oN, oS, oK, Rd, hmd, hk1⟩
      exact ⟨dep, oN, oS, oK, Rd, hmd, fun m1 hm1 => ih _ _ _ _ _ _ _ _ _ hkf hkd (hk1 m1 hm1)⟩
  have hDfsM : ∀ fuel env raw steps sl ds m Kf1 Kf2, (∀ r m', Kf1 r m' → Kf2 r m') →
      lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw fuel steps sl ds m Kf1 →
      lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw fuel steps sl ds m Kf2 := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _ _ _ _ hi ⟨h0, h1⟩; exact ⟨h0, hi _ _ h1⟩
    | succ f ih =>
      intro env raw steps sl ds m Kf1 Kf2 hi h
      dsimp only [lkSfDfsLoopSpec] at h ⊢
      by_cases hds : ds = 0#64; · rw [ite_eq_left hds] at h ⊢; exact hi _ _ h
      rw [ite_eq_right hds] at h ⊢
      by_cases hst : (65536#64 : BitVec 64).ule steps = true
      · rw [ite_eq_left hst] at h ⊢; exact hi _ _ h
      rw [ite_eq_right hst] at h ⊢
      rcases h with ⟨item, Ri, hmi, hbr⟩; refine ⟨item, Ri, hmi, ?_⟩
      by_cases hhi : (item &&& 0x8000000000000000#64) ≠ 0#64
      · rw [ite_eq_left hhi] at hbr ⊢
        rcases hbr with ⟨oS, Rc, hmc, hk1⟩
        exact ⟨oS, Rc, hmc, fun m1 hm1 => ih _ _ _ _ _ _ _ _ hi (hk1 m1 hm1)⟩
      rw [ite_eq_right hhi] at hbr ⊢; rcases hbr with ⟨st, Rst, hms, hbr2⟩
      refine ⟨st, Rst, hms, ?_⟩
      by_cases hs2 : st = 2#64; · rw [ite_eq_left hs2] at hbr2 ⊢; exact ih _ _ _ _ _ _ _ _ hi hbr2
      rw [ite_eq_right hs2] at hbr2 ⊢
      by_cases hs1 : st = 1#64; · rw [ite_eq_left hs1] at hbr2 ⊢; exact hi _ _ hbr2
      rw [ite_eq_right hs1] at hbr2 ⊢; rcases hbr2 with ⟨nm, Rnm, hmn, hcl⟩
      refine ⟨nm, Rnm, hmn, lkCps_mono ps_envIsEntryClean_mono hcl fun ⟨icl, ⟨⟩⟩ mCl hCl => ?_⟩
      dsimp only at hCl ⊢
      by_cases hic : icl ≠ 0#32
      · rw [ite_eq_left hic] at hCl ⊢; rcases hCl with ⟨oS, Rcl, hmc, hk⟩
        exact ⟨oS, Rcl, hmc, fun m2 hm2 => ih _ _ _ _ _ _ _ _ hi (hk m2 hm2)⟩
      rw [ite_eq_right hic] at hCl ⊢
      refine lkCps_mono ps_sfEnvFindLocal_mono hCl fun ⟨ci, ⟨⟩⟩ mF hF => ?_
      dsimp only at hF ⊢; by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at hF ⊢; exact hi _ _ hF
      rw [ite_eq_right hci] at hF ⊢
      refine lkCps_mono ps_roCinfoIsSafe_mono hF fun ⟨sf, ⟨⟩⟩ mS hS => ?_
      dsimp only at hS ⊢; by_cases hsf : sf = 0#32; · rw [ite_eq_left hsf] at hS ⊢; exact hi _ _ hS
      rw [ite_eq_right hsf] at hS ⊢
      refine lkCps_mono ps_cinfoName_mono hS fun ⟨cnm, ⟨⟩⟩ mCn hCn =>
        lkCps_mono lkRoNameEqSafeSpec_mono hCn fun ⟨neq, ⟨⟩⟩ mEq hEq => ?_
      dsimp only at hEq ⊢; by_cases hne : neq = 0#32
      · rw [ite_eq_left hne] at hEq ⊢; exact hi _ _ hEq
      rw [ite_eq_right hne] at hEq ⊢
      refine lkCps_mono ps_roObjTag_mono hEq fun ⟨ciTag, ⟨⟩⟩ mT hT => ?_
      dsimp only at hT ⊢
      have hAT : ∀ mTag, lkSfDfsAfterTagSpec lkSfStd3Mr128Specs raw (steps + 1#64) sl (ds - 1#64)
            item ci ciTag mTag Kf1 (fun a b c mN =>
              lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw f a b c mN Kf1) →
          lkSfDfsAfterTagSpec lkSfStd3Mr128Specs raw (steps + 1#64) sl (ds - 1#64)
            item ci ciTag mTag Kf2 (fun a b c mN =>
              lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw f a b c mN Kf2) := by
        intro mTag ha
        have hAC : ∀ ds2 mC, lkSfDfsAfterColorSpec lkSfStd3Mr128Specs raw (steps + 1#64) sl ds2 ci
              mC Kf1 (fun a b c mN => lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw f a b c mN Kf1) →
            lkSfDfsAfterColorSpec lkSfStd3Mr128Specs raw (steps + 1#64) sl ds2 ci
              mC Kf2 (fun a b c mN =>
                lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw f a b c mN Kf2) := by
          intro ds2 mC ⟨oS, oD, Rpd, hmp, hk⟩
          refine ⟨oS, oD, Rpd, hmp, fun mPd hmPd =>
            lkCps_mono ps_dfsScanCinfo_mono (hk mPd hmPd) fun ⟨st2, ⟨⟩⟩ mD hD => ?_⟩
          dsimp only at hD ⊢
          by_cases hff : st2 = 0xFFFFFFFFFFFFFFFF#64
          · rw [ite_eq_left hff] at hD ⊢; exact hi _ _ hD
          rw [ite_eq_right hff] at hD ⊢
          rcases hD with ⟨sl', ds', Rr, hmr, hnx⟩
          exact ⟨sl', ds', Rr, hmr, ih _ _ _ _ _ _ _ _ hi hnx⟩
        dsimp only [lkSfDfsAfterTagSpec] at ha ⊢
        by_cases h12 : ciTag = 1#32 ∨ ciTag = 2#32
        · rw [ite_eq_left h12] at ha ⊢
          by_cases hc : (512#64 : BitVec 64).ule (ds - 1#64) = true
          · rw [ite_eq_left hc] at ha ⊢; exact hi _ _ ha
          rw [ite_eq_right hc] at ha ⊢
          rcases ha with ⟨oS, oK, Rgr, hmg, hk⟩
          exact ⟨oS, oK, Rgr, hmg, fun mC hmC => hAC _ _ (hk mC hmC)⟩
        · rw [ite_eq_right h12] at ha ⊢
          rcases ha with ⟨oS, Rbl, hmb, hk⟩
          exact ⟨oS, Rbl, hmb, fun mC hmC => hAC _ _ (hk mC hmC)⟩
      by_cases ht0 : ciTag = 0#32
      · rw [ite_eq_left ht0] at hT ⊢
        refine lkCps_mono ps_canonAx_mono hT fun ⟨axOk, ⟨⟩⟩ mA hA => ?_
        dsimp only at hA ⊢; by_cases hax : axOk = 0#32
        · rw [ite_eq_left hax] at hA ⊢; exact hi _ _ hA
        · rw [ite_eq_right hax] at hA ⊢; exact hAT _ hA
      rw [ite_eq_right ht0] at hT ⊢
      by_cases ht4 : ciTag = 4#32
      · rw [ite_eq_left ht4] at hT ⊢
        refine lkCps_mono lkRoNameIsStdQuotSafeSpec_mono hT fun ⟨qOk, ⟨⟩⟩ mQ hQ => ?_
        dsimp only at hQ ⊢; by_cases hq : qOk = 0#32
        · rw [ite_eq_left hq] at hQ ⊢; exact hi _ _ hQ
        · rw [ite_eq_right hq] at hQ ⊢; exact hAT _ hQ
      · rw [ite_eq_right ht4] at hT ⊢
        refine lkCps_mono lkRoNameIsStdQuotSafeSpec_mono hT fun ⟨isQ, ⟨⟩⟩ mQ hQ => ?_
        dsimp only at hQ ⊢; by_cases hq : isQ ≠ 0#32
        · rw [ite_eq_left hq] at hQ ⊢; exact hi _ _ hQ
        · rw [ite_eq_right hq] at hQ ⊢; exact hAT _ hQ
  rintro ⟨rt, env, proofO, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfCheckExprStd3Mr128Spec, lkSfCheckExprStd3Spec, lkSfStd3Mr128Specs, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, R0, hm0, h1⟩
  refine ⟨up, R0, hm0, ?_⟩
  by_cases hu : up ≠ 0#64; · rw [ite_eq_left hu] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hu] at h1 ⊢
  refine lkCps_mono ps_roIsPtr_mono h1 fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hip] at h1 ⊢
  refine lkCps_mono ps_roExprIsGround_mono h1 fun ⟨ig, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases hig : ig = 0#32; · rw [ite_eq_left hig] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hig] at h2 ⊢
  have hkSlowM : ∀ mS,
      lkCps c0MheapMallocSpec (rt, 13408#64, ()) (fun (raw, ()) m3 =>
        if raw = 0#64 then Q1 (0#32, ()) m3
        else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
          (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆ cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
          ∀ m4, (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
              65536#64 (raw + 3152#64) 128#64 65536#64 ⋆ cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
            lkCps lkRoScanExprStkSafeSpec (raw, 0x00000F0000000000#64, 0#64, ()) (fun (steps0,
              ()) m5 =>
              ∃ esp R5, (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
              if esp ≠ 0#64 then lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 =>
                Q1 (0#32, ()) m6) m5
              else ∃ seedFuel, lkSfSeedLoopSpec raw seedFuel 0#64 0#64 0#64 m5
                (fun mF => lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q1 (0#32, ()) m6) mF)
                (fun sl0 ds0 m6 => ∃ dfsFuel, lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw dfsFuel
                  steps0 sl0 ds0 m6 (fun (ok, ()) mF =>
                    lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q1 (ok, ()) m6) mF))) m4) mS →
      lkCps c0MheapMallocSpec (rt, 13408#64, ()) (fun (raw, ()) m3 =>
        if raw = 0#64 then Q2 (0#32, ()) m3
        else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
          (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆ cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
          ∀ m4, (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
              65536#64 (raw + 3152#64) 128#64 65536#64 ⋆ cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
            lkCps lkRoScanExprStkSafeSpec (raw, 0x00000F0000000000#64, 0#64, ()) (fun (steps0,
              ()) m5 =>
              ∃ esp R5, (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
              if esp ≠ 0#64 then lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 =>
                Q2 (0#32, ()) m6) m5
              else ∃ seedFuel, lkSfSeedLoopSpec raw seedFuel 0#64 0#64 0#64 m5
                (fun mF => lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q2 (0#32, ()) m6) mF)
                (fun sl0 ds0 m6 => ∃ dfsFuel, lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw dfsFuel
                  steps0 sl0 ds0 m6 (fun (ok, ()) mF =>
                    lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 =>
                      Q2 (ok, ()) m6) mF))) m4) mS := by
    intro mS hS
    refine lkCps_mono UnivArenaDriverWpBase.c0MheapMallocSpec_mono_d2 hS fun ⟨raw, ⟨⟩⟩ m3 h3 => ?_
    dsimp only at h3 ⊢; by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hr] at h3 ⊢
    rcases h3 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hm3, hk4⟩
    refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hm3, fun m4 hm4 =>
      lkCps_mono lkRoScanExprStkSafeSpec_mono (hk4 m4 hm4) fun ⟨st0, ⟨⟩⟩ m5 ⟨esp, R5, hm5, hbr⟩ =>
        ⟨esp, R5, hm5, ?_⟩⟩
    have hFrM : ∀ ok mF,
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q1 (ok, ()) m6) mF →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q2 (ok, ()) m6) mF := fun ok mF hF =>
      lkCps_mono UnivArenaDriverWpBase.c0MheapFreeSpec_mono_d2 hF fun _ _ hq => hi _ _ hq
    by_cases hsp : esp ≠ 0#64; · rw [ite_eq_left hsp] at hbr ⊢; exact hFrM 0#32 m5 hbr
    rw [ite_eq_right hsp] at hbr ⊢; rcases hbr with ⟨sf, hseed⟩
    exact ⟨sf, hSeedM sf raw 0#64 0#64 0#64 m5 _ _ _ _ (hFrM 0#32)
      (fun sl0 ds0 m6 ⟨df, hdfs⟩ => ⟨df, hDfsM df env raw st0 sl0 ds0 m6 _ _ (fun ⟨ok, ⟨⟩⟩ =>
        hFrM ok) hdfs⟩)
      hseed⟩
  refine lkCps_mono ps_envCleanValid_mono h2 fun ⟨cv, ⟨⟩⟩ m2a h2a => ?_
  dsimp only at h2a ⊢; by_cases hcv : cv = 0#32
  · rw [ite_eq_left hcv] at h2a ⊢; exact hkSlowM _ h2a
  rw [ite_eq_right hcv] at h2a ⊢
  refine lkCps_mono ps_roObjTag_mono h2a fun ⟨ptg, ⟨⟩⟩ m2b h2b => ?_
  dsimp only at h2b ⊢; by_cases hpt : ptg ≠ 4#32
  · rw [ite_eq_left hpt] at h2b ⊢; exact hkSlowM _ h2b
  rw [ite_eq_right hpt] at h2b ⊢
  refine lkCps_mono ps_roCtorGet_mono h2b fun ⟨pus, ⟨⟩⟩ m2c h2c => ?_
  dsimp only at h2c ⊢; by_cases hpu : pus ≠ 1#64
  · rw [ite_eq_left hpu] at h2c ⊢; exact hkSlowM _ h2c
  rw [ite_eq_right hpu] at h2c ⊢
  refine lkCps_mono ps_roCtorGet_mono h2c fun ⟨pnm, ⟨⟩⟩ m2d h2d =>
    lkCps_mono ps_envIsEntryClean_mono h2d fun ⟨icl, ⟨⟩⟩ m2e h2e => ?_
  dsimp only at h2e ⊢; by_cases hic : icl ≠ 0#32
  · rw [ite_eq_left hic] at h2e ⊢; exact hi _ _ h2e
  · rw [ite_eq_right hic] at h2e ⊢; exact hkSlowM _ h2e

end


/-! ## 2. Private MR 128 Scratch, Seed, & 3-Color DFS Helpers -/

private def PsDfsInv (H : LkHeapMap) (mOk mBad : Mem 64)
    (sl ds : BitVec 64) (snA ssA dsA : List (BitVec 64)) : Prop :=
  snA.length = 256 ∧ ssA.length = 256 ∧ dsA.length = 512 ∧
  sl.toNat ≤ 256 ∧ ds.toNat ≤ 512 ∧
  (∀ i, i < sl.toNat → ∀ (hi : i < snA.length), PlugRoName H mOk mBad (snA[i]'hi)) ∧
  (∀ i, i < ds.toNat → ∀ (hi : i < dsA.length),
    ((dsA[i]'hi) &&& 0x7FFFFFFFFFFFFFFF#64).toNat < sl.toNat)

private theorem ps_array64_get {a : BitVec 64} {vs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < vs.length) (hm : (array64 a vs ⋆ R) m) :
    ∃ R', (cell64 (a + BitVec.ofNat 64 (i * 8)) (vs[i]'hi) ⋆ R') m ∧
      ∀ v' m', (cell64 (a + BitVec.ofNat 64 (i * 8)) v' ⋆ R') m' →
        (array64 a (vs.set i v') ⋆ R) m' := by
  induction i generalizing a vs R with
  | zero =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      simp only [array64] at hm
      exact ⟨array64 (a + 8#64) tl ⋆ R,
        by rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; fperm hm,
        fun v' m' hm' => by
          rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm'
          simp only [List.set_cons_zero, array64]; fperm hm'⟩
  | succ k ih =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      simp only [array64] at hm
      obtain ⟨R', hm', hRep⟩ := ih (a := a + 8#64) (vs := tl) (R := cell64 a v ⋆ R)
        (by simpa using hi) (by fperm hm)
      have hoff : a + 8#64 + BitVec.ofNat 64 (k * 8) = a + BitVec.ofNat 64 ((k + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.add_comm]
      rw [hoff] at hm'
      exact ⟨R', hm', fun v' m' hm'' => by
        rw [← hoff] at hm''; have h1 := hRep v' m' hm''
        simp only [List.set_cons_succ, array64]; fperm h1⟩

private theorem ps_bv64_mul8 (x : BitVec 64) (h : x.toNat * 8 < 2 ^ 64) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h]

private theorem ps_and7fff_lt (x : BitVec 64) (h : x.toNat ≤ 256) :
    (x &&& 0x7FFFFFFFFFFFFFFF#64).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 63 := by omega
  have h1 : x &&& 0x7FFFFFFFFFFFFFFF#64 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  rw [h1]

private theorem ps_array64_split {a : BitVec 64} {vs : List (BitVec 64)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < vs.length) (hm : (array64 a vs ⋆ R) m) :
    ∃ R_arr : Mem 64 → Prop,
      (cell64 (a + BitVec.ofNat 64 (i * 8)) (vs[i]'hi) ⋆ R_arr ⋆ R) m ∧
      ∀ (v' : BitVec 64) (m' : Mem 64) (R2 : Mem 64 → Prop),
        (cell64 (a + BitVec.ofNat 64 (i * 8)) v' ⋆ R_arr ⋆ R2) m' →
        (array64 a (vs.set i v') ⋆ R2) m' := by
  induction i generalizing a vs R with
  | zero =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      simp only [array64] at hm
      exact ⟨array64 (a + 8#64) tl,
        by rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; fperm hm,
        fun v' m' R2 hm' => by
          rw [Nat.zero_mul, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm'
          simp only [List.set_cons_zero, array64]; fperm hm'⟩
  | succ k ih =>
    cases vs with
    | nil => simp at hi
    | cons v tl =>
      simp only [array64] at hm
      obtain ⟨R_arr, hm', hRep⟩ := ih (a := a + 8#64) (vs := tl) (R := cell64 a v ⋆ R)
        (by simpa using hi) (by fperm hm)
      have hoff : a + 8#64 + BitVec.ofNat 64 (k * 8) = a + BitVec.ofNat 64 ((k + 1) * 8) := by
        rw [BitVec.add_assoc]; congr 1
        rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.add_comm]
      rw [hoff] at hm'
      exact ⟨cell64 a v ⋆ R_arr, by fperm hm', fun v' m' R2 hm'' => by
        have h1 := hRep v' m' (cell64 a v ⋆ R2) (by rw [hoff]; fperm hm'')
        simp only [List.set_cons_succ, array64]; fperm h1⟩

private theorem ps_array64_to_region {a : BitVec 64} {vs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : vs.length * 8 ≤ 2 ^ 64)
    (hm : (array64 a vs ⋆ R) m) : (region a (vs.length * 8) ⋆ R) m :=
  sf_array64_to_region hfit hm

private theorem ps_seed_loop {H : LkHeapMap} {mOk mBad : Mem 64} {raw vl0 : BitVec 64}
    {visA : List (BitVec 64)} {FRest : Mem 64 → Prop}
    {K_fail : Mem 64 → Prop} {K_done : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hvisL : visA.length = 128) (hVis : PlugVisOk H mOk mBad visA vl0.toNat)
    (hOnFail : ∀ snA ssA dsA m', snA.length = 256 → ssA.length = 256 → dsA.length = 512 →
      (Eq mOk ⋆ Eq mBad ⋆ cell64 (raw + 40#64) vl0 ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆ FRest) m' → K_fail m')
    (hOnDone : ∀ sl ds snA ssA dsA m', PsDfsInv H mOk mBad sl ds snA ssA dsA →
      (Eq mOk ⋆ Eq mBad ⋆ cell64 (raw + 40#64) vl0 ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆ FRest) m' → K_done sl ds m') :
    ∀ (fuel : Nat) (sl ds k0 : BitVec 64) (snA ssA dsA : List (BitVec 64)) (m : Mem 64),
      vl0.toNat - k0.toNat ≤ fuel → k0.toNat ≤ vl0.toNat →
      PsDfsInv H mOk mBad sl ds snA ssA dsA →
      (Eq mOk ⋆ Eq mBad ⋆ cell64 (raw + 40#64) vl0 ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆ FRest) m →
      lkSfSeedLoopSpec raw fuel sl ds k0 m K_fail K_done := by
  intro fuel; induction fuel with
  | zero =>
    intro sl ds k0 snA ssA dsA m hf hkLe hInv hm
    refine ⟨vl0, _, by fperm hm, by unfold BitVec.ult; simp; omega,
      hOnDone sl ds snA ssA dsA m hInv hm⟩
  | succ f ih =>
    intro sl ds k0 snA ssA dsA m hf hkLe hInv hm
    rcases hInv with ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk, hDsOk⟩
    refine ⟨vl0, _, by fperm hm, ?_⟩
    by_cases hkGe : vl0.toNat ≤ k0.toNat
    · rw [ite_eq_left (by unfold BitVec.ult; simp; omega)]
      exact hOnDone sl ds snA ssA dsA m ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk, hDsOk⟩ hm
    rw [ite_eq_right (by unfold BitVec.ult; simp; omega)]
    by_cases hcap : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
    · rw [ite_eq_left hcap]; exact hOnFail snA ssA dsA m hsnL hssL hdsL hm
    rw [ite_eq_right hcap]
    have ⟨hc1, hc2⟩ := not_or.mp hcap
    have hslLt : sl.toNat < 256 := by
      simp only [BitVec.ule, decide_eq_true_eq,
        show (256#64 : BitVec 64).toNat = 256 from rfl] at hc1
      omega
    have hdsLt : ds.toNat < 512 := by
      simp only [BitVec.ule, decide_eq_true_eq,
        show (512#64 : BitVec 64).toNat = 512 from rfl] at hc2
      omega
    have hkVis : k0.toNat < visA.length := by have := hVis.1; omega
    obtain ⟨R1, hm1, hRep1⟩ :=
      ps_array64_split hkVis (by fperm hm : (array64 (raw + 2128#64) visA ⋆ _) m)
    obtain ⟨R2, hm2, hRep2⟩ := ps_array64_split (i := sl.toNat) (by omega)
      (by fperm hm1 : (array64 (raw + 5200#64) snA ⋆ _) m)
    obtain ⟨R3, hm3, hRep3⟩ := ps_array64_split (i := sl.toNat) (by omega)
      (by fperm hm2 : (array64 (raw + 7248#64) ssA ⋆ _) m)
    obtain ⟨R4, hm4, hRep4⟩ := ps_array64_split (i := ds.toNat) (by omega)
      (by fperm hm3 : (array64 (raw + 9296#64) dsA ⋆ _) m)
    rw [← ps_bv64_mul8 k0 (by omega), ← ps_bv64_mul8 sl (by omega), ← ps_bv64_mul8 ds (by omega)]
      at hm4
    refine ⟨visA[k0.toNat]'hkVis, snA[sl.toNat]'(by omega), ssA[sl.toNat]'(by omega),
      dsA[ds.toNat]'(by omega), _, by fperm hm4, fun m1 hm1' => ?_⟩
    rw [ps_bv64_mul8 k0 (by omega), ps_bv64_mul8 sl (by omega), ps_bv64_mul8 ds (by omega)] at hm1'
    have hA4 := hRep4 sl m1 _ (by fperm hm1')
    have hA3 := hRep3 0#64 m1 _ (by fperm hA4)
    have hA2 := hRep2 (visA[k0.toNat]'hkVis) m1 _ (by fperm hA3)
    have hA1 := hRep1 (visA[k0.toNat]'hkVis) m1 _ (by fperm hA2)
    rw [List.set_getElem_self] at hA1
    have hsl1 : (sl + 1#64).toNat = sl.toNat + 1 := by bv_omega
    have hds1 : (ds + 1#64).toNat = ds.toNat + 1 := by bv_omega
    have hk1 : (k0 + 1#64).toNat = k0.toNat + 1 := by have := vl0.isLt; bv_omega
    refine ih (sl + 1#64) (ds + 1#64) (k0 + 1#64) (snA.set sl.toNat (visA[k0.toNat]'hkVis))
      (ssA.set sl.toNat 0#64) (dsA.set ds.toNat sl) m1 (by omega) (by omega) ?_ (by fperm hA1)
    refine ⟨by simp [hsnL], by simp [hssL], by simp [hdsL], by omega, by omega, ?_, ?_⟩
    · intro i hi hiL
      by_cases hie : i = sl.toNat
      · subst hie; rw [List.getElem_set_self]; exact hVis.2 k0.toNat (by omega) hkVis
      · rw [List.getElem_set_ne (Ne.symm hie)]
        exact hSnOk i (by omega) (by rw [List.length_set] at hiL; exact hiL)
    · intro i hi hiL
      by_cases hie : i = ds.toNat
      · subst hie; rw [List.getElem_set_self, ps_and7fff_lt sl (by omega)]; omega
      · rw [List.getElem_set_ne (Ne.symm hie)]
        have := hDsOk i (by omega) (by rw [List.length_set] at hiL; exact hiL); omega

private theorem ps_seen_find {H : LkHeapMap} {mOk mBad m : Mem 64} {seen sl nmP : BitVec 64}
    {snA : List (BitVec 64)} {R : Mem 64 → Prop} {K : Post [i64]}
    (hsnL : snA.length = 256) (hslLe : sl.toNat ≤ 256)
    (hSnOk : ∀ i, i < sl.toNat → ∀ (hi : i < snA.length), PlugRoName H mOk mBad (snA[i]'hi))
    (hNmOk : PlugRoName H mOk mBad nmP)
    (hm : (Eq mOk ⋆ Eq mBad ⋆ array64 seen snA ⋆ R) m)
    (hK : ∀ j : BitVec 64, (j.ult sl = true → j.toNat < sl.toNat) → K (j, ()) m) :
    lkCps (lkSfSeenFindSpec lkRoNameEqSafeSpec) (seen, sl, nmP, ()) K m := by
  refine ⟨snA.take sl.toNat, by rw [List.length_take]; omega, by omega, ?_⟩
  have hlp : ∀ (n idx : Nat), sl.toNat - idx ≤ n → idx ≤ sl.toNat →
      lkSfSeenFindLoopSpec lkRoNameEqSafeSpec seen nmP sl idx ((snA.take sl.toNat).drop idx) m
        K := by
    intro n; induction n with
    | zero =>
      intro idx hi _
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      exact hK sl (by unfold BitVec.ult; simp)
    | succ f ih =>
      intro idx hi hle
      by_cases hlt : idx < sl.toNat
      · have hltT : idx < (snA.take sl.toNat).length := by rw [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hltT]
        have hEq : (snA.take sl.toNat)[idx]'hltT = snA[idx]'(by omega) := List.getElem_take
        rw [hEq]
        obtain ⟨R1, hm1, _⟩ := ps_array64_get (i := idx) (by omega)
          (by fperm hm : (array64 seen snA ⋆ _) m)
        refine ⟨⟨R1, hm1⟩, ?_⟩
        by_cases hxe : snA[idx]'(by omega) = nmP
        · rw [ite_eq_left hxe]
          exact hK (BitVec.ofNat 64 idx) (fun _ => by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt)
        · rw [ite_eq_right hxe]
          refine ⟨H, mOk, mBad, array64 seen snA ⋆ R, hSnOk idx hlt (by omega), hNmOk,
            by fperm hm, fun r hr => ?_⟩
          dsimp only
          rcases hr with rfl | rfl
          · rw [ite_eq_right (by intro h; exact h rfl)]; exact ih (idx + 1) (by omega) (by omega)
          · rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
            exact hK (BitVec.ofNat 64 idx) (fun _ => by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlt)
      · rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
        exact hK sl (by unfold BitVec.ult; simp)
  exact hlp sl.toNat 0 (by omega) (Nat.zero_le _)

private theorem ps_push_deps {H : LkHeapMap} {mOk mBad : Mem 64} {raw vl0 : BitVec 64}
    {visA : List (BitVec 64)} {FRest : Mem 64 → Prop} {K : Post [i32]}
    (hvisL : visA.length = 128) (hVis : PlugVisOk H mOk mBad visA vl0.toNat)
    (hOut : ∀ (ok : BitVec 32) (sl' ds' sdS' sdD' : BitVec 64)
        (snA' ssA' dsA' : List (BitVec 64)) (m' : Mem 64),
      PsDfsInv H mOk mBad sl' ds' snA' ssA' dsA' →
      (ok ≠ 0#32 → sdS' = sl' ∧ sdD' = ds') →
      (Eq mOk ⋆ Eq mBad ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) snA' ⋆ array64 (raw + 7248#64) ssA' ⋆
       array64 (raw + 9296#64) dsA' ⋆
       cell64 (raw + 13392#64) sdS' ⋆ cell64 (raw + 13400#64) sdD' ⋆ FRest) m' →
      K (ok, ()) m') :
    ∀ (sl0 ds0 : BitVec 64) (snA0 ssA0 dsA0 : List (BitVec 64)) (m0 : Mem 64),
      PsDfsInv H mOk mBad sl0 ds0 snA0 ssA0 dsA0 →
      (Eq mOk ⋆ Eq mBad ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) snA0 ⋆ array64 (raw + 7248#64) ssA0 ⋆
       array64 (raw + 9296#64) dsA0 ⋆
       cell64 (raw + 13392#64) sl0 ⋆ cell64 (raw + 13400#64) ds0 ⋆ FRest) m0 →
      lkCps (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec)) (raw, vl0, ()) K m0 := by
  intro sl0 ds0 snA0 ssA0 dsA0 m0 hInv0 hm0
  refine ⟨sl0, ds0, _, vl0.toNat, by fperm hm0, ?_⟩
  have hlp : ∀ (fuel : Nat) (sl ds k : BitVec 64) (snA ssA dsA : List (BitVec 64))
      (sdS sdD : BitVec 64) (m : Mem 64),
      vl0.toNat - k.toNat ≤ fuel → k.toNat ≤ vl0.toNat →
      PsDfsInv H mOk mBad sl ds snA ssA dsA →
      (Eq mOk ⋆ Eq mBad ⋆ array64 (raw + 2128#64) visA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆
       cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆ FRest) m →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSafeSpec) raw vl0 fuel sl ds k m K := by
    intro fuel; induction fuel with
    | zero =>
      intro sl ds k snA ssA dsA sdS sdD m hf hkLe hInv hm
      refine ⟨by unfold BitVec.ult; simp; omega, sdS, sdD, _, by fperm hm, fun m1 hm1 =>
        hOut 1#32 sl ds sl ds snA ssA dsA m1 hInv (fun _ => ⟨rfl, rfl⟩) (by fperm hm1)⟩
    | succ f ih =>
      intro sl ds k snA ssA dsA sdS sdD m hf hkLe hInv hm
      dsimp only [lkSfDfsPushLoopSpec]
      by_cases hkGe : vl0.toNat ≤ k.toNat
      · rw [ite_eq_left (by unfold BitVec.ult; simp; omega)]
        exact ⟨sdS, sdD, _, by fperm hm, fun m1 hm1 =>
          hOut 1#32 sl ds sl ds snA ssA dsA m1 hInv (fun _ => ⟨rfl, rfl⟩) (by fperm hm1)⟩
      rw [ite_eq_right (by unfold BitVec.ult; simp; omega)]
      rcases hInv with ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk, hDsOk⟩
      have hkVis : k.toNat < visA.length := by have := hVis.1; omega
      have hk1 : (k + 1#64).toNat = k.toNat + 1 := by have := vl0.isLt; bv_omega
      obtain ⟨R1, hm1, hRep1⟩ :=
        ps_array64_get hkVis (by fperm hm : (array64 (raw + 2128#64) visA ⋆ _) m)
      rw [← ps_bv64_mul8 k (by omega)] at hm1
      refine ⟨visA[k.toNat]'hkVis, R1, hm1, ?_⟩
      refine ps_seen_find hsnL hslLe hSnOk (hVis.2 k.toNat (by omega) hkVis) (by fperm hm) fun j
        hjLt => ?_
      dsimp only
      by_cases hj : j.ult sl = true
      · rw [ite_eq_left hj]; have hjNat := hjLt hj
        obtain ⟨Rss, hmSs, _⟩ := ps_array64_get (i := j.toNat) (by omega)
          (by fperm hm : (array64 (raw + 7248#64) ssA ⋆ _) m)
        rw [← ps_bv64_mul8 j (by omega)] at hmSs
        refine ⟨ssA[j.toNat]'(by omega), Rss, hmSs, ?_⟩
        by_cases hs1 : ssA[j.toNat]'(by omega) = 1#64
        · rw [ite_eq_left hs1]
          exact hOut 0#32 sl ds sdS sdD snA ssA dsA m ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk, hDsOk⟩
            (fun h => absurd rfl h) hm
        rw [ite_eq_right hs1]
        by_cases hs0 : ssA[j.toNat]'(by omega) = 0#64
        · rw [ite_eq_left hs0]
          by_cases hcap : (512#64 : BitVec 64).ule ds = true
          · rw [ite_eq_left hcap]
            exact hOut 0#32 sl ds sdS sdD snA ssA dsA m ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk,
              hDsOk⟩
              (fun h => absurd rfl h) hm
          rw [ite_eq_right hcap]
          have hdsLt : ds.toNat < 512 := by
            simp only [BitVec.ule, decide_eq_true_eq,
              show (512#64 : BitVec 64).toNat = 512 from rfl] at hcap
            omega
          obtain ⟨Rds, hmDs, hRepDs⟩ := ps_array64_get (i := ds.toNat) (by omega)
            (by fperm hm : (array64 (raw + 9296#64) dsA ⋆ _) m)
          rw [← ps_bv64_mul8 ds (by omega)] at hmDs
          refine ⟨dsA[ds.toNat]'(by omega), Rds, hmDs, fun m2 hm2 => ?_⟩
          rw [ps_bv64_mul8 ds (by omega)] at hm2
          have hAD := hRepDs j m2 hm2
          have hds1 : (ds + 1#64).toNat = ds.toNat + 1 := by bv_omega
          refine ih sl (ds + 1#64) (k + 1#64) snA ssA (dsA.set ds.toNat j) sdS sdD m2
            (by omega) (by omega) ⟨hsnL, hssL, by simp [hdsL], hslLe, by omega, hSnOk,
              ?_⟩ (by fperm hAD)
          intro i hi hiL
          by_cases hie : i = ds.toNat
          · subst hie; rw [List.getElem_set_self, ps_and7fff_lt j (by omega)]; exact hjNat
          · rw [List.getElem_set_ne (Ne.symm hie)]
            exact hDsOk i (by omega) (by rw [List.length_set] at hiL; exact hiL)
        · rw [ite_eq_right hs0]
          exact ih sl ds (k + 1#64) snA ssA dsA sdS sdD m (by omega) (by omega)
            ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk, hDsOk⟩ hm
      · rw [ite_eq_right hj]
        by_cases hcap : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
        · rw [ite_eq_left hcap]
          exact hOut 0#32 sl ds sdS sdD snA ssA dsA m ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk, hDsOk⟩
            (fun h => absurd rfl h) hm
        rw [ite_eq_right hcap]
        have ⟨hc1, hc2⟩ := not_or.mp hcap
        have hslLt : sl.toNat < 256 := by
          simp only [BitVec.ule, decide_eq_true_eq,
            show (256#64 : BitVec 64).toNat = 256 from rfl] at hc1
          omega
        have hdsLt : ds.toNat < 512 := by
          simp only [BitVec.ule, decide_eq_true_eq,
            show (512#64 : BitVec 64).toNat = 512 from rfl] at hc2
          omega
        obtain ⟨R2, hm2, hRep2⟩ := ps_array64_split (i := sl.toNat) (by omega)
          (by fperm hm : (array64 (raw + 5200#64) snA ⋆ _) m)
        obtain ⟨R3, hm3, hRep3⟩ := ps_array64_split (i := sl.toNat) (by omega)
          (by fperm hm2 : (array64 (raw + 7248#64) ssA ⋆ _) m)
        obtain ⟨R4, hm4, hRep4⟩ := ps_array64_split (i := ds.toNat) (by omega)
          (by fperm hm3 : (array64 (raw + 9296#64) dsA ⋆ _) m)
        rw [← ps_bv64_mul8 sl (by omega), ← ps_bv64_mul8 ds (by omega)] at hm4
        refine ⟨snA[sl.toNat]'(by omega), ssA[sl.toNat]'(by omega), dsA[ds.toNat]'(by omega), _,
          by fperm hm4, fun m2 hm2' => ?_⟩
        rw [ps_bv64_mul8 sl (by omega), ps_bv64_mul8 ds (by omega)] at hm2'
        have hA4 := hRep4 sl m2 _ (by fperm hm2')
        have hA3 := hRep3 0#64 m2 _ (by fperm hA4)
        have hA2 := hRep2 (visA[k.toNat]'hkVis) m2 _ (by fperm hA3)
        have hsl1 : (sl + 1#64).toNat = sl.toNat + 1 := by bv_omega
        have hds1 : (ds + 1#64).toNat = ds.toNat + 1 := by bv_omega
        refine ih (sl + 1#64) (ds + 1#64) (k + 1#64) (snA.set sl.toNat (visA[k.toNat]'hkVis))
          (ssA.set sl.toNat 0#64) (dsA.set ds.toNat sl) sdS sdD m2 (by omega) (by omega)
          ⟨by simp [hsnL], by simp [hssL], by simp [hdsL], by omega, by omega, ?_,
            ?_⟩ (by fperm hA2)
        · intro i hi hiL
          by_cases hie : i = sl.toNat
          · subst hie; rw [List.getElem_set_self]; exact hVis.2 k.toNat (by omega) hkVis
          · rw [List.getElem_set_ne (Ne.symm hie)]
            exact hSnOk i (by omega) (by rw [List.length_set] at hiL; exact hiL)
        · intro i hi hiL
          by_cases hie : i = ds.toNat
          · subst hie; rw [List.getElem_set_self, ps_and7fff_lt sl (by omega)]; omega
          · rw [List.getElem_set_ne (Ne.symm hie)]
            have := hDsOk i (by omega) (by rw [List.length_set] at hiL; exact hiL); omega
  exact hlp vl0.toNat sl0 ds0 0#64 snA0 ssA0 dsA0 sl0 ds0 m0 (by simp) (Nat.zero_le _) hInv0 hm0

private theorem ps_liveCtor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
  · cases hp

private theorem ps_roArr0 {mObj : Mem 64} {p a : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (a :: tl)) : RoCell64 mObj (p + 8#64) a := by
  rcases h with ⟨R, hm⟩; simp only [array64] at hm; exact ⟨_, by fperm hm⟩

private theorem ps_roArr1 {mObj : Mem 64} {p a b : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (a :: b :: tl)) : RoCell64 mObj (p + 16#64) b := by
  rcases h with ⟨R, hm⟩; simp only [array64, BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩

private theorem ps_dfs_loop {H : LkHeapMap} {mOk mBad : Mem 64} {env raw : BitVec 64}
    {FRest : Mem 64 → Prop} {K_fin : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hEnvIsClean : ∀ (nmP : BitVec 64) (mX : Mem 64) (P : Mem 64 → Prop),
      PlugRoName H mOk mBad nmP → (Eq mOk ⋆ Eq mBad ⋆ P ⋆ FRest) mX →
      ∀ (K : Post [i32]), (∀ icl, (icl = 0#32 ∨ icl = 1#32) → K (icl, ()) mX) →
      lkCps lkEnvIsEntryCleanSpec (0#64, env, nmP, ()) K mX)
    (hEnvFind : ∀ (nmP : BitVec 64) (mX : Mem 64) (P : Mem 64 → Prop),
      PlugRoName H mOk mBad nmP → (Eq mOk ⋆ Eq mBad ⋆ P ⋆ FRest) mX →
      ∀ (K : Post [i64]), K (0#64, ()) mX →
      (∀ ciP (ciVal : LkConstInfo), LiveCInfoIn H ciP ciVal →
        LiveCInfoIn (lkHeapGoodMpz H) ciP ciVal → K (ciP, ()) mX) →
      lkCps lkSfEnvFindLocalSpec (0#64, env, nmP, ()) K mX)
    (hFree : ∀ (ok : BitVec 32) (espA vlA : BitVec 64)
        (stkA visA wlA snA ssA dsA : List (BitVec 64)) (sdS sdD : BitVec 64) (mX : Mem 64),
      stkA.length = 256 → visA.length = 128 → wlA.length = 256 →
      snA.length = 256 → ssA.length = 256 → dsA.length = 512 →
      (Eq mOk ⋆ Eq mBad ⋆
       proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
         (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆
       FRest) mX → K_fin (ok, ()) mX) :
    ∀ (fuel : Nat) (steps sl ds espA vlA sdS sdD : BitVec 64)
      (stkA visA wlA snA ssA dsA : List (BitVec 64)) (m : Mem 64),
      steps.toNat ≤ 65536 → 65537 - steps.toNat ≤ fuel →
      stkA.length = 256 → visA.length = 128 → wlA.length = 256 →
      PsDfsInv H mOk mBad sl ds snA ssA dsA →
      (Eq mOk ⋆ Eq mBad ⋆
       proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
         (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
       array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
       array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆
       FRest) m →
      lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw fuel steps sl ds m K_fin := by
  intro fuel; induction fuel with
  | zero => intro steps _ _ _ _ _ _ _ _ _ _ _ _ _ hst hf; omega
  | succ f ih =>
    intro steps sl ds espA vlA sdS sdD stkA visA wlA snA ssA dsA m hst hf hstkL hvisL hwlL hInv hm
    dsimp only [lkSfDfsLoopSpec]
    rcases hInv with ⟨hsnL, hssL, hdsL, hslLe, hdsLe, hSnOk, hDsOk⟩
    by_cases hds0 : ds = 0#64
    · rw [ite_eq_left hds0]
      exact hFree 1#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL hdsL
        hm
    rw [ite_eq_right hds0]
    by_cases hstGe : (65536#64 : BitVec 64).ule steps = true
    · rw [ite_eq_left hstGe]
      exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL hdsL
        hm
    rw [ite_eq_right hstGe]
    have hstLt : steps.toNat < 65536 := by
      simp only [BitVec.ule, decide_eq_true_eq,
        show (65536#64 : BitVec 64).toNat = 65536 from rfl] at hstGe
      omega
    have hst1 : (steps + 1#64).toNat = steps.toNat + 1 := by bv_omega
    have hdsPos : 0 < ds.toNat := by
      have : ds.toNat ≠ 0 := fun h => hds0 (BitVec.eq_of_toNat_eq h); omega
    have hds1 : (ds - 1#64).toNat = ds.toNat - 1 := by bv_omega
    have hInvPop : PsDfsInv H mOk mBad sl (ds - 1#64) snA ssA dsA :=
      ⟨hsnL, hssL, hdsL, hslLe, by omega, hSnOk, fun i hi hiL => hDsOk i (by omega) hiL⟩
    obtain ⟨Ri, hmi, _⟩ := ps_array64_get (i := (ds - 1#64).toNat) (by omega)
      (by fperm hm : (array64 (raw + 9296#64) dsA ⋆ _) m)
    rw [← ps_bv64_mul8 (ds - 1#64) (by omega)] at hmi
    let item := dsA[(ds - 1#64).toNat]'(by omega)
    have hItemBnd : (item &&& 0x7FFFFFFFFFFFFFFF#64).toNat < sl.toNat :=
      hDsOk (ds - 1#64).toNat (by omega) (by omega)
    refine ⟨item, Ri, hmi, ?_⟩
    by_cases hhi : (item &&& 0x8000000000000000#64) ≠ 0#64
    · rw [ite_eq_left hhi]
      let cidx := item &&& 0x7FFFFFFFFFFFFFFF#64
      have hcidxLt : cidx.toNat < sl.toNat := hItemBnd
      obtain ⟨Rc, hmc, hRepC⟩ := ps_array64_get (i := cidx.toNat) (by omega)
        (by fperm hm : (array64 (raw + 7248#64) ssA ⋆ _) m)
      rw [← ps_bv64_mul8 cidx (by omega)] at hmc
      refine ⟨ssA[cidx.toNat]'(by omega), Rc, hmc, fun m1 hm1 => ?_⟩
      rw [ps_bv64_mul8 cidx (by omega)] at hm1
      exact ih (steps + 1#64) sl (ds - 1#64) espA vlA sdS sdD stkA visA wlA snA
        (ssA.set cidx.toNat 2#64) dsA m1 (by omega) (by omega) hstkL hvisL hwlL
        ⟨hsnL, by simp [hssL], hdsL, hslLe, by omega, hSnOk, fun i hi hiL => hDsOk i (by omega) hiL⟩
        (by have h1 := hRepC 2#64 m1 hm1; fperm h1)
    rw [ite_eq_right hhi]
    have hItemEq : item &&& 0x7FFFFFFFFFFFFFFF#64 = item := by
      have h0 : item &&& 0x8000000000000000#64 = 0#64 := Classical.not_not.mp hhi
      apply BitVec.eq_of_toNat_eq
      have : item.toNat < 2 ^ 63 := by
        have hlt := item.isLt
        have hbit : (item &&& 0x8000000000000000#64).toNat = 0 := by rw [h0]; rfl
        rw [BitVec.toNat_and,
          show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 by decide] at hbit
        rcases Nat.lt_or_ge item.toNat (2 ^ 63) with h | hge'
        · exact h
        · exfalso
          have htb := Nat.testBit_and item.toNat (2 ^ 63) 63
          rw [hbit] at htb
          have ht1 : item.toNat.testBit 63 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
          have ht2 : (2 ^ 63 : Nat).testBit 63 = true := by decide
          rw [ht1, ht2] at htb; simp at htb
      rw [BitVec.toNat_and, show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
    have hItemLt : item.toNat < sl.toNat := by rwa [hItemEq] at hItemBnd
    obtain ⟨Rst, hmst, hRepSt⟩ := ps_array64_get (i := item.toNat) (by omega)
      (by fperm hm : (array64 (raw + 7248#64) ssA ⋆ _) m)
    rw [← ps_bv64_mul8 item (by omega)] at hmst
    refine ⟨ssA[item.toNat]'(by omega), Rst, hmst, ?_⟩
    by_cases hs2 : ssA[item.toNat]'(by omega) = 2#64
    · rw [ite_eq_left hs2]
      exact ih (steps + 1#64) sl (ds - 1#64) espA vlA sdS sdD stkA visA wlA snA ssA dsA m
        (by omega) (by omega) hstkL hvisL hwlL hInvPop hm
    rw [ite_eq_right hs2]
    by_cases hs1 : ssA[item.toNat]'(by omega) = 1#64
    · rw [ite_eq_left hs1]
      exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL hdsL
        hm
    rw [ite_eq_right hs1]
    obtain ⟨Rnm, hmnm, _⟩ := ps_array64_get (i := item.toNat) (by omega)
      (by fperm hm : (array64 (raw + 5200#64) snA ⋆ _) m)
    rw [← ps_bv64_mul8 item (by omega)] at hmnm
    let nm := snA[item.toNat]'(by omega)
    have hNmOk : PlugRoName H mOk mBad nm := hSnOk item.toNat hItemLt (by omega)
    refine ⟨nm, Rnm, hmnm, ?_⟩
    refine hEnvIsClean nm m _ hNmOk (by fperm hm) _ fun icl _ => ?_
    dsimp only
    by_cases hic : icl ≠ 0#32
    · rw [ite_eq_left hic]
      refine ⟨ssA[item.toNat]'(by omega), Rst, hmst, fun mCl2 hmCl2 => ?_⟩
      rw [ps_bv64_mul8 item (by omega)] at hmCl2
      exact ih (steps + 1#64) sl (ds - 1#64) espA vlA sdS sdD stkA visA wlA snA
        (ssA.set item.toNat 2#64) dsA mCl2 (by omega) (by omega) hstkL hvisL hwlL
        ⟨hsnL, by simp [hssL], hdsL, hslLe, by omega, hSnOk, fun i hi hiL => hDsOk i (by omega) hiL⟩
        (by have h1 := hRepSt 2#64 mCl2 hmCl2; fperm h1)
    rw [ite_eq_right hic]
    refine hEnvFind nm m _ hNmOk (by fperm hm) _
      (by dsimp only; rw [ite_eq_left rfl]
          exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL
            hdsL hm)
      fun ciP ciVal hciL hciGood => ?_
    dsimp only
    have hciRo := lkDecodeObjsRo_roConstInfo hRo hciGood
    obtain ⟨ciHdr, vP, cvP, cvRo, hci0, hciEv, _, _, _, _, hcCiH, hcCiV, hcVCv, hCvRep, _⟩ :=
      Accel.Hook.ProofGateCoreProofs.roConstInfo_tag_cval hciRo
    rw [ite_eq_right hci0]
    -- `S_safe`: `lkRoCinfoIsSafeDeclSpec` on `RoConstInfo mOk`!
    have hQuotOpt : ∃ qkOpt, ∀ cv qk, lkConstInfoToRo ciVal = .quotInfo cv qk →
      qkOpt = some qk := by
      cases lkConstInfoToRo ciVal with
      | quotInfo _ qk => exact ⟨some qk, fun _ _ h => by cases h; rfl⟩
      | _ => exact ⟨none, fun _ _ h => by cases h⟩
    obtain ⟨qkOpt, hQk⟩ := hQuotOpt
    refine ⟨mOk, lkConstInfoToRo ciVal, qkOpt, _, hciRo, hQk, by fperm hm, ?_⟩
    dsimp only
    by_cases hsf0 : (if roConstInfoIsSafeDecl (lkConstInfoToRo ciVal) qkOpt then 1#32 else 0#32) =
      0#32
    · rw [ite_eq_left hsf0]
      exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL hdsL
        hm
    rw [ite_eq_right hsf0]
    -- `S_cinm`: `lkCinfoCValFieldSpec 0` (`ci.cval.name` -> `LiveNameIn H`)!
    have hCvNm : ∃ cnmP cnm, RoCell64 mOk (cvP + 8#64) cnmP ∧ LiveNameIn H cnmP cnm := by
      have hEx : ∀ {cv : LkConstantVal} {cp : BitVec 64}, cv.Realizes H LkPersistMap.empty cp →
          ∃ np, RoCell64 mOk (cp + 8#64) np ∧ LiveNameIn H np cv.name := by
        intro cv cp hcv; rcases cv with ⟨cNm, lps, ty⟩
        rcases hcv with ⟨np, _, _, hct, hnm, _, _⟩
        obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct)
        exact ⟨np, by simpa using ps_roArr0 harr, hnm⟩
      have hV0 : ∀ {vp0 cp0 : BitVec 64} {cv0 : LkConstantVal},
          RoCell64 mOk (ciP + 8#64) vp0 → RoCell64 mOk (vp0 + 8#64) cp0 →
          cv0.Realizes H LkPersistMap.empty cp0 →
          ∃ np nm, RoCell64 mOk (cvP + 8#64) np ∧ LiveNameIn H np nm :=
            fun {vp0 cp0 cv0} h1 h2 h3 => by
        have hvEq := Accel.Hook.ProofsBase.roCell64_det h1 hcCiV; subst hvEq
        have hcEq := Accel.Hook.ProofsBase.roCell64_det h2 hcVCv; subst hcEq
        obtain ⟨np, hnp, hnm⟩ := hEx h3
        exact ⟨np, cv0.name, hnp, hnm⟩
      cases ciVal with
      | axInfo av =>
        rcases hciL with ⟨vp0, hct0, cp0, hctV, hcv0⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
      | defnInfo dv =>
        rcases hciL with ⟨vp0, hct0, cp0, _, _, _, hctV, hcv0, _, _, _⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
      | thmInfo tv =>
        rcases hciL with ⟨vp0, hct0, cp0, _, _, hctV, hcv0, _, _⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
      | opaqueInfo ov =>
        rcases hciL with ⟨vp0, hct0, cp0, _, _, hctV, hcv0, _, _⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
      | quotInfo qv =>
        rcases hciL with ⟨vp0, hct0, cp0, hctV, hcv0⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
      | inductInfo iv =>
        rcases hciL with ⟨vp0, hct0, _, cp0, _, _, _, _, _, hctV, hcv0, _, _, _, _, _⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
      | ctorInfo cv =>
        rcases hciL with ⟨vp0, hct0, cp0, _, _, _, _, hctV, hcv0, _, _, _, _⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
      | recInfo rv =>
        rcases hciL with ⟨vp0, hct0, cp0, _, _, _, _, _, _, hctV, hcv0, _, _, _, _, _, _⟩
        obtain ⟨_, _, _, _, _, _, h0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct0)
        obtain ⟨_, _, _, _, _, _, hV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hctV)
        exact hV0 (ps_roArr0 h0) (ps_roArr0 hV) hcv0
    obtain ⟨cnmP, cnm, hcCnm, hCnmL⟩ := hCvNm
    have hLiftM : ∀ {a v}, RoCell64 mOk a v → ∃ Rf, (cell64 a v ⋆ Rf) m := fun ⟨Rc, hmc⟩ =>
      ⟨Rc ⋆ (Eq mBad ⋆
        proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
          (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
        array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
        array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆
        FRest),
        by have h1 := sep_mono (P := Eq mOk) (fun _ hx =>
          hx ▸ hmc) (by fperm hm : (Eq mOk ⋆ _) m); fperm h1⟩
    obtain ⟨R1, hmC1⟩ := hLiftM hcCiV
    obtain ⟨R2, hmC2⟩ := hLiftM hcVCv
    obtain ⟨R3, hmC3⟩ := hLiftM hcCnm
    refine ⟨vP, cvP, cnmP, R1, R2, R3, hmC1, hmC2, by simpa using hmC3, ?_⟩
    -- `S_neq`: `lkRoNameEqSafeSpec`
    refine ⟨H, mOk, mBad, _, ⟨hRo, hBad, cnm, hCnmL⟩, hNmOk, by fperm hm, fun neq _ => ?_⟩
    dsimp only
    by_cases hne0 : neq = 0#32
    · rw [ite_eq_left hne0]
      exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL hdsL
        hm
    rw [ite_eq_right hne0]
    -- `S_tag`: `lkRoObjTagSpec`
    obtain ⟨Rh, hmCh⟩ := hLiftM hcCiH
    refine Or.inr (Or.inr ⟨ciHdr, Rh, hci0, hciEv, hmCh, ?_⟩)
    dsimp only
    -- Shared after-tag handler!
    have hAfterTag : lkSfDfsAfterTagSpec lkSfStd3Mr128Specs raw (steps +
      1#64) sl (ds - 1#64) item ciP
        (hdrTag ciHdr) m K_fin (fun a b c mN =>
          lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw f a b c mN K_fin) := by
      have hAfterColor : ∀ (ds2 : BitVec 64) (ssA' dsA' : List (BitVec 64)) (mC : Mem 64),
          PsDfsInv H mOk mBad sl ds2 snA ssA' dsA' →
          (Eq mOk ⋆ Eq mBad ⋆
           proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
             (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
           array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA' ⋆
           array64 (raw + 9296#64) dsA' ⋆ cell64 (raw + 13392#64) sdS ⋆
             cell64 (raw + 13400#64) sdD ⋆
           FRest) mC →
          lkSfDfsAfterColorSpec lkSfStd3Mr128Specs raw (steps + 1#64) sl ds2 ciP mC K_fin
            (fun a b c mN => lkSfDfsLoopSpec lkSfStd3Mr128Specs env raw f a b c mN K_fin) := by
        intro ds2 ssA' dsA' mC hInvC hmC
        refine ⟨sdS, sdD, _, by fperm hmC, fun mPd hmPd => ?_⟩
        -- `D.S_scanCi`: `lkSfDfsScanCinfoSpec lkSfDfsScanMr128Specs`!
        dsimp only [lkSfStd3Mr128Specs, lkSfDfsScanCinfoSpec, lkSfDfsScanMr128Specs, lkCps]
        unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hmPd
        refine ⟨vlA, _, by fperm hmPd, fun mC1 hmC1 => ?_⟩
        -- 1. `lkRoEnqueueCinfoNamesSafeSpec` (`visLen = 0`)
        refine ⟨H, mOk, mBad, ciVal, visA, 0#64, _, hRo, hBad, hciL,
          by rw [hvisL]; rfl, by rw [hvisL]; decide,
          ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩, by fperm hmC1,
          fun eok vis1 vl1 mE hvis1L _ hVis1 hmE => ?_⟩
        dsimp only
        by_cases heok : eok = 0#32
        · rw [ite_eq_left heok]
          exact hFree 0#32 espA vl1 stkA vis1 wlA snA ssA' dsA' sl ds2 mE hstkL (by omega) hwlL
            hInvC.1 hInvC.2.1 hInvC.2.2.1
            (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; fperm hmE)
        rw [ite_eq_right heok]
        refine ⟨espA, _, by fperm hmE, fun mE1 hmE1 => ?_⟩
        -- 2. `lkRoPushCinfoExprsSafeSpec` (`sp = 0`)
        refine ⟨H, mOk, mBad, ciVal, stkA, 0#64, _, hRo, hBad, hciL,
          by rw [hstkL]; rfl, by rw [hstkL]; decide,
          ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩, by fperm hmE1,
          fun pok stk1 sp1 mP hstk1L hrP hStk1 hmP => ?_⟩
        dsimp only
        by_cases hpok : pok = 0#32
        · rw [ite_eq_left hpok]
          exact hFree 0#32 sp1 vl1 stk1 vis1 wlA snA ssA' dsA' sl ds2 mP (by omega) (by omega) hwlL
            hInvC.1 hInvC.2.1 hInvC.2.2.1
            (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; fperm hmP)
        rw [ite_eq_right hpok]
        have hpok1 : pok = 1#32 := hrP.resolve_left hpok
        have hLiftP : ∀ {a v}, RoCell64 mOk a v → ∃ Rf, (cell64 a v ⋆ Rf) mP := fun ⟨Rc, hmc⟩ =>
          ⟨Rc ⋆ (Eq mBad ⋆ array64 (raw + 80#64) stk1 ⋆ cell64 (raw + 16#64) sp1 ⋆
            cell64 raw (raw + 80#64) ⋆ cell64 (raw + 8#64) 256#64 ⋆
            cell64 (raw + 24#64) (raw + 2128#64) ⋆ cell64 (raw + 32#64) 128#64 ⋆
            cell64 (raw + 40#64) vl1 ⋆ cell64 (raw + 48#64) 65536#64 ⋆
            cell64 (raw + 56#64) (raw + 3152#64) ⋆ cell64 (raw + 56#64 + 8#64) 128#64 ⋆
            cell64 (raw + 56#64 + 16#64) 65536#64 ⋆ array64 (raw + 2128#64) vis1 ⋆
            array64 (raw + 3152#64) wlA ⋆ array64 (raw + 5200#64) snA ⋆
            array64 (raw + 7248#64) ssA' ⋆ array64 (raw + 9296#64) dsA' ⋆
            cell64 (raw + 13392#64) sl ⋆ cell64 (raw + 13400#64) ds2 ⋆ FRest),
            by have h1 := sep_mono (P := Eq mOk) (fun _ hx =>
              hx ▸ hmc) (by fperm hmP : (Eq mOk ⋆ _) mP); fperm h1⟩
        obtain ⟨_, lpsP, _, _, _, _, hcLps, _, _, _⟩ := hCvRep
        obtain ⟨Rv, hmv⟩ := hLiftP hcCiV
        obtain ⟨Rcv, hmcv⟩ := hLiftP hcVCv
        obtain ⟨Rlp, hmlp⟩ := hLiftP hcLps
        refine ⟨vP, Rv, by simpa using hmv, cvP, Rcv, by simpa using hmcv,
          lpsP, Rlp, by simpa [show cvP + 8#64 + 8#64 = cvP + 16#64 by bv_omega] using hmlp, ?_⟩
        -- 3. `lkRoScanExprStkSafeSpec`
        refine ⟨H, mOk, mBad, raw + 80#64, 256#64, sp1, raw + 2128#64, 128#64, vl1, 65536#64,
          raw + 3152#64, 128#64, 65536#64, stk1, vis1, wlA, _, hRo, hBad,
          by rw [hstk1L, hstkL]; rfl, by decide, by rw [hvis1L, hvisL]; rfl, by decide,
          by rw [hwlL]; rfl, by decide, by show (steps + 1#64).toNat ≤ 65536; omega,
          hStk1 hpok1, hVis1,
          by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; fperm hmP,
          fun st2 esp2 vl2 stk2 vis2 wl2 mSc hstk2L hvis2L hwl2L hst2Ge hst2Le hVis2 hmSc => ?_⟩
        unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hmSc
        refine ⟨esp2, _, by fperm hmSc, ?_⟩
        by_cases hesp2 : esp2 ≠ 0#64
        · rw [ite_eq_left hesp2]
          exact hFree 0#32 esp2 vl2 stk2 vis2 wl2 snA ssA' dsA' sl ds2 mSc (by omega) (by omega)
            (by omega) hInvC.1 hInvC.2.1 hInvC.2.2.1
            (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; fperm hmSc)
        rw [ite_eq_right hesp2]
        refine ⟨vl2, _, by fperm hmSc, ?_⟩
        -- 4. `ps_push_deps`
        refine ps_push_deps (by omega) hVis2 (fun dok sl' ds' sdS' sdD' snA' ssA' dsA' mD hInv' hEq'
          hmD => ?_)
          sl ds2 snA ssA' dsA' mSc hInvC (by fperm hmSc)
        dsimp only
        by_cases hdok : dok = 0#32
        · rw [ite_eq_left hdok, ite_eq_left rfl]
          exact hFree 0#32 esp2 vl2 stk2 vis2 wl2 snA' ssA' dsA' sdS' sdD' mD (by omega) (by omega)
            (by omega) hInv'.1 hInv'.2.1 hInv'.2.2.1
            (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; fperm hmD)
        rw [ite_eq_right hdok]
        obtain ⟨hS1, hD1⟩ := hEq' hdok; subst hS1; subst hD1
        have hst2LeN : st2.toNat ≤ 65536 := hst2Le
        have hNeFF : st2 ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by
          have : st2.toNat = 2 ^ 64 - 1 := by rw [h]; decide
          omega
        rw [ite_eq_right hNeFF]
        refine ⟨sdS', sdD', _, by fperm hmD, ?_⟩
        exact ih st2 sdS' sdD' esp2 vl2 sdS' sdD' stk2 vis2 wl2 snA' ssA' dsA' mD hst2LeN (by omega)
          (by omega) (by omega) (by omega) hInv'
          (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem; fperm hmD)
      dsimp only [lkSfDfsAfterTagSpec]
      by_cases h12 : hdrTag ciHdr = 1#32 ∨ hdrTag ciHdr = 2#32
      · rw [ite_eq_left h12]
        by_cases hcap : (512#64 : BitVec 64).ule (ds - 1#64) = true
        · rw [ite_eq_left hcap]
          exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL
            hdsL hm
        rw [ite_eq_right hcap]
        have hds1Lt : (ds - 1#64).toNat < 512 := by
          simp only [BitVec.ule, decide_eq_true_eq,
            show (512#64 : BitVec 64).toNat = 512 from rfl] at hcap
          omega
        obtain ⟨R1, hm1, hRep1⟩ := ps_array64_split (i := item.toNat) (by omega)
          (by fperm hm : (array64 (raw + 7248#64) ssA ⋆ _) m)
        obtain ⟨R2, hm2, hRep2⟩ := ps_array64_split (i := (ds - 1#64).toNat) (by omega)
          (by fperm hm1 : (array64 (raw + 9296#64) dsA ⋆ _) m)
        rw [← ps_bv64_mul8 item (by omega), ← ps_bv64_mul8 (ds - 1#64) (by omega)] at hm2
        refine ⟨ssA[item.toNat]'(by omega), dsA[(ds - 1#64).toNat]'(by omega), _, by fperm hm2,
          fun mC hmC => ?_⟩
        rw [ps_bv64_mul8 item (by omega), ps_bv64_mul8 (ds - 1#64) (by omega)] at hmC
        have hA2 := hRep2 (item ||| 0x8000000000000000#64) mC _ (by fperm hmC)
        have hA1 := hRep1 1#64 mC _ (by fperm hA2)
        have hds2 : (ds - 1#64 + 1#64).toNat = ds.toNat := by bv_omega
        refine hAfterColor (ds - 1#64 + 1#64) (ssA.set item.toNat 1#64)
          (dsA.set (ds - 1#64).toNat (item ||| 0x8000000000000000#64)) mC ?_ (by fperm hA1)
        refine ⟨hsnL, by simp [hssL], by simp [hdsL], hslLe, by omega, hSnOk, fun i hi hiL => ?_⟩
        by_cases hie : i = (ds - 1#64).toNat
        · subst hie; rw [List.getElem_set_self]
          have hMask : (item ||| 0x8000000000000000#64) &&& 0x7FFFFFFFFFFFFFFF#64 = item := by
            rw [BitVec.and_or_distrib_right,
              show (0x8000000000000000#64 &&& 0x7FFFFFFFFFFFFFFF#64 : BitVec 64) = 0#64 by decide,
              BitVec.or_zero, hItemEq]
          rw [hMask]; exact hItemLt
        · rw [List.getElem_set_ne (Ne.symm hie)]
          exact hDsOk i (by omega) (by rw [List.length_set] at hiL; exact hiL)
      · rw [ite_eq_right h12]
        refine ⟨ssA[item.toNat]'(by omega), Rst, hmst, fun mC hmC => ?_⟩
        rw [ps_bv64_mul8 item (by omega)] at hmC
        exact hAfterColor (ds - 1#64) (ssA.set item.toNat 2#64) dsA mC
          ⟨hsnL, by simp [hssL], hdsL, hslLe, by omega, hSnOk, fun i hi hiL =>
            hDsOk i (by omega) hiL⟩
          (by have h1 := hRepSt 2#64 mC hmC; fperm h1)
    by_cases ht0 : hdrTag ciHdr = 0#32
    · rw [ite_eq_left ht0]
      cases hroEq : lkConstInfoToRo ciVal with
      | axInfo cv iu =>
        rw [hroEq] at hciRo
        refine Or.inr (Or.inr ⟨mOk, cv, iu, _, hciRo, by fperm hm, fun axOk _ _ _ => ?_⟩)
        dsimp only; by_cases hax : axOk = 0#32
        · rw [ite_eq_left hax]
          exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL
            hdsL hm
        · rw [ite_eq_right hax]; exact hAfterTag
      | defnInfo _ _ _ _ | thmInfo _ | opaqueInfo _ | quotInfo _ _
      | inductInfo _ _ _ _ _ _ _ _ _ | ctorInfo _ _ _ _ _ _ | recInfo _ _ _ _ _ _ _ _ _ =>
        have hBadT : hdrTag ciHdr ≠ 0#32 := by
          rw [hroEq] at hciRo
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hcH', _, _, _, htm⟩ :=
            Accel.Hook.ProofGateCoreProofs.roConstInfo_tag_cval hciRo
          rw [Accel.Hook.ProofsBase.roCell64_det hcCiH hcH', htm.1]; decide
        exact absurd ht0 hBadT
    rw [ite_eq_right ht0]
    by_cases ht4 : hdrTag ciHdr = 4#32
    · rw [ite_eq_left ht4]
      refine Or.inr ⟨H, mOk, mBad, _, hNmOk, by fperm hm, fun qOk => ?_⟩
      dsimp only; by_cases hq : qOk = 0#32
      · rw [ite_eq_left hq]
        exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL
          hdsL hm
      · rw [ite_eq_right hq]; exact hAfterTag
    · rw [ite_eq_right ht4]
      refine Or.inr ⟨H, mOk, mBad, _, hNmOk, by fperm hm, fun isQ => ?_⟩
      dsimp only; by_cases hq : isQ ≠ 0#32
      · rw [ite_eq_left hq]
        exact hFree 0#32 espA vlA stkA visA wlA snA ssA dsA sdS sdD m hstkL hvisL hwlL hsnL hssL
          hdsL hm
      · rw [ite_eq_right hq]; exact hAfterTag


/-! ## 3. Public `plug_checkExprStd3_mr128` -/

private theorem ps_envCov_split {H : LkHeapMap} {R_env : BitVec 64 → Nat}
    {envP envVer : BitVec 64} {lkenv : LkEnv} {mEnv : Mem 64}
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv) :
    ∃ (es cap : BitVec 64) (qi : BitVec 32) (slots : List LkEnvEntryVal) (Rem : Mem 64 → Prop),
      envP ≠ 0#64 ∧ slots.length = cap.toNat ∧
      (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        HeapReach H (rcSupp R_env) ent.cinfo ∧
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) ∧
      (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
       cell64 (envP + 48#64) 0#64 ⋆ Rem) mEnv ∧
      (cap ≠ 0#64 → ∃ Rs, (lkEnvSlots es (slots.map fun e =>
        ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆ Rs) mEnv) := by
  obtain ⟨⟨henvNe, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, hlen, hcapNe, hOcc, _, hmE⟩, _, hCapPow⟩ := hmEnv
  have hCapCell : ∃ Rc, (cell64 (envP + 8#64) cap ⋆ Rc) mEnv := by
    unfold lkEnvStructMem at hmE; exact ⟨_, by fperm hmE⟩
  obtain ⟨RcCap, hmCapCell⟩ := hCapCell
  refine ⟨es, cap, qi, slots, _, henvNe, hlen,
    fun h => ⟨hcapNe h, (hCapPow cap RcCap hmCapCell h).1, (hCapPow cap RcCap hmCapCell h).2⟩,
    fun ent hmem hst => let ⟨_, hrc, nm, ci, hnm, hh, hci, _, _⟩ := hOcc ent hmem hst
      ⟨hrc, nm, ci, hnm, hh, hci⟩,
    by unfold lkEnvStructMem at hmE; fperm hmE,
    fun hcap0 => ?_⟩
  rw [ite_eq_right hcap0] at hmE
  have hConv : ∀ (b : BitVec 64) (ls : List LkEnvEntryVal) (mx : Mem 64),
      lkEnvEntriesMem b ls mx →
      lkEnvSlots b (ls.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩) mx := by
    intro b ls; induction ls generalizing b with
    | nil => intro _ h; exact h
    | cons hd tl ih =>
      intro mx h; unfold lkEnvEntriesMem LkEnvEntryVal.atPtr at h
      unfold lkEnvSlots LkEnvSlot.atPtr; dsimp only [List.map]
      obtain ⟨m1, m2, hu, hd0, h1, h2⟩ := sep_iff.mp h
      exact sep_iff.mpr ⟨m1, m2, hu, hd0, h1, ih _ _ h2⟩
  exact ⟨_, sep_mono (P := lkEnvEntriesMem es slots) (hConv es slots) (by fperm hmE)⟩

private theorem ps_liveExpr_hdr_cells {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mObj) (hE : LiveExprIn H p e) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      (11#32 : BitVec 32).ult (hdrTag hdr) = false ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧
      RoCell64 mObj p hdr ∧
      RoCell64 mObj (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data := by
  have hmk : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≤ 11 → objs.length ≤ 4 → LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
      (sc = scalarToBytes i64 e.data ∨ ∃ b, sc = scalarToBytes i64 e.data ++ [b]) →
      ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
        (11#32 : BitVec 32).ult (hdrTag hdr) = false ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧
        RoCell64 mObj p hdr ∧
        RoCell64 mObj (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data := by
    intro t objs sc ht hno hct hsc
    obtain ⟨hdr, hne, hev, htg, hnum, hcH, _, hbytes, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (ps_liveCtor_good hct)
    have hshEq : ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)) =
        BitVec.ofNat 64 (objs.length * 8) := by
      rw [hnum]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (3 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcD : RoCell64 mObj (p + 8#64 +
      ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data := by
      rw [hshEq]; rcases hbytes with ⟨Rb, hmb⟩
      rcases hsc with rfl | ⟨b, rfl⟩
      · exact ⟨Rb, hmb⟩
      · have hs := bytes_append_split (p + 8#64 + BitVec.ofNat 64 (objs.length * 8))
          (scalarToBytes i64 e.data) [b] 8 (scalarToBytes_length i64 e.data)
          (by rw [List.length_append, scalarToBytes_length, List.length_singleton]; decide)
        change (bytes _ _ ⋆ Rb) mObj at hmb; rw [hs] at hmb
        exact ⟨bytes (p + 8#64 + BitVec.ofNat 64 (objs.length * 8) + 8#64) [b] ⋆ Rb, by
          change (bytes _ (scalarToBytes i64 e.data) ⋆ _) mObj; fperm hmb⟩
    exact ⟨hdr, hne, hev,
      by rw [htg]; simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega,
      by rw [hnum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hno, hcH, hcD⟩
  cases e with
  | bvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | fvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | mvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | sort _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | const _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | app _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | lam _ _ _ bi =>
    rcases hE with ⟨_, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨bi.toU8.toNat.toUInt8, rfl⟩)
  | forallE _ _ _ bi =>
    rcases hE with ⟨_, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨bi.toU8.toNat.toUInt8, rfl⟩)
  | letE _ _ _ _ nd =>
    rcases hE with ⟨_, _, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨if nd then 1 else 0, rfl⟩)
  | lit _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | mdata _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | proj _ _ _ => rcases hE with ⟨_, _, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)

private theorem ps_envCleanValid_mr128 {envP es cap : BitVec 64} {qi : BitVec 32}
    {RemE : Mem 64 → Prop} {mEnv mX : Mem 64} {RX : Mem 64 → Prop} {K : Post [i32]}
    (henv0 : envP ≠ 0#64)
    (hmFix : (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
      cell64 (envP + 48#64) 0#64 ⋆ RemE) mEnv)
    (hmX : (Eq mEnv ⋆ RX) mX)
    (hK : ∀ cv, (cv = 0#32 ∨ cv = 1#32) → K (cv, ()) mX) :
    lkCps lkEnvCleanValidSpec (envP, ()) K mX := by
  dsimp only [lkEnvCleanValidSpec, lkCps]; rw [ite_eq_right henv0]
  have h1 := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmFix) hmX
  refine ⟨0#64, _, by framecalc using h1, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨qi, _, by framecalc using h1, ?_⟩
  by_cases hc : (qi &&& 0x100#32) ≠ 0#32
  · rw [ite_eq_left hc]; exact hK 1#32 (Or.inr rfl)
  · rw [ite_eq_right hc]; exact hK 0#32 (Or.inl rfl)

public section

/-- **Direct MR 128 `lkEnvLiveMemVerCov` Discharge of REAL `lk_sf_check_expr_std3`
(`plug_checkExprStd3_mr128`):**
discharges `lkSfCheckExprStd3Mr128Spec` directly over `LkTwoZoneExtInv` + `lkEnvLiveMemVerCov` +
`LkMpzAllocClosedOn` with ZERO `depth ≤ 64` and ZERO `mpAlloc < 2^31` on `proofO`, preserving
`H`, `mEnv`, and outer frame `F` completely untouched! -/
theorem plug_checkExprStd3_mr128 {M : Nat} {rt envP envVer proofO : BitVec 64}
    {lkenv : LkEnv} {R_env R_tot : BitVec 64 → Nat} {A_tot : AllocMap}
    {S_okRoot : BitVec 64 → Prop} {H : LkHeapMap} {proofExpr : LkExpr}
    {mEnv m : Mem 64} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hAlg : LkAlgHeapInvLe M H R_tot)
    (hAllocCl : LkMpzAllocClosedOn H S_okRoot)
    (hEnvSub : ∀ q, 0 < R_env q → S_okRoot q)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hPrf : LiveExprIn H proofO proofExpr)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (m' : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆ F) m' → Q (ok, ()) m') :
    lkCps lkSfCheckExprStd3Mr128Spec (rt, envP, proofO, ()) Q m := by
  obtain ⟨es, cap, qi, slots, RemE, henv0, hlen, hCapOk, hOcc, hmFix, hmSlots⟩ :=
    ps_envCov_split hmEnv
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hAlg (by fperm hm)
  have hBackTZ : ∀ rgs' m',
      (MultiHeapInv rt rgs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mEnv ⋆ F) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆ F) m' := fun rgs' m' hm' => by
    have h := hRepackSp rgs' (Eq mEnv ⋆ F) m' (by framecalc using hm'); fperm h
  have hLiftEnv : ∀ {P : Mem 64 → Prop} {mX : Mem 64} {RX : Mem 64 → Prop},
      P mEnv → (Eq mEnv ⋆ RX) mX → (P ⋆ RX) mX := fun hP hmX =>
    sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hP) hmX
  have hEnvCleanValid : ∀ mX (RX : Mem 64 → Prop), (Eq mEnv ⋆ RX) mX →
      ∀ (K : Post [i32]), (∀ cv, (cv = 0#32 ∨ cv = 1#32) → K (cv, ()) mX) →
      lkCps lkEnvCleanValidSpec (envP, ()) K mX :=
    fun _ _ hmX _ hK => ps_envCleanValid_mr128 henv0 hmFix hmX hK
  let slotsS : List LkEnvSlot := slots.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩
  have hSlOcc : ∀ (j : Nat) (hj : j < slotsS.length), ((slotsS[j]'hj).state &&& 3#64) = 1#64 →
      HeapReach H (rcSupp R_env) (slotsS[j]'hj).cinfo ∧
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H (slotsS[j]'hj).name nm ∧ (slotsS[j]'hj).hash = nm.hash ∧
        LiveCInfoIn H (slotsS[j]'hj).cinfo ci := by
    intro j hj hst
    have hj' : j < slots.length := by simpa [slotsS] using hj
    have hst' : ((slots[j]'hj').state &&& 3#64) = 1#64 := by simpa [slotsS] using hst
    obtain ⟨hrcCi, nm, ci, hnm, hh, hci⟩ := hOcc (slots[j]'hj') (List.getElem_mem hj') hst'
    exact ⟨by simpa [slotsS] using hrcCi, nm, ci, by simpa [slotsS] using hnm,
      by simpa [slotsS] using hh, by simpa [slotsS] using hci⟩
  let kns : Nat → Option LkName := fun j =>
    if hj : j < slotsS.length then
      if hst : ((slotsS[j]'hj).state &&& 3#64) = 1#64 then some (hSlOcc j hj hst).2.choose
      else none
    else none
  have hEnvIsClean : ∀ (nmP : BitVec 64) (mX : Mem 64) (RX : Mem 64 → Prop),
      PlugRoName H mObjOk mObjBad nmP → (Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mEnv ⋆ RX) mX →
      ∀ (K : Post [i32]), (∀ icl, (icl = 0#32 ∨ icl = 1#32) → K (icl, ()) mX) →
      lkCps lkEnvIsEntryCleanSpec (0#64, envP, nmP, ()) K mX := by
    intro nmP mX RX ⟨_, _, qnm, hqnm⟩ hmX K hK; dsimp only [lkEnvIsEntryCleanSpec, lkCps]
    refine hEnvCleanValid mX (Eq mObjOk ⋆ Eq mObjBad ⋆ RX) (by fperm hmX) _ fun cv _ => ?_
    dsimp only; by_cases hc0 : cv = 0#32; · rw [ite_eq_left hc0]; exact hK 0#32 (Or.inl rfl)
    rw [ite_eq_right hc0]; dsimp only [lkEnvFindEntryStateSpec, scCps, lkCps]
    by_cases hnm0 : envP = 0#64 ∨ nmP = 0#64; · rw [ite_eq_left hnm0]; exact hK 0#32 (Or.inl rfl)
    rw [ite_eq_right hnm0]
    have h1 := hLiftEnv hmFix (by fperm hmX : (Eq mEnv ⋆ _) mX)
    refine ⟨0#64, _, by framecalc using h1, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    refine ⟨es, cap, _, by framecalc using h1, ?_⟩
    by_cases hcz : cap = 0#64 ∨ es = 0#64; · rw [ite_eq_left hcz]; exact hK 0#32 (Or.inl rfl)
    rw [ite_eq_right hcz]; have ⟨hcap0, _⟩ := not_or.mp hcz
    obtain ⟨_, hpow, hcapLt⟩ := hCapOk hcap0
    obtain ⟨Rs0, hmSl0⟩ := hmSlots hcap0
    have hmSl : (lkEnvSlots es slotsS ⋆ (Rs0 ⋆ (Eq mObjOk ⋆ Eq mObjBad ⋆ RX))) mX := by
      have h2 := hLiftEnv hmSl0 (by fperm hmX : (Eq mEnv ⋆ _) mX); fperm h2
    have hMeta : LkEnvSlotsMeta mX slotsS kns := fun j hj hst => by
      obtain ⟨_, hnm, _, _⟩ := (hSlOcc j hj hst).2.choose_spec
      have hup := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 (by fperm hmX) hnm
      exact ⟨_, by simp [kns, hj, hst], UpNameAt.ne_zero hup, hup⟩
    have hqUp := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 (by fperm hmX) hqnm
    refine ⟨slotsS, kns, qnm, _, hpow, hcapLt, by simpa [slotsS] using hlen, hmSl, hqUp, hMeta, ?_⟩
    cases lkEnvFindSlot slotsS kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64)) cap.toNat
      with
    | none => dsimp only; rw [ite_eq_right (by decide)]; exact hK 0#32 (Or.inl rfl)
    | some j =>
      dsimp only
      by_cases hb : (((slotsS[j]!).state) &&& 0x0000000100000000#64) ≠ 0#64
      · rw [ite_eq_left hb]; exact hK 1#32 (Or.inr rfl)
      · rw [ite_eq_right hb]; exact hK 0#32 (Or.inl rfl)
  have hEnvFind : ∀ (nmP : BitVec 64) (mX : Mem 64) (RX : Mem 64 → Prop),
      PlugRoName H mObjOk mObjBad nmP → (Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mEnv ⋆ RX) mX →
      ∀ (K : Post [i64]), K (0#64, ()) mX →
      (∀ ciP (ciVal : LkConstInfo), LiveCInfoIn H ciP ciVal →
        LiveCInfoIn (lkHeapGoodMpz H) ciP ciVal → K (ciP, ()) mX) →
      lkCps lkSfEnvFindLocalSpec (0#64, envP, nmP, ()) K mX := by
    intro nmP mX RX ⟨_, _, qnm, hqnm⟩ hmX K hK0 hKci; dsimp only [lkSfEnvFindLocalSpec, lkCps]
    by_cases hnm0 : envP = 0#64 ∨ nmP = 0#64; · rw [ite_eq_left hnm0]; exact hK0
    rw [ite_eq_right hnm0]
    have h1 := hLiftEnv hmFix (by fperm hmX : (Eq mEnv ⋆ _) mX)
    refine ⟨es, cap, _, by framecalc using h1, ?_⟩
    by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
    · rw [ite_eq_left hloc]
      obtain ⟨_, hpow, hcapLt⟩ := hCapOk hloc.1
      obtain ⟨Rs0, hmSl0⟩ := hmSlots hloc.1
      have hmSl : (lkEnvSlots es slotsS ⋆ (Rs0 ⋆ (Eq mObjOk ⋆ Eq mObjBad ⋆ RX))) mX := by
        have h2 := hLiftEnv hmSl0 (by fperm hmX : (Eq mEnv ⋆ _) mX); fperm h2
      have hMeta : LkEnvSlotsMeta mX slotsS kns := fun j hj hst => by
        obtain ⟨_, hnm, _, _⟩ := (hSlOcc j hj hst).2.choose_spec
        have hup := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 (by fperm hmX) hnm
        exact ⟨_, by simp [kns, hj, hst], UpNameAt.ne_zero hup, hup⟩
      have hqUp := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 (by fperm hmX) hqnm
      refine ⟨slotsS, kns, qnm, _, hpow, hcapLt, by simpa [slotsS] using hlen, hmSl, hqUp, hMeta,
        ?_⟩
      cases hfnd : lkEnvFindSlot slotsS kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64))
          cap.toNat with
      | none => exact hK0
      | some j =>
        have hOccFn : ∀ (f : Nat) (idx : BitVec 64),
            lkEnvFindSlot slotsS kns qnm.hash qnm (cap - 1#64) idx f = some j →
            ∃ (hj : j < slotsS.length), ((slotsS[j]'hj).state &&& 3#64) = 1#64 := fun f => by
          induction f with
          | zero => intro _ h; simp [lkEnvFindSlot] at h
          | succ n ih =>
            intro idx h; simp only [lkEnvFindSlot] at h
            split at h
            · cases h
            · rename_i s hget
              split at h
              · cases h
              · split at h
                · cases h; rename_i hst
                  have hj := (List.getElem?_eq_some_iff.mp hget).1
                  have hs := (List.getElem?_eq_some_iff.mp hget).2
                  exact ⟨hj, by rw [hs]; exact hst.1⟩
                · exact ih _ h
        obtain ⟨hjLt, hst1⟩ := hOccFn cap.toNat (qnm.hash &&& (cap - 1#64)) hfnd
        obtain ⟨hrcCi, _, ciVal, _, _, hciL⟩ := hSlOcc j hjLt hst1
        have hrcOk : HeapReach H S_okRoot (slotsS[j]'hjLt).cinfo :=
          UnivTcWhnfDeepWpBase.heapReach_mono_root (fun q hq => hEnvSub q hq) _ hrcCi
        have hciGood := plug_liveCInfo_to_goodMpz_reach hAlg.1 hAllocCl hrcOk hciL
        dsimp only
        rw [show slotsS[j]!.cinfo = (slotsS[j]'hjLt).cinfo by simp [hjLt]]
        exact hKci _ ciVal hciL hciGood
    · rw [ite_eq_right hloc]; exact hK0
  dsimp only [lkSfCheckExprStd3Mr128Spec, lkSfCheckExprStd3Spec, lkSfStd3Mr128Specs, lkCps]
  rw [ite_eq_right (fun h => h.elim hrt0 henv0)]
  refine ⟨0#64, _, by have h := hLiftEnv hmFix (by fperm hm); framecalc using h, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  -- `isPtr` & `isGround` on `proofO`
  obtain ⟨pHdr, hpNe, hpEv, hpTagLe, hpNoLe, hpCellH, hpCellD⟩ := ps_liveExpr_hdr_cells hRoOk hPrf
  have hpPtr : (proofO != 0#64 && (proofO &&& 1#64) == 0#64) = true := by
    simp [bne_iff_ne.mpr hpNe, hpEv]
  dsimp only [lkRoIsPtrSpec]
  rw [hpPtr, ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  have hshOff : ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64)).toNat =
    (hdrNumObjs pHdr).toNat * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hoffBnd : (8#64 + ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64))).toNat =
      8 + (hdrNumObjs pHdr).toNat * 8 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, hshOff,
      Nat.mod_eq_of_lt (by omega)]
  have hpCellD' : RoCell64 mObjOk (proofO + (8#64 +
    ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64))))
      proofExpr.data := by rwa [← BitVec.add_assoc]
  obtain ⟨R2, hm2Obj⟩ :=
    Accel.Hook.ProofsBase.roCell64_disjoint_pair hpCellH hpCellD' (by omega) (by omega)
  have hm2Cells : (cell64 proofO pHdr ⋆
      cell64 (proofO + 8#64 + ((hdrNumObjs pHdr).setWidth 64 <<< (3 : BitVec 64))) proofExpr.data ⋆
      (R2 ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObjBad ⋆ Eq mEnv ⋆ F))) m := by
    rw [← BitVec.add_assoc] at hm2Obj
    have h1 := sep_mono (P := Eq mObjOk) (fun _ hx =>
      hx ▸ hm2Obj) (by fperm hmSp : (Eq mObjOk ⋆ _) m)
    fperm h1
  refine Or.inr (Or.inr ⟨pHdr, proofExpr.data, _, hpNe, hpEv, hm2Cells, hpTagLe, ?_⟩)
  by_cases hgnd : exprDataIsGround proofExpr.data = false
  · rw [hgnd]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hOut 0#32 m hm
  have hgndT : exprDataIsGround proofExpr.data = true := by
    cases h : exprDataIsGround proofExpr.data <;> simp_all
  rw [hgndT]; simp only [↓reduceIte, show ¬ ((1#32 : BitVec 32) = 0#32) by decide]
  -- Shared slow path (`kSlow`): allocates 13408B scratch, scans `proofO`, runs 3-color DFS, frees!
  have hSlow : lkCps c0MheapMallocSpec (rt, 13408#64, ()) (fun (raw, ()) m3 =>
      if raw = 0#64 then Q (0#32, ()) m3
      else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
        (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆ cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
        ∀ m4, (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
            65536#64 (raw + 3152#64) 128#64 65536#64 ⋆ cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
          lkCps lkRoScanExprStkSafeSpec (raw, 0x00000F0000000000#64, 0#64, ()) (fun (steps0,
            ()) m5 =>
            ∃ (esp : BitVec 64) (R5 : Mem 64 → Prop), (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
            let kFreeFail (mF : Mem 64) : Prop :=
              lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (0#32, ()) m6) mF
            let kFin : Post [i32] := fun (ok, ()) mF =>
              lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mF
            if esp ≠ 0#64 then kFreeFail m5
            else ∃ (seedFuel : Nat), lkSfSeedLoopSpec raw seedFuel 0#64 0#64 0#64 m5 kFreeFail
              (fun sl0 ds0 m6 => ∃ (dfsFuel : Nat),
                lkSfDfsLoopSpec lkSfStd3Mr128Specs envP raw dfsFuel steps0 sl0 ds0 m6 kFin))
            m4) m := by
    let RtKeep : Mem 64 → Prop :=
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mEnv ⋆ F
    refine ⟨w.regs, w.live, RtKeep, by dsimp only [RtKeep]; fperm hmSp, fun raw m3 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm3⟩ |
      ⟨regs', cap', _, hraw0, _, hcapGe, _, _, _, hfitRaw, hrawNone, hm3⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOut 0#32 m3 (hBackTZ w.regs m3 (by dsimp only [RtKeep] at hm3; fperm hm3))
    dsimp only; rw [ite_eq_right hraw0]
    have h13408 : (13408#64 : BitVec 64).toNat = 13408 := rfl; rw [h13408] at hcapGe
    have hm3r : (region raw cap' ⋆ (MultiHeapInv rt regs' (w.live.insert raw cap') ⋆
      RtKeep)) m3 := by
      fperm hm3
    have hsp0 := sf_region_split (a := raw) (n₁ := 13408) (n₂ := cap' - 13408) (by omega)
      (by rw [Nat.add_sub_of_le hcapGe]; exact hm3r)
    have hsp1 := sf_region_split (a := raw) (n₁ := 80) (n₂ := 13328) (by decide)
      (by fperm hsp0 : (region raw (80 + 13328) ⋆ _) m3)
    have hsp2 := sf_region_split (a := raw + 80#64) (n₁ := 2048) (n₂ := 11280) (by decide)
      (by fperm hsp1 : (region (raw + 80#64) (2048 + 11280) ⋆ _) m3)
    have hsp3 := sf_region_split (a := raw + 2128#64) (n₁ := 1024) (n₂ := 10256) (by decide)
      (by rw [show raw + 80#64 + 2048#64 = raw + 2128#64 by bv_omega] at hsp2
          fperm hsp2 : (region (raw + 2128#64) (1024 + 10256) ⋆ _) m3)
    have hsp4 := sf_region_split (a := raw + 3152#64) (n₁ := 2048) (n₂ := 8208) (by decide)
      (by rw [show raw + 2128#64 + 1024#64 = raw + 3152#64 by bv_omega] at hsp3
          fperm hsp3 : (region (raw + 3152#64) (2048 + 8208) ⋆ _) m3)
    have hsp5 := sf_region_split (a := raw + 5200#64) (n₁ := 2048) (n₂ := 6160) (by decide)
      (by rw [show raw + 3152#64 + 2048#64 = raw + 5200#64 by bv_omega] at hsp4
          fperm hsp4 : (region (raw + 5200#64) (2048 + 6160) ⋆ _) m3)
    have hsp6 := sf_region_split (a := raw + 7248#64) (n₁ := 2048) (n₂ := 4112) (by decide)
      (by rw [show raw + 5200#64 + 2048#64 = raw + 7248#64 by bv_omega] at hsp5
          fperm hsp5 : (region (raw + 7248#64) (2048 + 4112) ⋆ _) m3)
    have hsp7 := sf_region_split (a := raw + 9296#64) (n₁ := 4096) (n₂ := 16) (by decide)
      (by rw [show raw + 7248#64 + 2048#64 = raw + 9296#64 by bv_omega] at hsp6
          fperm hsp6 : (region (raw + 9296#64) (4096 + 16) ⋆ _) m3)
    rw [show raw + 9296#64 + 4096#64 = raw + 13392#64 by bv_omega] at hsp7
    obtain ⟨wsSc, hwsScL, hmA⟩ := sf_region_split_u64s (m := m3) (base := raw) (n := 10)
      (by omega) (by framecalc using hsp7)
    obtain ⟨wsStk, hwsStkL, hmB⟩ := sf_region_split_u64s (m := m3) (base := raw + 80#64) (n := 256)
      (by decide) (by framecalc using hmA)
    obtain ⟨wsVis, hwsVisL, hmC⟩ := sf_region_split_u64s (m := m3) (base := raw + 2128#64) (n :=
      128)
      (by decide) (by framecalc using hmB)
    obtain ⟨wsWl, hwsWlL, hmD⟩ := sf_region_split_u64s (m := m3) (base := raw + 3152#64) (n := 256)
      (by decide) (by framecalc using hmC)
    obtain ⟨wsSn, hwsSnL, hmE⟩ := sf_region_split_u64s (m := m3) (base := raw + 5200#64) (n := 256)
      (by decide) (by framecalc using hmD)
    obtain ⟨wsSs, hwsSsL, hmF⟩ := sf_region_split_u64s (m := m3) (base := raw + 7248#64) (n := 256)
      (by decide) (by framecalc using hmE)
    obtain ⟨wsDs, hwsDsL, hmG⟩ := sf_region_split_u64s (m := m3) (base := raw + 9296#64) (n := 512)
      (by decide) (by framecalc using hmF)
    obtain ⟨wsTail, hwsTailL, hmH⟩ := sf_region_split_u64s (m := m3) (base := raw + 13392#64) (n :=
      2)
      (by decide) (by framecalc using hmG)
    rcases wsSc with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, _ |
      ⟨s8, _ | ⟨s9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hwsScL)
    rcases wsStk with _ | ⟨e0, stkTl⟩; · simp at hwsStkL
    rcases wsTail with _ | ⟨sdS0, _ | ⟨sdD0, _ | _⟩⟩ <;> try (simp at hwsTailL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hmH
    let FRest : Mem 64 → Prop :=
      MultiHeapInv rt regs' (w.live.insert raw cap') ⋆
      region (raw + 13408#64) (cap' - 13408) ⋆
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mEnv ⋆ F
    have hFreeScratch : ∀ (ok : BitVec 32) (espA vlA : BitVec 64)
        (stkA visA wlA snA ssA dsA : List (BitVec 64)) (sdS sdD : BitVec 64) (mX : Mem 64),
        stkA.length = 256 → visA.length = 128 → wlA.length = 256 →
        snA.length = 256 → ssA.length = 256 → dsA.length = 512 →
        (Eq mObjOk ⋆ Eq mObjBad ⋆
         proofGateScratchMem raw (raw + 80#64) 256#64 espA (raw + 2128#64) 128#64 vlA 65536#64
           (raw + 3152#64) 128#64 65536#64 stkA visA wlA ⋆
         array64 (raw + 5200#64) snA ⋆ array64 (raw + 7248#64) ssA ⋆
         array64 (raw + 9296#64) dsA ⋆ cell64 (raw + 13392#64) sdS ⋆ cell64 (raw + 13400#64) sdD ⋆
         FRest) mX →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q (ok, ()) m6) mX := by
      intro ok espA vlA stkA visA wlA snA ssA dsA sdS sdD mX h1 h2 h3 h4 h5 h6 hmX
      unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hmX
      have hrSc : (region raw 80 ⋆ _) mX := ps_array64_to_region (m := mX) (by simp)
        (show (array64 raw [raw + 80#64, 256#64, espA, raw + 2128#64, 128#64, vlA, 65536#64,
          raw + 3152#64, 128#64, 65536#64] ⋆ _) mX by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hmX)
      have hrStk := ps_array64_to_region (m := mX) (a := raw + 80#64) (vs := stkA) (by omega)
        (by framecalc using hrSc); rw [h1] at hrStk
      have hrVis := ps_array64_to_region (m := mX) (a := raw + 2128#64) (vs := visA) (by omega)
        (by framecalc using hrStk); rw [h2] at hrVis
      have hrWl := ps_array64_to_region (m := mX) (a := raw + 3152#64) (vs := wlA) (by omega)
        (by framecalc using hrVis); rw [h3] at hrWl
      have hrSn := ps_array64_to_region (m := mX) (a := raw + 5200#64) (vs := snA) (by omega)
        (by framecalc using hrWl); rw [h4] at hrSn
      have hrSs := ps_array64_to_region (m := mX) (a := raw + 7248#64) (vs := ssA) (by omega)
        (by framecalc using hrSn); rw [h5] at hrSs
      have hrDs := ps_array64_to_region (m := mX) (a := raw + 9296#64) (vs := dsA) (by omega)
        (by framecalc using hrSs); rw [h6] at hrDs
      have hrTl : (region (raw + 13392#64) 16 ⋆ _) mX := ps_array64_to_region (m := mX) (by simp)
        (show (array64 (raw + 13392#64) [sdS, sdD] ⋆ _) mX by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hrDs)
      have hm7 := sf_region_merge (a := raw + 9296#64) (n₁ := 4096) (n₂ := 16) (by decide)
        (by rw [show raw + 9296#64 + 4096#64 = raw + 13392#64 by bv_omega]; fperm hrTl)
      have hm6 := sf_region_merge (a := raw + 7248#64) (n₁ := 2048) (n₂ := 4112) (by decide)
        (by rw [show raw + 7248#64 + 2048#64 = raw + 9296#64 by bv_omega]; fperm hm7)
      have hm5 := sf_region_merge (a := raw + 5200#64) (n₁ := 2048) (n₂ := 6160) (by decide)
        (by rw [show raw + 5200#64 + 2048#64 = raw + 7248#64 by bv_omega]; fperm hm6)
      have hm4 := sf_region_merge (a := raw + 3152#64) (n₁ := 2048) (n₂ := 8208) (by decide)
        (by rw [show raw + 3152#64 + 2048#64 = raw + 5200#64 by bv_omega]; fperm hm5)
      have hm3 := sf_region_merge (a := raw + 2128#64) (n₁ := 1024) (n₂ := 10256) (by decide)
        (by rw [show raw + 2128#64 + 1024#64 = raw + 3152#64 by bv_omega]; fperm hm4)
      have hm2 := sf_region_merge (a := raw + 80#64) (n₁ := 2048) (n₂ := 11280) (by decide)
        (by rw [show raw + 80#64 + 2048#64 = raw + 2128#64 by bv_omega]; fperm hm3)
      have hm1 := sf_region_merge (a := raw) (n₁ := 80) (n₂ := 13328) (by decide) (by fperm hm2)
      have hm0 := sf_region_merge (a := raw) (n₁ := 13408) (n₂ := cap' - 13408) (m := mX) (by omega)
        (by fperm hm1)
      rw [Nat.add_sub_of_le hcapGe] at hm0
      refine ⟨regs', w.live.insert raw cap', RtKeep, ?_⟩; rw [ite_eq_right hraw0]
      refine ⟨cap', AllocMap.insert_self _ _ _, by dsimp only [FRest, RtKeep] at hm0 ⊢; fperm hm0,
        fun regs'' m6 _ hm6' => ?_⟩
      have her : AllocMap.erase (w.live.insert raw cap') raw = w.live := by
        funext q; by_cases hq : q = raw
        · subst hq; simp [AllocMap.erase, hrawNone]
        · simp [AllocMap.erase, AllocMap.insert, hq]
      rw [her] at hm6'
      exact hOut ok m6 (hBackTZ regs'' m6 (by fperm hm6'))
    refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0,
      array64 (raw + 80#64 + 8#64) stkTl ⋆ array64 (raw + 2128#64) wsVis ⋆
        array64 (raw + 3152#64) wsWl ⋆ array64 (raw + 5200#64) wsSn ⋆
        array64 (raw + 7248#64) wsSs ⋆ array64 (raw + 9296#64) wsDs ⋆
        cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
          FRest,
      by
        unfold lkSfPgScratchMem lkSfWorklistMem
        dsimp only [FRest, RtKeep] at hmH ⊢
        framecalc using hmH,
      fun m4 hm4 => ?_⟩
    have hm4pg : (Eq mObjOk ⋆ Eq mObjBad ⋆ proofGateScratchMem raw (raw + 80#64) 256#64 1#64
        (raw + 2128#64) 128#64 0#64 65536#64 (raw + 3152#64) 128#64 65536#64 (proofO :: stkTl)
        wsVis wsWl ⋆
        array64 (raw + 5200#64) wsSn ⋆ array64 (raw + 7248#64) wsSs ⋆
        array64 (raw + 9296#64) wsDs ⋆ cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆
        FRest) m4 := by
      unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
      unfold lkSfPgScratchMem lkSfWorklistMem at hm4
      rw [show raw + 56#64 + 8#64 = raw + 64#64 by bv_omega,
          show raw + 56#64 + 16#64 = raw + 72#64 by bv_omega] at hm4 ⊢
      have hArrStk : array64 (raw + 80#64) (proofO :: stkTl) =
          (cell64 (raw + 80#64) proofO ⋆ array64 (raw + 80#64 + 8#64) stkTl) := rfl
      rw [hArrStk]; fperm hm4
    refine ⟨H, mObjOk, mObjBad, raw + 80#64, 256#64, 1#64, raw + 2128#64, 128#64, 0#64, 65536#64,
      raw + 3152#64, 128#64, 65536#64, proofO :: stkTl, wsVis, wsWl,
      array64 (raw + 5200#64) wsSn ⋆ array64 (raw + 7248#64) wsSs ⋆ array64 (raw + 9296#64) wsDs ⋆
        cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆ FRest,
      hRoOk, hBad, by simpa using hwsStkL, by decide, hwsVisL, by decide,
        hwsWlL, by decide, by decide,
      ⟨by simp, fun k hk hkw => by
        have hk0 : k = 0 := by change k < 1 at hk; omega
        subst hk0; exact Or.inr ⟨hRoOk, hBad, proofExpr, hPrf⟩⟩,
      ⟨Nat.zero_le _, fun _ hk => by simp at hk⟩,
      by fperm hm4pg,
      fun steps0 esp0 vl0 stk1 vis1 wl1 m5 hstk1L hvis1L hwl1L _ hst0Le hVisOk1 hm5 => ?_⟩
    have hm5' : (Eq mObjOk ⋆ Eq mObjBad ⋆
        proofGateScratchMem raw (raw + 80#64) 256#64 esp0 (raw + 2128#64) 128#64 vl0 65536#64
          (raw + 3152#64) 128#64 65536#64 stk1 vis1 wl1 ⋆
        array64 (raw + 5200#64) wsSn ⋆ array64 (raw + 7248#64) wsSs ⋆
        array64 (raw + 9296#64) wsDs ⋆ cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆
        FRest) m5 := by fperm hm5
    refine ⟨esp0,
      _, by unfold proofGateScratchMem proofGateScratchHdrMem at hm5'; framecalc using hm5', ?_⟩
    by_cases hesp : esp0 ≠ 0#64
    · rw [ite_eq_left hesp]
      exact hFreeScratch 0#32 esp0 vl0 stk1 vis1 wl1 wsSn wsSs wsDs sdS0 sdD0 m5
        (by rw [hstk1L]; simpa using hwsStkL) (by omega) (by omega) hwsSnL hwsSsL hwsDsL hm5'
    rw [ite_eq_right hesp]
    refine ⟨vl0.toNat, ?_⟩
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hm5'
    let FSeedRest : Mem 64 → Prop :=
      cell64 raw (raw + 80#64) ⋆ cell64 (raw + 8#64) 256#64 ⋆ cell64 (raw + 16#64) esp0 ⋆
      cell64 (raw + 24#64) (raw + 2128#64) ⋆ cell64 (raw + 32#64) 128#64 ⋆
      cell64 (raw + 48#64) 65536#64 ⋆ cell64 (raw + 56#64) (raw + 3152#64) ⋆
      cell64 (raw + 56#64 + 8#64) 128#64 ⋆ cell64 (raw + 56#64 + 16#64) 65536#64 ⋆
      array64 (raw + 80#64) stk1 ⋆ array64 (raw + 3152#64) wl1 ⋆
      cell64 (raw + 13392#64) sdS0 ⋆ cell64 (raw + 13400#64) sdD0 ⋆ FRest
    refine ps_seed_loop (FRest := FSeedRest) (by omega) hVisOk1
      (fun snA ssA dsA mF hsn hss hds hmF =>
        hFreeScratch 0#32 esp0 vl0 stk1 vis1 wl1 snA ssA dsA sdS0 sdD0 mF
          (by rw [hstk1L]; simpa using hwsStkL) (by omega) (by omega) hsn hss hds
          (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
              dsimp only [FSeedRest] at hmF; fperm hmF))
      (fun sl0 ds0 sn1 ss1 ds1 m6 hInv1 hm6 => ⟨65537 - steps0.toNat,
        ps_dfs_loop hRoOk hBad
          (fun nmP mX P hnm hmX K hK => hEnvIsClean nmP mX
            (P ⋆ MultiHeapInv rt regs' (w.live.insert raw cap') ⋆
             region (raw + 13408#64) (cap' - 13408) ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)
            hnm (by dsimp only [FRest] at hmX; fperm hmX) K hK)
          (fun nmP mX P hnm hmX K hK0 hKci => hEnvFind nmP mX
            (P ⋆ MultiHeapInv rt regs' (w.live.insert raw cap') ⋆
             region (raw + 13408#64) (cap' - 13408) ⋆ lkRtMetaMem rt w.rm ⋆
             lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)
            hnm (by dsimp only [FRest] at hmX; fperm hmX) K hK0 hKci)
          hFreeScratch (65537 - steps0.toNat) steps0 sl0 ds0 esp0 vl0 sdS0 sdD0
          stk1 vis1 wl1 sn1 ss1 ds1 m6 hst0Le (Nat.le_refl _)
          (by rw [hstk1L]; simpa using hwsStkL) (by omega) (by omega) hInv1
          (by unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
              dsimp only [FSeedRest] at hm6; fperm hm6)⟩)
      vl0.toNat 0#64 0#64 0#64 wsSn wsSs wsDs m5 (by simp) (Nat.zero_le _)
      ⟨hwsSnL, hwsSsL, hwsDsL, by decide, by decide, fun _ h => by simp at h,
        fun _ h => by simp at h⟩
      (by dsimp only [FSeedRest]; fperm hm5')
  -- Fast-path O(1) clean-bit check!
  refine hEnvCleanValid m (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ F) (by fperm hm) _
    fun cv _ => ?_
  dsimp only
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv]; exact hSlow
  rw [ite_eq_right hcv]
  have hmLiftObj : ∀ {a v}, RoCell64 mObjOk a v → ∃ Rf, (cell64 a v ⋆ Rf) m := fun ⟨Rc, hmc⟩ =>
    ⟨Rc ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      Eq mObjBad ⋆ Eq mEnv ⋆ F),
      by have h1 := sep_mono (P := Eq mObjOk) (fun _ hx =>
        hx ▸ hmc) (by fperm hmSp : (Eq mObjOk ⋆ _) m); fperm h1⟩
  obtain ⟨Rh, hmH⟩ := hmLiftObj hpCellH
  refine Or.inr (Or.inr ⟨pHdr, Rh, hpNe, hpEv, hmH, ?_⟩)
  dsimp only
  by_cases htg4 : hdrTag pHdr ≠ 4#32; · rw [ite_eq_left htg4]; exact hSlow
  rw [ite_eq_right htg4]
  have htg4Eq : hdrTag pHdr = 4#32 := Classical.not_not.mp htg4
  cases proofExpr with
  | const nm us =>
    rcases hPrf with ⟨nmP, usP, hct, hnm, _, _⟩
    obtain ⟨_, _, _, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRoOk (ps_liveCtor_good hct)
    obtain ⟨Rus, hmUs⟩ := hmLiftObj (ps_roArr1 harr)
    refine ⟨usP, Rus, by simpa [show proofO + 8#64 + 8#64 = proofO + 16#64 by bv_omega] using hmUs,
      ?_⟩
    dsimp only; by_cases hus1 : usP ≠ 1#64; · rw [ite_eq_left hus1]; exact hSlow
    rw [ite_eq_right hus1]
    obtain ⟨Rnm, hmNm⟩ := hmLiftObj (ps_roArr0 harr)
    refine ⟨nmP, Rnm, by simpa using hmNm, ?_⟩
    refine hEnvIsClean nmP m _ ⟨hRoOk, hBad, nm, hnm⟩ (by fperm hmSp) _ fun icl _ => ?_
    dsimp only; by_cases hic : icl ≠ 0#32
    · rw [ite_eq_left hic]; exact hOut 1#32 m hm
    · rw [ite_eq_right hic]; exact hSlow
  | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    have hBad4 : hdrTag pHdr ≠ 4#32 := by
      have hne4 : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8}, t ≠ 4 → t < 16 →
          LkTwoZoneCtor H LkPersistMap.empty proofO t objs sc → hdrTag pHdr ≠ 4#32 := by
        intro t objs sc ht htLt hct
        obtain ⟨hdr', _, _, htg', _, hcH', _, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRoOk (ps_liveCtor_good hct)
        rw [Accel.Hook.ProofsBase.roCell64_det hpCellH hcH', htg']
        intro heq; apply ht
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      first
      | (rcases hPrf with ⟨_, hct, _⟩; exact hne4 (by decide) (by decide) hct)
      | (rcases hPrf with ⟨_, _, hct, _⟩; exact hne4 (by decide) (by decide) hct)
      | (rcases hPrf with ⟨_, _, _, hct, _⟩; exact hne4 (by decide) (by decide) hct)
      | (rcases hPrf with ⟨_, _, _, _, hct, _⟩; exact hne4 (by decide) (by decide) hct)
    exact absurd htg4Eq hBad4

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfDfsScanMr128Specs
#assert_std3 lkSfStd3Mr128Specs
#assert_std3 lkSfCheckExprStd3Mr128Spec
#assert_std3 lkSfCheckExprStd3Mr128Spec_mono
#assert_std3 plug_checkExprStd3_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugStd3
