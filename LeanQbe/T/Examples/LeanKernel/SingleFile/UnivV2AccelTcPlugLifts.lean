/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Cb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbLifts
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 Full 32-Function `sfV2AccelCbEnv` Lifts (`SingleFile/UnivV2AccelTcPlugLifts`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) lifts of all `32` compiled C0
functions in `sfV2AccelCbEnv ro Ψ Γbase` using MR 128 safe-miss RO/std3/pin/fastpath/TC specs:

1. `sfV2AccelCbEnv_has_accel_cb_mr128`: lifts unified `lk_sf_v2_accel_cb` directly into
   `sfV2AccelCbEnv ro Ψ Γbase` with `lkRoNatToU64SafeSpec`, `lkRoSizedBytesLenSafeSpec`,
   `lkRoSizedBytesCopySafeSpec`, `lkRoRecognizeWpTriggerSafeSpec`,
   `Env.ProofsUpstreamBase.lkNameEqSpec`, `lkSfCheckExprStd3Mr128Spec`,
   `lkScFastAppLitEqMr128Spec`, `lkExprEqualHeapSpec`, `lkCpp0MkProdNatNatGenSpec`,
   `lkCpp0MkResOkPairGenSpec`, and arbitrary monotone `S_chk` / `S_deq`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugLifts

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec
open Core.Spec
open Env.Spec
open Env.Std3CleanCacheWp (lkEnvConstProofFastpathSpec)
open TypeChecker.Spec TypeChecker.EngineWpState
open TypeChecker.EngineProofs (lkTcInitSpec)
open Accel.Hook.Spec Accel.Hook.DispatchWp
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore NativeBinWp
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec lkSfVerifyEnvPinnedRealSpec_mono)
open UnivModeVTotalSafeBase
open UnivModeVTotalSafeCb
open UnivModeVTotalSafeGates
open UnivModeVTotalSafeAll
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec lkDecExtCoreSpec_mono)
open UnivV2AccelTcSafeTopBridgeBase (lkTcDestroyExtCoreSpec lkTcDestroyExtCoreSpec_mono)
open UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec lkExprMkConstExtSpec
   lkLitMkExtSpec_mono lkExprMkLitExtSpec_mono lkExprMkAppExtSpec_mono lkExprMkConstExtSpec_mono)
open UnivTcCicUnifiedWpExprEq (lkExprEqualHeapSpec)
open UnivV2AccelTcSafeBase
open UnivV2AccelTcSafeModeVWp
open UnivV2AccelTcSafeNb5Wp
open UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeCbLifts
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo3 UnivV2AccelTcPlugStd3

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "architecture-independence violation: imported {arch}"

private theorem pl_lift_base {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    (hxb : EnvXFree Γ) {g : String} {as bs : List Ty} {S : Spec as bs}
    (hg : Γ.Has g S) (hnin : g ∉ fs.map Fn.name) : (foldFnEnv ro Ψ Γ fs).Has g S :=
  fun xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb _ _ _ _ _ _ X _ (hg xs m Q X hs)

private theorem pl_lift_prefix {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {pre post : List Fn}
    (hxb : EnvXFree Γ) {g : String} {as bs : List Ty} {S : Spec as bs}
    (hg : (foldFnEnv ro Ψ Γ pre).Has g S) (hnin : g ∉ post.map Fn.name) :
    (foldFnEnv ro Ψ Γ (pre ++ post)).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem hnin]
  exact foldFnEnv_xFree ro Ψ Γ pre _ _ _ _ _ _ X _ (hg xs m Q X hs)

private theorem pl_roIsPtr_mono : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hi => hi _ _ h

private theorem pl_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h0, hQ⟩ | ⟨h1, hQ⟩ | ⟨hdr, R, h0, h1, hm, hQ⟩
  · exact Or.inl ⟨h0, hi _ _ hQ⟩
  · exact Or.inr (Or.inl ⟨h1, hi _ _ hQ⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, h0, h1, hm, hi _ _ hQ⟩)

private theorem pl_roCtorGet_mono : SpecMono lkRoCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hQ⟩ hi => ⟨v, R, hm, hi _ _ hQ⟩

private theorem pl_roExprGnd_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, a, b, c, d, hq⟩ | ⟨hdr, d, R, a, b, c, e, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, a, b, c, e, hi _ _ hq⟩)

private theorem pl_roExtNat_mono : SpecMono lkRoExtractNatLitSpec := by
  rintro ⟨e, outP, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨a, hq⟩ | ⟨h1, R, a, b, c, d, hq⟩ | ⟨h1, l, R, a, b, c, d, f, hq⟩ |
    ⟨h1, l, lh, R, a, b, c, d, f, g, hq1, hq2⟩ | ⟨h1, l, lh, n, old, R, a, b, c, d, f, g, hm, hk⟩ |
    ⟨mr, h1, l, R, a, b, c, d, f, g, hm, hq⟩ |
    ⟨mr, h1, l, lh, R, a, b, c, d, f, g, h8, h9, h10, hm, hq⟩ |
    ⟨mr, h1, l, lh, n, old, R, a, b, c, d, f, g, h8, h9, h10, h11, hm, hk⟩
  · exact Or.inl ⟨a, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨h1, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, l, R, a, b, c, d, f, hi _ _ hq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, l, lh, R, a, b, c, d, f, g, hq1, hi _ _ hq2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h1, l, lh, n, old, R, a, b, c, d, f, g, hm, fun m' hm' => hi _ _ (hk m' hm')⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mr, h1, l, R, a, b, c, d, f, g, hm, hi _ _ hq⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨mr, h1, l, lh, R, a, b, c, d, f, g, h8, h9, h10, hm, hi _ _ hq⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨mr, h1, l, lh, n, old, R, a, b, c, d, f, g, h8, h9, h10, h11, hm,
        fun m' hm' => hi _ _ (hk m' hm')⟩))))))

private theorem pl_upNameEq_mono : SpecMono Env.ProofsUpstreamBase.lkNameEqSpec :=
  TypeChecker.EngineWpState.lkNameEqSpec_mono

private theorem pl_inc_mono : SpecMono lkIncSpec :=
  TypeChecker.EngineWpState.lkIncSpec_mono

private theorem pl_dec_mono : SpecMono lkDecExtCoreSpec :=
  fun _ _ _ _ _ _ h hi => lkDecExtCoreSpec_mono h hi

private theorem pl_tcInit_mono : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, s, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, R, hm, hk1⟩ hi
  exact ⟨p, R, hm, fun m' hm' => hi _ _ (hk1 m' hm')⟩

private theorem pl_natU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨a, b, c, d, hm, hk⟩
    exact ⟨a, b, c, d, hm, fun p m' ho => hi _ _ (hk p m' ho)⟩

private theorem pl_litMk_mono : SpecMono (lkLitMkExtSpec 0) :=
  fun _ _ _ _ _ _ h hi => lkLitMkExtSpec_mono h hi

private theorem pl_exprMkLit_mono : SpecMono lkExprMkLitExtSpec :=
  fun _ _ _ _ _ _ h hi => lkExprMkLitExtSpec_mono h hi

private theorem pl_mkNatLit_mono :
    SpecMono (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkNatLitExprSpec] at h ⊢
  refine lkCps_mono pl_litMk_mono h fun ⟨lit, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hl : lit = 0#64
  · rw [ite_eq_left hl] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hl] at h1 ⊢
    exact lkCps_mono pl_exprMkLit_mono h1 fun _ _ h2 => hi _ _ h2

private theorem pl_exprMkApp_mono : SpecMono lkExprMkAppExtSpec :=
  fun _ _ _ _ _ _ h hi => lkExprMkAppExtSpec_mono h hi

private theorem pl_exprMkConst_mono : SpecMono lkExprMkConstExtSpec :=
  fun _ _ _ _ _ _ h hi => lkExprMkConstExtSpec_mono h hi

private theorem pl_mkProd_mono :
    SpecMono (lkCpp0MkProdNatNatGenSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
      lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec) := by
  rintro ⟨rt, pH, rcN, oN, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkProdNatNatGenSpec] at h ⊢
  refine lkCps_mono pl_mkNatLit_mono h fun ⟨rcE, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases h10 : rcE = 0#64
  · rw [ite_eq_left h10] at h1 ⊢
    exact lkCps_mono pl_dec_mono h1 fun _ _ h2 => hi _ _ h2
  rw [ite_eq_right h10] at h1 ⊢
  refine lkCps_mono pl_mkNatLit_mono h1 fun ⟨oE, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases h20 : oE = 0#64
  · rw [ite_eq_left h20] at h2 ⊢
    exact lkCps_mono pl_dec_mono h2 fun _ _ h3 => hi _ _ h3
  rw [ite_eq_right h20] at h2 ⊢
  refine lkCps_mono pl_inc_mono h2 fun () m3 h3 =>
    lkCps_mono pl_exprMkApp_mono h3 fun ⟨a1, ⟨⟩⟩ m4 h4 => ?_
  dsimp only at h4 ⊢; by_cases ha : a1 = 0#64
  · rw [ite_eq_left ha] at h4 ⊢
    exact lkCps_mono pl_dec_mono h4 fun _ _ h5 => hi _ _ h5
  · rw [ite_eq_right ha] at h4 ⊢
    exact lkCps_mono pl_exprMkApp_mono h4 fun _ _ h5 => hi _ _ h5

private theorem pl_mkResOk_mono :
    SpecMono (lkCpp0MkResOkPairGenSpec
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
      lkIncSpec lkExprMkAppExtSpec) := by
  rintro ⟨rt, rH, pH, rcN, oN, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkCpp0MkResOkPairGenSpec] at h ⊢
  refine lkCps_mono pl_mkProd_mono h fun ⟨pr, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hp : pr = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hp] at h1 ⊢
    exact lkCps_mono pl_inc_mono h1 fun () m2 h2 =>
      lkCps_mono pl_exprMkApp_mono h2 fun _ _ h3 => hi _ _ h3

private theorem pl_fp_mono :
    SpecMono (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec) := by
  have hEqM : Env.Std3CleanCacheWp.ScSpecMono lkExprEqualHeapSpec :=
    fun _ _ _ _ _ _ ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hQ⟩ hi => ⟨M, H, addrs, F, ea, eb, regs, live, mR, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      fun res regs' m' hg hm hr => hi _ _ (hQ res regs' m' hg hm hr)⟩
  rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine Env.Std3CleanCacheWp.scCps_mono Env.Std3CleanCacheWp.lkEnvCleanValidSpec_mono h
    fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨ et0 = 0#64 ∨ (et0 &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
    dsimp only [lkObjTagSpec] at h ⊢; by_cases hsc : isTaggedScalar p = true
    · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
    h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases ht4 : tg ≠ 4#32; · rw [ite_eq_left ht4] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht4] at h2 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi =>
    ⟨v, R, hm, hi _ _ hq⟩)
    h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hu1 : us ≠ 1#64; · rw [ite_eq_left hu1] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hu1] at h3 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi =>
    ⟨v, R, hm, hi _ _ hq⟩)
    h3 fun ⟨nm, ⟨⟩⟩ m4 h4 => ?_
  refine Env.Std3CleanCacheWp.scCps_mono Env.Std3CleanCacheWp.lkEnvFindCleanCinfoSpec_mono h4
    fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right hci] at h5 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3,
    hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases hlp : lps ≠ 1#64; · rw [ite_eq_left hlp] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right hlp] at h6 ⊢
  refine Env.Std3CleanCacheWp.scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3,
    hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h6 fun ⟨cty, ⟨⟩⟩ m7 h7 => ?_
  refine Env.Std3CleanCacheWp.scCps_mono lkScFastAppLitEqMr128Spec_mono h7
    fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hfe] at h8 ⊢
  by_cases hrt : rt0 = 0#64; · rw [ite_eq_left hrt] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hrt] at h8 ⊢
  exact Env.Std3CleanCacheWp.scCps_mono hEqM h8 fun _ _ hq => hi _ _ hq

private theorem pl_extractArgsSafe_mono :
    SpecMono (lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
      lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec) := by
  rintro ⟨aB0, aB1, aWc, aHwp, maxW, out, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNbExtractArgsSpec, lkCps] at h ⊢
  refine pl_roExtNat_mono _ _ _ _ _ _ h fun ⟨ok0, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases h10 : ok0 = 0#32; · rw [ite_eq_left h10] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right h10] at h1 ⊢
  refine pl_roExtNat_mono _ _ _ _ _ _ h1 fun ⟨ok1, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases h20 : ok1 = 0#32; · rw [ite_eq_left h20] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right h20] at h2 ⊢
  refine pl_roExtNat_mono _ _ _ _ _ _ h2 fun ⟨ok2, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases h30 : ok2 = 0#32; · rw [ite_eq_left h30] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right h30] at h3 ⊢; rcases h3 with ⟨wNat, Rw, hmw, hk4⟩
  refine ⟨wNat, Rw, hmw, fun m4 hm4 =>
    lkRoNatToU64SafeSpec_mono _ _ _ _ _ _ (hk4 m4 hm4) fun ⟨ok3, ⟨⟩⟩ m5 h5 => ?_⟩
  dsimp only at h5 ⊢; by_cases h40 : ok3 = 0#32; · rw [ite_eq_left h40] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right h40] at h5 ⊢; rcases h5 with ⟨wc, Rwc, hmwc, h5b⟩
  refine ⟨wc, Rwc, hmwc, ?_⟩
  by_cases hgt : maxW.ult wc = true; · rw [ite_eq_left hgt] at h5b ⊢; exact hi _ _ h5b
  rw [ite_eq_right hgt] at h5b ⊢; rcases h5b with ⟨b0N, Rb0, hmb0, h6c⟩
  refine ⟨b0N, Rb0, hmb0, lkRoSizedBytesLenSafeSpec_mono _ _ _ _ _ _ h6c fun ⟨ok4, ⟨⟩⟩ m6 h6 => ?_⟩
  dsimp only at h6 ⊢; by_cases h50 : ok4 = 0#32; · rw [ite_eq_left h50] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right h50] at h6 ⊢; rcases h6 with ⟨b1N, Rb1, hmb1, h7c⟩
  refine ⟨b1N, Rb1, hmb1, lkRoSizedBytesLenSafeSpec_mono _ _ _ _ _ _ h7c fun ⟨ok5, ⟨⟩⟩ m7 h7 => ?_⟩
  dsimp only at h7 ⊢; by_cases h60 : ok5 = 0#32; · rw [ite_eq_left h60] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right h60] at h7 ⊢; rcases h7 with ⟨l0, l1, wc7, Rl7, hml7, h7b⟩
  refine ⟨l0, l1, wc7, Rl7, hml7, ?_⟩
  by_cases hov : (0x1000000000#64 : BitVec 64).ult l0 = true ∨
      ((0x1000000000#64 : BitVec 64) - l0).ult l1 = true ∨
      ((0x1000000000#64 : BitVec 64) - l0 - l1).ult wc7 = true
  · rw [ite_eq_left hov] at h7b ⊢; exact hi _ _ h7b
  rw [ite_eq_right hov] at h7b ⊢
  refine pl_roIsPtr_mono _ _ _ _ _ _ h7b fun ⟨ip, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hip] at h8 ⊢
  refine pl_roExprGnd_mono _ _ _ _ _ _ h8 fun ⟨gd, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases hgd : gd = 0#32; · rw [ite_eq_left hgd] at h9 ⊢; exact hi _ _ h9
  rw [ite_eq_right hgd] at h9 ⊢; rcases h9 with ⟨oldP, Rp, hmp, hk10⟩
  exact ⟨oldP, Rp, hmp, fun m10 hm10 => hi _ _ (hk10 m10 hm10)⟩

private theorem pl_allocCopySafe_mono :
    SpecMono (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec
      lkRoSizedBytesCopySafeSpec) := by
  rintro ⟨rt, natO, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨blen, R0, hm0, h⟩ hi
  refine ⟨blen, R0, hm0, lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨buf, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢; by_cases hb : buf = 0#64; · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine lkCps_mono lkRoSizedBytesCopySafeSpec_mono h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢; by_cases ho : ok = 0#32
  · rw [ite_eq_left ho] at h2 ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun _ _ h3 => hi _ _ h3
  · rw [ite_eq_right ho] at h2 ⊢; rcases h2 with ⟨gotLen, R2, hm2, h2b⟩
    refine ⟨gotLen, R2, hm2, ?_⟩
    by_cases hne : gotLen ≠ blen
    · rw [ite_eq_left hne] at h2b ⊢
      exact lkCps_mono c0MheapFreeSpec_mono_d2 h2b fun _ _ h3 => hi _ _ h3
    · rw [ite_eq_right hne] at h2b ⊢; exact hi _ _ h2b

private theorem pl_mkAppBn_mono {S_in : Spec [i64] []} {S_ml : Spec [i64, i64] [i64]}
    {S_ap : Spec [i64, i64, i64] [i64]}
    (hInM : SpecMono S_in) (hMlM : SpecMono S_ml) (hApM : SpecMono S_ap) :
    SpecMono (lkSfNbMkAppBorrowedNatSpec S_in S_ml S_ap) := by
  rintro ⟨rt, hd, no, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hInM h fun () m1 h1 => lkCps_mono hMlM h1 fun ⟨l, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hl : l = 0#64
  · rw [ite_eq_left hl] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right hl] at h2 ⊢
    exact lkCps_mono hInM h2 fun () m3 h3 => lkCps_mono hApM h3 hi

private theorem pl_mkU64_mono {S_na S_ml : Spec [i64, i64] [i64]} {S_in : Spec [i64] []}
    {S_ap : Spec [i64, i64, i64] [i64]}
    (hNaM : SpecMono S_na) (hMlM : SpecMono S_ml) (hInM : SpecMono S_in) (hApM : SpecMono S_ap) :
    SpecMono (lkSfNbMkU64ExprSpec S_na S_ml S_in S_ap) := by
  rintro ⟨rt, hd, rc, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono hNaM h fun ⟨rn, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hrn : rn = 0#64
  · rw [ite_eq_left hrn] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hrn] at h1 ⊢
    refine lkCps_mono hMlM h1 fun ⟨rl, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
    by_cases hrl : rl = 0#64
    · rw [ite_eq_left hrl] at h2 ⊢; exact hi _ _ h2
    · rw [ite_eq_right hrl] at h2 ⊢
      exact lkCps_mono hInM h2 fun () m3 h3 => lkCps_mono hApM h3 hi

private theorem pl_allocWork_mono :
    SpecMono (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) := by
  rintro ⟨rt, len, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨p, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hp] at h1 ⊢
    exact lkCps_mono lkSfNbZeroBytesSpec_mono h1 fun () _ hq => hi _ _ hq

private theorem pl_mkExpNb_mono {S_bn S_u6 : Spec [i64, i64, i64] [i64]} {S_in : Spec [i64] []}
    {S_de : Spec [i64, i64] [i32]} {S_ap : Spec [i64, i64, i64] [i64]}
    (hBnM : SpecMono S_bn) (hU6M : SpecMono S_u6) (hInM : SpecMono S_in)
    (hDeM : SpecMono S_de) (hApM : SpecMono S_ap) :
    SpecMono (lkSfNbMkExpectedTypeSpec S_bn S_u6 S_in S_de S_ap) := by
  rintro ⟨rt, nc, tr, ⟨⟩⟩ m Q1 Q2 _ _ ⟨shs, idx, sh, R0, hm0, h⟩ hi
  refine ⟨shs, idx, sh, R0, hm0, ?_⟩
  by_cases hsh : sh = 0#64
  · rw [ite_eq_left hsh] at h ⊢; exact hi _ _ h
  rw [ite_eq_right hsh] at h ⊢; rcases h with ⟨sb, b0, R1, hm1, h1⟩
  refine ⟨sb, b0, R1, hm1, lkCps_mono hBnM h1 fun ⟨e0, ⟨⟩⟩ m1 h1b => ?_⟩; dsimp only at h1b ⊢
  by_cases hb0 : e0 = 0#64
  · rw [ite_eq_left hb0] at h1b ⊢; exact hi _ _ h1b
  rw [ite_eq_right hb0] at h1b ⊢; rcases h1b with ⟨sb1, b1, R2, hm2, h2⟩
  refine ⟨sb1, b1, R2, hm2, lkCps_mono hBnM h2 fun ⟨e1, ⟨⟩⟩ m2 h2b => ?_⟩; dsimp only at h2b ⊢
  by_cases hb1 : e1 = 0#64
  · rw [ite_eq_left hb1] at h2b ⊢; exact lkCps_mono hDeM h2b fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hb1] at h2b ⊢; rcases h2b with ⟨zb, wc, R3, hm3, h3⟩
  refine ⟨zb, wc, R3, hm3, lkCps_mono hU6M h3 fun ⟨e2, ⟨⟩⟩ m3 h3b => ?_⟩; dsimp only at h3b ⊢
  by_cases hb2 : e2 = 0#64
  · rw [ite_eq_left hb2] at h3b ⊢
    exact lkCps_mono hDeM h3b fun _ _ h4 => lkCps_mono hDeM h4 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hb2] at h3b ⊢
  refine lkCps_mono hInM h3b fun () m4 h4 => lkCps_mono hApM h4 fun ⟨a1, ⟨⟩⟩ m5 h5 => ?_
  dsimp only at h5 ⊢
  by_cases ha1 : a1 = 0#64
  · rw [ite_eq_left ha1] at h5 ⊢
    exact lkCps_mono hDeM h5 fun _ _ h6 => lkCps_mono hDeM h6 fun _ _ h7 =>
      lkCps_mono hDeM h7 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right ha1] at h5 ⊢
  refine lkCps_mono hApM h5 fun ⟨a2, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases ha2 : a2 = 0#64
  · rw [ite_eq_left ha2] at h6 ⊢
    exact lkCps_mono hDeM h6 fun _ _ h7 => lkCps_mono hDeM h7 fun _ _ h8 =>
      lkCps_mono hDeM h8 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right ha2] at h6 ⊢
  exact lkCps_mono hApM h6 fun ⟨a3, ⟨⟩⟩ _ h7 => lkCps_mono hDeM h7 fun _ _ h8 =>
    lkCps_mono hDeM h8 fun _ _ h9 => lkCps_mono hDeM h9 fun _ _ hq => hi _ _ hq

private theorem pl_runBin_mono {ro : RoState} {Ψ : CodeSpecEnv}
    (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_ac : Spec [i64, i64, i64] [i64]} {S_aw : Spec [i64, i64] [i64]}
    {S_u6 : Spec [i64, i64, i64] [i64]}
    (hAcM : SpecMono S_ac) (hAwM : SpecMono S_aw) (hU6M : SpecMono S_u6) :
    SpecMono (lkSfNbRunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec S_u6) := by
  rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q1 Q2 _ _ ⟨tr, tb, idx, b0n, b0l, b1l, wc, R0, hm0, h0⟩ hi
  refine ⟨tr, tb, idx, b0n, b0l, b1l, wc, R0, hm0,
    lkCps_mono hAcM h0 fun ⟨r0, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hr0 : r0 = 0#64
  · rw [ite_eq_left hr0] at h1 ⊢
    dsimp only [sfPropOomToWctx] at h1 ⊢
    rcases h1 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  rw [ite_eq_right hr0] at h1 ⊢; rcases h1 with ⟨b1n, R1, hm1, h1⟩
  refine ⟨b1n, R1, hm1, lkCps_mono hAcM h1 fun ⟨r1, ⟨⟩⟩ m2 h2 => ?_⟩
  dsimp only at h2 ⊢
  by_cases hr1 : r1 = 0#64
  · rw [ite_eq_left hr1] at h2 ⊢
    refine lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun () m3 h3 => ?_
    dsimp only [sfPropOomToWctx] at h3 ⊢
    rcases h3 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  rw [ite_eq_right hr1] at h2 ⊢
  refine lkCps_mono hAwM h2 fun ⟨rwk, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hrw : rwk = 0#64
  · rw [ite_eq_left hrw] at h3 ⊢
    refine lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () m4 h4 =>
      lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () m5 h5 => ?_
    dsimp only [sfPropOomToWctx] at h5 ⊢
    rcases h5 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  rw [ite_eq_right hrw] at h3 ⊢; rcases h3 with ⟨fnP, Rf, hmfn, hΨ⟩
  refine ⟨fnP, Rf, hmfn, hΨM _ _ _ _ _ _ _ _ _ hΨ (fun ⟨rc, ⟨⟩⟩ m4 h4 =>
    lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () m5 h5 =>
    lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun () m6 h6 =>
    lkCps_mono c0MheapFreeSpec_mono_d2 h6 fun () m7 ⟨u6, Ru, hmu, h7⟩ =>
      ⟨u6, Ru, hmu, lkCps_mono hU6M h7 fun ⟨oe, ⟨⟩⟩ m8 h8 => by
        dsimp only at h8 ⊢
        by_cases ho : oe = 0#64
        · rw [ite_eq_left ho] at h8 ⊢
          dsimp only [sfPropOomToWctx] at h8 ⊢
          rcases h8 with ⟨o, R, hm, hk⟩; exact ⟨o, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
        · rw [ite_eq_right ho] at h8 ⊢; exact hi _ _ h8⟩)⟩

private theorem pl_nbGates_mono {S_s3 : Spec [i64, i64, i64] [i32]}
    {S_pi : Spec [i64, i64, i64, i64] [i32]} {S_cp : Spec [i64, i64, i64] [i32]}
    {S_rb : Spec [i64, i64, i64] [i64]}
    (hS3M : SpecMono S_s3) (hPiM : SpecMono S_pi) (hCpM : SpecMono S_cp) (hRbM : SpecMono S_rb) :
    SpecMono (lkSfNbCbGatesSpec S_s3 S_pi S_cp S_rb) := by
  rintro ⟨rt, wctx, nc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨env, tr, pe, R0, hm0, h0⟩ hi
  refine ⟨env, tr, pe, R0, hm0, lkCps_mono hS3M h0 fun ⟨ok1, ⟨⟩⟩ m1 h1 => ?_⟩; dsimp only at h1 ⊢
  by_cases g1 : ok1 = 0#32
  · rw [ite_eq_left g1] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right g1] at h1 ⊢; rcases h1 with ⟨pi, np, R1, hm1, h1⟩
  refine ⟨pi, np, R1, hm1, lkCps_mono hPiM h1 fun ⟨ok2, ⟨⟩⟩ m2 h2 => ?_⟩; dsimp only at h2 ⊢
  by_cases g2 : ok2 = 0#32
  · rw [ite_eq_left g2] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g2] at h2 ⊢
  refine lkCps_mono hCpM h2 fun ⟨ok3, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases g3 : ok3 = 0#32
  · rw [ite_eq_left g3] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right g3] at h3 ⊢; exact lkCps_mono hRbM h3 hi

private theorem pl_recTrig_mono (ro : RoState)
    {S_ext : Spec [i64, i64, i64, i64, i64, i64] [i32]} (hExtM : SpecMono S_ext) :
    SpecMono (lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec (lkSfNbTableFindRealSpec ro) S_ext) := by
  rintro ⟨e, tbl, nE, out, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfNbRecognizeTriggerSpec, lkCps] at h ⊢
  refine pl_roIsPtr_mono _ _ _ _ _ _ h fun ⟨ip0, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases h0 : ip0 = 0#32; · rw [ite_eq_left h0] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right h0] at h1 ⊢
  refine pl_roObjTag_mono _ _ _ _ _ _ h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases ht0 : tg0 ≠ 5#32; · rw [ite_eq_left ht0] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht0] at h2 ⊢
  refine pl_roExprGnd_mono _ _ _ _ _ _ h2 fun ⟨gd0, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hg0 : gd0 = 0#32; · rw [ite_eq_left hg0] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hg0] at h3 ⊢
  refine pl_roCtorGet_mono _ _ _ _ _ _ h3 fun ⟨_, ⟨⟩⟩ _ h4 =>
    pl_roCtorGet_mono _ _ _ _ _ _ h4 fun ⟨_, ⟨⟩⟩ _ h5 =>
    pl_roIsPtr_mono _ _ _ _ _ _ h5 fun ⟨ip1, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases h1p : ip1 = 0#32; · rw [ite_eq_left h1p] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right h1p] at h6 ⊢
  refine pl_roObjTag_mono _ _ _ _ _ _ h6 fun ⟨tg1, ⟨⟩⟩ m7 h7 => ?_; dsimp only at h7 ⊢
  by_cases ht1 : tg1 ≠ 5#32; · rw [ite_eq_left ht1] at h7 ⊢; exact hi _ _ h7
  rw [ite_eq_right ht1] at h7 ⊢
  refine pl_roCtorGet_mono _ _ _ _ _ _ h7 fun ⟨_, ⟨⟩⟩ _ h8 =>
    pl_roCtorGet_mono _ _ _ _ _ _ h8 fun ⟨_, ⟨⟩⟩ _ h9 =>
    pl_roIsPtr_mono _ _ _ _ _ _ h9 fun ⟨ip2, ⟨⟩⟩ m10 h10 => ?_; dsimp only at h10 ⊢
  by_cases h2p : ip2 = 0#32; · rw [ite_eq_left h2p] at h10 ⊢; exact hi _ _ h10
  rw [ite_eq_right h2p] at h10 ⊢
  refine pl_roObjTag_mono _ _ _ _ _ _ h10 fun ⟨tg2, ⟨⟩⟩ m11 h11 => ?_; dsimp only at h11 ⊢
  by_cases ht2 : tg2 ≠ 5#32; · rw [ite_eq_left ht2] at h11 ⊢; exact hi _ _ h11
  rw [ite_eq_right ht2] at h11 ⊢
  refine pl_roCtorGet_mono _ _ _ _ _ _ h11 fun ⟨_, ⟨⟩⟩ _ h12 =>
    pl_roCtorGet_mono _ _ _ _ _ _ h12 fun ⟨_, ⟨⟩⟩ _ h13 =>
    pl_roIsPtr_mono _ _ _ _ _ _ h13 fun ⟨ip3, ⟨⟩⟩ m14 h14 => ?_; dsimp only at h14 ⊢
  by_cases h3p : ip3 = 0#32; · rw [ite_eq_left h3p] at h14 ⊢; exact hi _ _ h14
  rw [ite_eq_right h3p] at h14 ⊢
  refine pl_roObjTag_mono _ _ _ _ _ _ h14 fun ⟨tg3, ⟨⟩⟩ m15 h15 => ?_; dsimp only at h15 ⊢
  by_cases ht3 : tg3 ≠ 5#32; · rw [ite_eq_left ht3] at h15 ⊢; exact hi _ _ h15
  rw [ite_eq_right ht3] at h15 ⊢
  refine pl_roCtorGet_mono _ _ _ _ _ _ h15 fun ⟨_, ⟨⟩⟩ _ h16 =>
    pl_roCtorGet_mono _ _ _ _ _ _ h16 fun ⟨_, ⟨⟩⟩ _ h17 =>
    pl_roIsPtr_mono _ _ _ _ _ _ h17 fun ⟨ipH, ⟨⟩⟩ m18 h18 => ?_; dsimp only at h18 ⊢
  by_cases hHp : ipH = 0#32; · rw [ite_eq_left hHp] at h18 ⊢; exact hi _ _ h18
  rw [ite_eq_right hHp] at h18 ⊢
  refine pl_roObjTag_mono _ _ _ _ _ _ h18 fun ⟨tgH, ⟨⟩⟩ m19 h19 => ?_; dsimp only at h19 ⊢
  by_cases htH : tgH ≠ 4#32; · rw [ite_eq_left htH] at h19 ⊢; exact hi _ _ h19
  rw [ite_eq_right htH] at h19 ⊢
  refine pl_roCtorGet_mono _ _ _ _ _ _ h19 fun ⟨us, ⟨⟩⟩ m20 h20 => ?_; dsimp only at h20 ⊢
  by_cases hus : us ≠ 1#64; · rw [ite_eq_left hus] at h20 ⊢; exact hi _ _ h20
  rw [ite_eq_right hus] at h20 ⊢
  refine pl_roCtorGet_mono _ _ _ _ _ _ h20 fun ⟨_, ⟨⟩⟩ _ h21 =>
    lkSfNbTableFindRealSpec_mono ro _ _ _ _ _ _ h21 fun ⟨idx, ⟨⟩⟩ m22 h22 => ?_
  dsimp only at h22 ⊢
  by_cases hidx : idx.ult nE = false; · rw [ite_eq_left hidx] at h22 ⊢; exact hi _ _ h22
  rw [ite_eq_right hidx] at h22 ⊢; rcases h22 with ⟨oldI, Ro, hmo, hk23⟩
  refine ⟨oldI, Ro, hmo, fun m23 hm23 => let ⟨maxW, Rt, hmt, hExt⟩ := hk23 m23 hm23
    ⟨maxW, Rt, hmt, hExtM _ _ _ _ _ _ hExt hi⟩⟩

private theorem pl_mkCsApp3_mono {S_de : Spec [i64, i64] [i32]}
    {S_ml S_na : Spec [i64, i64] [i64]} {S_ap : Spec [i64, i64, i64] [i64]}
    (hDeM : SpecMono S_de) (hMlM : SpecMono S_ml) (hNaM : SpecMono S_na) (hApM : SpecMono S_ap) :
    SpecMono (lkSfMkCsApp3Spec lkIncSpec S_de S_ml S_na S_ap) := by
  rintro ⟨rt, hd, tr, ⟨⟩⟩ m Q1 Q2 _ _ ⟨p, R0, hm0, h0⟩ hi
  refine ⟨p, R0, hm0, lkCps_mono pl_inc_mono h0 fun () m1 ⟨p1, R1, hm1, h1⟩ =>
    ⟨p1, R1, hm1, lkCps_mono hMlM h1 fun ⟨pl, ⟨⟩⟩ m2 h2 => ?_⟩⟩
  dsimp only at h2 ⊢
  by_cases g2 : pl = 0#64
  · rw [ite_eq_left g2] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right g2] at h2 ⊢; rcases h2 with ⟨inN, R2, hm2, h2⟩
  refine ⟨inN, R2, hm2, lkCps_mono pl_inc_mono h2 fun () m3 ⟨inN1, R3, hm3, h3⟩ =>
    ⟨inN1, R3, hm3, lkCps_mono hMlM h3 fun ⟨il, ⟨⟩⟩ m4 h4 => ?_⟩⟩
  dsimp only at h4 ⊢
  by_cases g4 : il = 0#64
  · rw [ite_eq_left g4] at h4 ⊢; exact lkCps_mono hDeM h4 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g4] at h4 ⊢; rcases h4 with ⟨sL, R4, hm4, h4⟩
  refine ⟨sL, R4, hm4, lkCps_mono hNaM h4 fun ⟨sn, ⟨⟩⟩ m5 h5 => ?_⟩; dsimp only at h5 ⊢
  by_cases g5 : sn = 0#64
  · rw [ite_eq_left g5] at h5 ⊢
    exact lkCps_mono hDeM h5 fun _ _ h6 => lkCps_mono hDeM h6 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g5] at h5 ⊢
  refine lkCps_mono hMlM h5 fun ⟨sl, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases g6 : sl = 0#64
  · rw [ite_eq_left g6] at h6 ⊢
    exact lkCps_mono hDeM h6 fun _ _ h7 => lkCps_mono hDeM h7 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g6] at h6 ⊢
  refine lkCps_mono pl_inc_mono h6 fun () m7 h7 =>
    lkCps_mono hApM h7 fun ⟨a1, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases g8 : a1 = 0#64
  · rw [ite_eq_left g8] at h8 ⊢
    exact lkCps_mono hDeM h8 fun _ _ h9 => lkCps_mono hDeM h9 fun _ _ h10 =>
      lkCps_mono hDeM h10 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g8] at h8 ⊢
  refine lkCps_mono hApM h8 fun ⟨a2, ⟨⟩⟩ m9 h9 => ?_; dsimp only at h9 ⊢
  by_cases g9 : a2 = 0#64
  · rw [ite_eq_left g9] at h9 ⊢
    exact lkCps_mono hDeM h9 fun _ _ h10 => lkCps_mono hDeM h10 fun _ _ h11 =>
      lkCps_mono hDeM h11 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right g9] at h9 ⊢
  exact lkCps_mono hApM h9 fun ⟨a3, ⟨⟩⟩ _ h10 => lkCps_mono hDeM h10 fun _ _ h11 =>
    lkCps_mono hDeM h11 fun _ _ h12 => lkCps_mono hDeM h12 fun _ _ hq => hi _ _ hq

private theorem pl_mkExpCs_mono {S_a3 : Spec [i64, i64, i64] [i64]}
    {S_de : Spec [i64, i64] [i32]} {S_na S_ml : Spec [i64, i64] [i64]}
    {S_ap : Spec [i64, i64, i64] [i64]}
    (hA3M : SpecMono S_a3) (hDeM : SpecMono S_de) (hNaM : SpecMono S_na) (hMlM : SpecMono S_ml)
    (hApM : SpecMono S_ap) :
    SpecMono (lkSfMkExpectedCsTypeSpec S_a3 S_de S_na S_ml S_ap) := by
  rintro ⟨rt, mc, tr, ⟨⟩⟩ m Q1 Q2 _ _ ⟨k, cw, cs, R0, hm0, h0⟩ hi
  refine ⟨k, cw, cs, R0, hm0, ?_⟩
  dsimp only at h0 ⊢
  by_cases hh : (if k = 2#32 then cw else cs) = 0#64
  · rw [ite_eq_left hh] at h0 ⊢; exact hi _ _ h0
  rw [ite_eq_right hh] at h0 ⊢
  refine lkCps_mono hA3M h0 fun ⟨a3, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases ha3 : a3 = 0#64
  · rw [ite_eq_left ha3] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right ha3] at h1 ⊢
  by_cases hk3 : k = 3#32
  · rw [ite_eq_left hk3] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hk3] at h1 ⊢; rcases h1 with ⟨fl, R1, hm1, h2⟩
  refine ⟨fl, R1, hm1, lkCps_mono hNaM h2 fun ⟨fn, ⟨⟩⟩ m2 h3 => ?_⟩; dsimp only at h3 ⊢
  by_cases hfn : fn = 0#64
  · rw [ite_eq_left hfn] at h3 ⊢; exact lkCps_mono hDeM h3 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hfn] at h3 ⊢
  refine lkCps_mono hMlM h3 fun ⟨ef, ⟨⟩⟩ m3 h4 => ?_; dsimp only at h4 ⊢
  by_cases hef : ef = 0#64
  · rw [ite_eq_left hef] at h4 ⊢; exact lkCps_mono hDeM h4 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hef] at h4 ⊢
  exact lkCps_mono hApM h4 fun ⟨a4, ⟨⟩⟩ _ h5 => lkCps_mono hDeM h5 fun _ _ hq => hi _ _ hq

private theorem pl_modeVCb_mono {S_recog : Spec [i64, i64, i64, i64] [i32]}
    {S_gates : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hGtM : SpecMono S_gates) :
    SpecMono (lkSfModeVCbSpec S_recog S_gates) := by
  rintro ⟨rt, wctx, e, cbCtx, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfModeVCbSpec] at h ⊢
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ cbCtx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact himp _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨env, upEnv, R0, hm0, h⟩
  refine ⟨env, upEnv, R0, hm0, ?_⟩
  by_cases he : env = 0#64 ∨ upEnv ≠ 0#64; · rw [ite_eq_left he] at h ⊢; exact himp _ _ h
  rw [ite_eq_right he] at h ⊢
  rcases h with ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv,
    Rm, hmM, h⟩
  refine ⟨tcSt, hCfg, trBuf, resOk, prodMk, csW, cs, jitFn, o1, o2, mrd, fl, rsv, Rm, hmM, ?_⟩
  by_cases hb : tcSt = 0#64 ∨ hCfg = 0#64 ∨ trBuf = 0#64 ∨ jitFn = 0#64 ∨ prodMk = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact himp _ _ h
  rw [ite_eq_right hb] at h ⊢; rcases h with ⟨rslNm, evNm, Rc0, hmc0, h⟩
  refine ⟨rslNm, evNm, Rc0, hmc0, lkCps_mono hRcM h fun ⟨trRc, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hrc : trRc ≠ 0#32; · rw [ite_eq_left hrc] at h1 ⊢; exact himp _ _ h1
  rw [ite_eq_right hrc] at h1 ⊢; rcases h1 with ⟨kind, Rt1, hmt1, h1b⟩
  refine ⟨kind, Rt1, hmt1, ?_⟩
  by_cases hk : kind ≠ 2#32 ∧ kind ≠ 3#32; · rw [ite_eq_left hk] at h1b ⊢; exact himp _ _ h1b
  rw [ite_eq_right hk] at h1b ⊢; rcases h1b with ⟨resOk1, Rr1, hmr1, h1c⟩
  refine ⟨resOk1, Rr1, hmr1, ?_⟩
  by_cases hro : kind = 2#32 ∧ resOk1 = 0#64
  · rw [ite_eq_left hro] at h1c ⊢; exact himp _ _ h1c
  · rw [ite_eq_right hro] at h1c ⊢; exact lkCps_mono hGtM h1c himp

private theorem pl_nbHelper_has_mr128 (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec)
    (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)) :
    let Γh := sfV2CbNbHelperEnv ro Ψ Γbase
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_u6 := lkSfNbMkU64ExprSpec lkNatFromU64Spec S_ml lkIncSpec lkExprMkAppExtSpec
    let S_ac := lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    Γh.Has "lk_sf_nb_ro_str_eq_slice" (lkSfNbStrEqSliceRealSpec ro) ∧
    Γh.Has "lk_sf_nb_find_seg_start" (lkSfNbFindSegStartSpec ro) ∧
    Γh.Has "lk_sf_nb_recognize_trigger" (lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec
      lkRoExprIsGroundSpec lkRoCtorGetSpec (lkSfNbTableFindRealSpec ro)
      (lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
        lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec)) ∧
    Γh.Has "lk_sf_nb_mk_app_borrowed_nat" S_bn ∧
    Γh.Has "lk_sf_nb_mk_u64_expr" S_u6 ∧
    Γh.Has "lk_sf_nb_mk_expected_type"
      (lkSfNbMkExpectedTypeSpec S_bn S_u6 lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec) ∧
    Γh.Has "lk_sf_nb_alloc_copy_buf" S_ac ∧
    Γh.Has "lk_sf_nb_alloc_zero_work" S_aw ∧
    Γh.Has "lk_sf_nb_run_bin" (lkSfNbRunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec S_u6) := by
  let f0 := [lk_sf_nb_ro_str_eq_slice]
  let f1 := f0 ++ [lk_sf_nb_find_seg_start]
  let f2 := f1 ++ [lk_sf_nb_ro_name_eq_dotted]
  let f3 := f2 ++ [lk_sf_nb_table_find]
  let f4 := f3 ++ [lk_sf_nb_zero_bytes]
  let f5 := f4 ++ [lk_sf_nb_extract_args]
  let f6 := f5 ++ [lk_sf_nb_recognize_trigger]
  let f7 := f6 ++ [lk_sf_nb_mk_app_borrowed_nat]
  let f8 := f7 ++ [lk_sf_nb_mk_u64_expr]
  let f9 := f8 ++ [lk_sf_nb_mk_expected_type]
  let f10 := f9 ++ [lk_sf_nb_alloc_copy_buf]
  let f11 := f10 ++ [lk_sf_nb_alloc_zero_work]
  have hStr : (foldFnEnv ro Ψ Γbase f0).Has "lk_sf_nb_ro_str_eq_slice" (lkSfNbStrEqSliceRealSpec
    ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_ro_str_eq_slice_wp ro _ Ψ pl_roIsPtr_mono pl_roObjTag_mono
        (fun x m' Q' _ h' => hIp x m' Q' (fun _ _ _ _ => False) h')
        (fun x m' Q' _ h' => hTg x m' Q' (fun _ _ _ _ => False) h') xs m Q _ hs) (fun _ _ _ _ _ h =>
          h)
  have hFs : (foldFnEnv ro Ψ Γbase f1).Has "lk_sf_nb_find_seg_start" (lkSfNbFindSegStartSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f0) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_find_seg_start_wp ro _ Ψ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNeq : (foldFnEnv ro Ψ Γbase f2).Has "lk_sf_nb_ro_name_eq_dotted"
    (lkSfNbRoNameEqDottedRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f1) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_ro_name_eq_dotted_wp ro _ Ψ pl_roIsPtr_mono pl_roObjTag_mono
        pl_roCtorGet_mono (lkSfNbFindSegStartSpec_mono ro) (lkSfNbStrEqSliceRealSpec_mono ro)
        (pl_lift_base hxb hIp (by decide)) (pl_lift_base hxb hTg (by decide))
        (pl_lift_base hxb hGt (by decide)) hFs (pl_lift_prefix hxb hStr (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hTf : (foldFnEnv ro Ψ Γbase f3).Has "lk_sf_nb_table_find" (lkSfNbTableFindRealSpec ro) :=
    foldFnEnv_has_of_wpRoInd_split (pre := f2) (post := []) hxb (by decide)
      (fun xs m Q hs =>
        lk_sf_nb_table_find_wp ro _ Ψ (lkSfNbRoNameEqDottedRealSpec_mono ro) hNeq xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hZb : (foldFnEnv ro Ψ Γbase f4).Has "lk_sf_nb_zero_bytes" lkSfNbZeroBytesSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := f3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_zero_bytes_wp ro _ Ψ xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hEx : (foldFnEnv ro Ψ Γbase f5).Has "lk_sf_nb_extract_args" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := f4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_extract_args_wp ro _ Ψ pl_roExtNat_mono lkRoNatToU64SafeSpec_mono
        lkRoSizedBytesLenSafeSpec_mono pl_roIsPtr_mono pl_roExprGnd_mono
        (pl_lift_base hxb hEn (by decide)) (pl_lift_base hxb hNu (by decide))
        (pl_lift_base hxb hSl (by decide)) (pl_lift_base hxb hIp (by decide))
        (pl_lift_base hxb hGd (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRec : (foldFnEnv ro Ψ Γbase f6).Has "lk_sf_nb_recognize_trigger" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := f5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_recognize_trigger_wp ro _ Ψ pl_roIsPtr_mono pl_roObjTag_mono
        pl_roExprGnd_mono pl_roCtorGet_mono (lkSfNbTableFindRealSpec_mono ro)
          pl_extractArgsSafe_mono
        (pl_lift_base hxb hIp (by decide)) (pl_lift_base hxb hTg (by decide))
        (pl_lift_base hxb hGd (by decide)) (pl_lift_base hxb hGt (by decide))
        (by have heq : f5 = f3 ++ [lk_sf_nb_zero_bytes, lk_sf_nb_extract_args] := rfl
            rw [heq]; exact pl_lift_prefix hxb hTf (by decide)) hEx xs m Q _ hs) (fun _ _ _ _ _ h =>
              h)
  have hBn : (foldFnEnv ro Ψ Γbase f7).Has "lk_sf_nb_mk_app_borrowed_nat" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := f6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_app_borrowed_nat_wp ro _ Ψ pl_inc_mono pl_mkNatLit_mono
        pl_exprMkApp_mono (pl_lift_base hxb hInc (by decide))
        (pl_lift_base hxb hMkLit (by decide)) (pl_lift_base hxb hApp (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hU6 : (foldFnEnv ro Ψ Γbase f8).Has "lk_sf_nb_mk_u64_expr" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := f7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_u64_expr_wp ro _ Ψ pl_natU64_mono pl_mkNatLit_mono
        pl_inc_mono pl_exprMkApp_mono (pl_lift_base hxb hNat (by decide))
        (pl_lift_base hxb hMkLit (by decide)) (pl_lift_base hxb hInc (by decide))
        (pl_lift_base hxb hApp (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBnM : SpecMono (lkSfNbMkAppBorrowedNatSpec lkIncSpec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkExprMkAppExtSpec) :=
    pl_mkAppBn_mono pl_inc_mono pl_mkNatLit_mono pl_exprMkApp_mono
  have hU6M : SpecMono (lkSfNbMkU64ExprSpec lkNatFromU64Spec
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec) lkIncSpec
        lkExprMkAppExtSpec) :=
    pl_mkU64_mono pl_natU64_mono pl_mkNatLit_mono pl_inc_mono pl_exprMkApp_mono
  have hMe : (foldFnEnv ro Ψ Γbase f9).Has "lk_sf_nb_mk_expected_type" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := f8) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_mk_expected_type_wp ro _ Ψ hBnM hU6M pl_inc_mono
        pl_dec_mono pl_exprMkApp_mono (pl_lift_prefix hxb hBn (by decide)) hU6
        (pl_lift_base hxb hInc (by decide)) (pl_lift_base hxb hDec (by decide))
        (pl_lift_base hxb hApp (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAc : (foldFnEnv ro Ψ Γbase f10).Has "lk_sf_nb_alloc_copy_buf" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := f9) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_alloc_copy_buf_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        c0MheapFreeSpec_mono_d2 lkRoSizedBytesCopySafeSpec_mono
        (pl_lift_base hxb hMal (by decide)) (pl_lift_base hxb hFree (by decide))
        (pl_lift_base hxb hSc (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAw : (foldFnEnv ro Ψ Γbase f11).Has "lk_sf_nb_alloc_zero_work" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := f10) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_alloc_zero_work_wp ro _ Ψ c0MheapMallocSpec_mono_d2
        lkSfNbZeroBytesSpec_mono (pl_lift_base hxb hMal (by decide))
        (by have heq : f10 = f4 ++ [lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger,
              lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
              lk_sf_nb_alloc_copy_buf] := rfl
            rw [heq]; exact pl_lift_prefix hxb hZb (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hAllEq : lkSfV2NbHelper_fns = f11 ++ [lk_sf_nb_run_bin] := by
    dsimp only [lkSfV2NbHelper_fns, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0]; rfl
  have hAwM : SpecMono (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) :=
    pl_allocWork_mono
  have hRb : (foldFnEnv ro Ψ Γbase lkSfV2NbHelper_fns).Has "lk_sf_nb_run_bin"
      (lkSfNbRunBinSpec ro Ψ
        (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
        c0MheapFreeSpec
        (lkSfNbMkU64ExprSpec lkNatFromU64Spec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkExprMkAppExtSpec)) := by
    rw [hAllEq]
    exact foldFnEnv_has_of_wpRoInd_split (pre := f11) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_nb_run_bin_wp ro _ Ψ pl_allocCopySafe_mono hAwM
        c0MheapFreeSpec_mono_d2 hU6M (pl_lift_prefix hxb hAc (by decide)) hAw
        (pl_lift_base hxb hFree (by decide))
        (by change (foldFnEnv ro Ψ Γbase (f8 ++ [lk_sf_nb_mk_expected_type,
              lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work])).Has _ _
            exact pl_lift_prefix hxb hU6 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hLift : ∀ {pre post : List Fn} {g as bs} {S : Spec as bs},
      lkSfV2NbHelper_fns = pre ++ post → (foldFnEnv ro Ψ Γbase pre).Has g S →
      g ∉ post.map Fn.name → (foldFnEnv ro Ψ Γbase lkSfV2NbHelper_fns).Has g S :=
    fun heq hg hnin => by rw [heq]; exact pl_lift_prefix hxb hg hnin
  exact ⟨hLift (pre := f0) (post := [lk_sf_nb_find_seg_start, lk_sf_nb_ro_name_eq_dotted,
      lk_sf_nb_table_find, lk_sf_nb_zero_bytes, lk_sf_nb_extract_args,
      lk_sf_nb_recognize_trigger, lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr,
      lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work,
      lk_sf_nb_run_bin]) (by dsimp only [lkSfV2NbHelper_fns, f0]; rfl) hStr (by decide),
    hLift (pre := f1) (post := [lk_sf_nb_ro_name_eq_dotted, lk_sf_nb_table_find,
      lk_sf_nb_zero_bytes, lk_sf_nb_extract_args, lk_sf_nb_recognize_trigger,
      lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
      lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      (by dsimp only [lkSfV2NbHelper_fns, f1, f0]; rfl) hFs (by decide),
    hLift (pre := f6) (post := [lk_sf_nb_mk_app_borrowed_nat, lk_sf_nb_mk_u64_expr,
      lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work,
      lk_sf_nb_run_bin])
      (by dsimp only [lkSfV2NbHelper_fns, f6, f5, f4, f3, f2, f1, f0]; rfl) hRec (by decide),
    hLift (pre := f7) (post := [lk_sf_nb_mk_u64_expr, lk_sf_nb_mk_expected_type,
      lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      (by dsimp only [lkSfV2NbHelper_fns, f7, f6, f5, f4, f3, f2, f1, f0]; rfl) hBn (by decide),
    hLift (pre := f8) (post := [lk_sf_nb_mk_expected_type, lk_sf_nb_alloc_copy_buf,
      lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      (by dsimp only [lkSfV2NbHelper_fns, f8, f7, f6, f5, f4, f3, f2, f1, f0]; rfl) hU6 (by decide),
    hLift (pre := f9) (post :=
      [lk_sf_nb_alloc_copy_buf, lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      (by dsimp only [lkSfV2NbHelper_fns, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0]; rfl)
      hMe (by decide),
    hLift (pre := f10) (post := [lk_sf_nb_alloc_zero_work, lk_sf_nb_run_bin])
      (by
        dsimp only [lkSfV2NbHelper_fns, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0]
        rfl) hAc (by decide),
    hLift (pre := f11) (post := [lk_sf_nb_run_bin]) hAllEq hAw (by decide), hRb⟩

private theorem pl_modeVCb_has_mr128 (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" S_chk) (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_a3 := lkSfMkCsApp3Spec lkIncSpec lkDecExtCoreSpec S_ml lkNatFromU64Spec lkExprMkAppExtSpec
    let S_me := lkSfMkExpectedCsTypeSpec S_a3 lkDecExtCoreSpec lkNatFromU64Spec S_ml
      lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_cp := lkSfV2ModeVCheckProofSpec S_me S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
        lkDecExtCoreSpec
    let S_pr := lkCpp0MkProdNatNatGenSpec S_ml lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
    let S_rj := lkSfModeVRunJitSpec Ψ lkDecExtCoreSpec
      (lkCpp0MkResOkPairGenSpec S_pr lkIncSpec lkExprMkAppExtSpec) S_pr
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_mode_v_cb"
      (lkSfModeVCbSpec lkRoRecognizeWpTriggerSafeSpec
        (lkSfModeVCbGatesSpec lkSfCheckExprStd3Mr128Spec lkSfVerifyEnvPinnedRealSpec
          (lkSfModeVExecSpec S_cp S_rj))) := by
  let pre0 := lkSfV2NbHelper_fns
  let preSync := pre0 ++ [lk_sf_v2_sync_ctx_env]
  let preA3 := preSync ++ [lk_sf_v2_mk_cs_app3]
  let preMe := preA3 ++ [lk_sf_v2_mk_expected_cs_type]
  let preCp := preMe ++ [lk_sf_v2_mode_v_check_proof]
  let preRj := preCp ++ [lk_sf_v2_mode_v_run_jit]
  let preEx := preRj ++ [lk_sf_v2_mode_v_exec]
  let preGa := preEx ++ [lk_sf_v2_mode_v_cb_gates]
  let preCb := preGa ++ [lk_sf_v2_mode_v_cb]
  have hClr : Γbase.Has "lk_tc_state_clear_caches" (as := [i64]) (bs := []) (fun _ _ _ _ =>
    False) :=
    fun _ _ _ _ hf => False.elim hf
  have hClM : SpecMono (as := [i64]) (bs := []) (fun _ _ _ _ => False) :=
    fun _ _ _ _ _ _ hf => False.elim hf
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)) :=
    foldFnEnv_has_of_wpRoInd_split (pre := pre0) (post := []) hxb (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClM
        (pl_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hA3 : (foldFnEnv ro Ψ Γbase preA3).Has "lk_sf_v2_mk_cs_app3" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preSync) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mk_cs_app3_wp ro _ Ψ pl_inc_mono pl_dec_mono
        pl_mkNatLit_mono pl_natU64_mono pl_exprMkApp_mono (pl_lift_base hxb hInc (by decide))
        (pl_lift_base hxb hDec (by decide)) (pl_lift_base hxb hMkLit (by decide))
        (pl_lift_base hxb hNat (by decide)) (pl_lift_base hxb hApp (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hA3M := pl_mkCsApp3_mono pl_dec_mono pl_mkNatLit_mono
    pl_natU64_mono pl_exprMkApp_mono
  have hMe : (foldFnEnv ro Ψ Γbase preMe).Has "lk_sf_v2_mk_expected_cs_type" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preA3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mk_expected_cs_type_wp ro _ Ψ hA3M pl_dec_mono
        pl_natU64_mono pl_mkNatLit_mono pl_exprMkApp_mono hA3
        (pl_lift_base hxb hDec (by decide)) (pl_lift_base hxb hNat (by decide))
        (pl_lift_base hxb hMkLit (by decide)) (pl_lift_base hxb hApp (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hMeM := pl_mkExpCs_mono hA3M pl_dec_mono pl_natU64_mono
    pl_mkNatLit_mono pl_exprMkApp_mono
  have hCp : (foldFnEnv ro Ψ Γbase preCp).Has "lk_sf_v2_mode_v_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMe) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_check_proof_wp ro _ Ψ hMeM pl_fp_mono
        (lkSfSyncCtxEnvSpec_mono hClM) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
        pl_tcInit_mono lkTcDestroyExtCoreSpec_mono hCkM hDqM pl_dec_mono
        (pl_lift_base hxb hIsSc (by decide)) hMe (pl_lift_base hxb hFp (by decide))
        (by have heq : preMe = preSync ++ [lk_sf_v2_mk_cs_app3, lk_sf_v2_mk_expected_cs_type] := by
              simp [preMe, preA3, List.append_assoc]
            rw [heq]; exact pl_lift_prefix hxb hSync (by decide))
        (pl_lift_base hxb hMal (by decide)) (pl_lift_base hxb hFree (by decide))
        (pl_lift_base hxb hInit (by decide)) (pl_lift_base hxb hTd (by decide))
        (pl_lift_base hxb hNil (by decide)) (pl_lift_base hxb hChk (by decide))
        (pl_lift_base hxb hDeq (by decide)) (pl_lift_base hxb hDec (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hRj : (foldFnEnv ro Ψ Γbase preRj).Has "lk_sf_v2_mode_v_run_jit" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preCp) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_run_jit_wp ro _ Ψ pl_dec_mono pl_mkResOk_mono
        pl_mkProd_mono (pl_lift_base hxb hDec (by decide))
        (pl_lift_base hxb hMkRes (by decide)) (pl_lift_base hxb hMkProd (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hCpM := lkSfV2ModeVCheckProofSpec_mono hMeM pl_fp_mono (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 pl_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM pl_dec_mono
  have hΨM' : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2 :=
    fun p a b xs m P1 P2 _ _ hP _ h => hΨM p a b xs m P1 P2 _ _ h hP
  have hRjM := lkSfModeVRunJitSpec_mono hΨM' pl_dec_mono pl_mkResOk_mono pl_mkProd_mono
  have hEx : (foldFnEnv ro Ψ Γbase preEx).Has "lk_sf_v2_mode_v_exec" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preRj) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_exec_wp ro _ Ψ hCpM hRjM
        (pl_lift_prefix hxb hCp (by decide)) hRj xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hGa : (foldFnEnv ro Ψ Γbase preGa).Has "lk_sf_v2_mode_v_cb_gates" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preEx) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_cb_gates_wp ro _ Ψ lkSfCheckExprStd3Mr128Spec_mono
        lkSfVerifyEnvPinnedRealSpec_mono (lkSfModeVExecSpec_mono hCpM hRjM)
        (pl_lift_base hxb hS3 (by decide)) (pl_lift_base hxb hPi (by decide)) hEx xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hCb : (foldFnEnv ro Ψ Γbase preCb).Has "lk_sf_v2_mode_v_cb" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preGa) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_mode_v_cb_wp ro _ Ψ lkRoRecognizeWpTriggerSafeSpec_mono
        (lkSfModeVCbGatesSpec_mono lkSfCheckExprStd3Mr128Spec_mono lkSfVerifyEnvPinnedRealSpec_mono
          (lkSfModeVExecSpec_mono hCpM hRjM))
        (pl_lift_base hxb hRec (by decide)) hGa xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have heq : lkSfV2CbPreAccel_fns = preCb ++ lkSfV2NbCbSrc_fns := by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2ModeVSrc_fns, preCb, preGa, preEx, preRj, preCp, preMe,
      preA3, preSync, pre0]
    simp [List.append_assoc]
  rw [heq]; exact pl_lift_prefix hxb hCb (by decide)

private theorem pl_nb4Cb_has_mr128 (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" S_chk) (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_u6 := lkSfNbMkU64ExprSpec lkNatFromU64Spec S_ml lkIncSpec lkExprMkAppExtSpec
    let S_me4 := lkSfNbMkExpectedTypeSpec S_bn S_u6 lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
        lkDecExtCoreSpec
    let S_ac := lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_rec4 := lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec (lkSfNbTableFindRealSpec ro)
      (lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
        lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec)
    let S_rb4 := lkSfNbRunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec S_u6
    let S_nb4 := lkSfV2NativeBinCbSpec S_rec4
      (lkSfNbCbGatesSpec lkSfCheckExprStd3Mr128Spec lkSfVerifyEnvPinnedRealSpec
        (lkSfV2NbCheckProofSpec S_me4 S_ver) S_rb4)
    let p0 := lkSfV2NbHelper_fns ++ [lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
      [lk_sf_v2_nb_verify_exp_ty]
    (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" S_ver ∧
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin_cb" S_nb4 := by
  obtain ⟨_, _, hRec4, _, _, hMe4, _, _, hRb4⟩ :=
    pl_nbHelper_has_mr128 ro Ψ Γbase hxb hIp hTg hGt hGd hEn hNu hSl hSc hMal hFree hNat hInc
      hDec hApp hMkLit
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p0 := preMV ++ [lk_sf_v2_nb_verify_exp_ty]
  let p1 := p0 ++ [lk_sf_v2_nb_check_proof]
  let p2 := p1 ++ [lk_sf_v2_nb_cb_gates]
  let p3 := p2 ++ [lk_sf_v2_native_bin_cb]
  have hClr : Γbase.Has "lk_tc_state_clear_caches" (as := [i64]) (bs := []) (fun _ _ _ _ =>
    False) :=
    fun _ _ _ _ hf => False.elim hf
  have hClM : SpecMono (as := [i64]) (bs := []) (fun _ _ _ _ => False) :=
    fun _ _ _ _ _ _ hf => False.elim hf
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => pl_lift_prefix hxb hg hnin
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preH) (post := []) hxb (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClM
        (pl_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono pl_fp_mono (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 pl_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM pl_dec_mono
  have hVer : (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMV) (post := []) hxb (by decide)
      (fun xs m Q hs =>
        lk_sf_v2_nb_verify_exp_ty_wp ro _ Ψ pl_fp_mono (lkSfSyncCtxEnvSpec_mono hClM)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 pl_tcInit_mono lkTcDestroyExtCoreSpec_mono
        hCkM hDqM pl_dec_mono (pl_lift_base hxb hFp (by decide))
        (pl_lift_prefix hxb hSync (by decide)) (pl_lift_base hxb hMal (by decide))
        (pl_lift_base hxb hFree (by decide)) (pl_lift_base hxb hInit (by decide))
        (pl_lift_base hxb hTd (by decide)) (pl_lift_base hxb hNil (by decide))
        (pl_lift_base hxb hChk (by decide)) (pl_lift_base hxb hDeq (by decide))
        (pl_lift_base hxb hDec (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBnM := pl_mkAppBn_mono pl_inc_mono pl_mkNatLit_mono pl_exprMkApp_mono
  have hU6M := pl_mkU64_mono pl_natU64_mono pl_mkNatLit_mono pl_inc_mono pl_exprMkApp_mono
  have hMe4M := pl_mkExpNb_mono hBnM hU6M pl_inc_mono pl_dec_mono pl_exprMkApp_mono
  have hAwM := pl_allocWork_mono
  have hRb4M := pl_runBin_mono (ro := ro) hΨM pl_allocCopySafe_mono hAwM hU6M
  have hCp4 : (foldFnEnv ro Ψ Γbase p1).Has "lk_sf_v2_nb_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p0) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_check_proof_wp ro _ Ψ hMe4M hVerM
        (pl_lift_base hxb hIsSc (by decide))
        (by have heq : p0 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty]) := by simp [p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hMe4 (by decide)) hVer xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hGa4 : (foldFnEnv ro Ψ Γbase p2).Has "lk_sf_v2_nb_cb_gates" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p1) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_cb_gates_wp ro _ Ψ lkSfCheckExprStd3Mr128Spec_mono
        lkSfVerifyEnvPinnedRealSpec_mono (lkSfV2NbCheckProofSpec_mono hMe4M hVerM) hRb4M
        (pl_lift_base hxb hS3 (by decide)) (pl_lift_base hxb hPi (by decide)) hCp4
        (by have heq : p1 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof]) := by
              simp [p1, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hRb4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRec4M := pl_recTrig_mono ro pl_extractArgsSafe_mono
  have hGa4M := pl_nbGates_mono lkSfCheckExprStd3Mr128Spec_mono
    lkSfVerifyEnvPinnedRealSpec_mono (lkSfV2NbCheckProofSpec_mono hMe4M hVerM) hRb4M
  have hNb4 : (foldFnEnv ro Ψ Γbase p3).Has "lk_sf_v2_native_bin_cb" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p2) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_native_bin_cb_wp ro _ Ψ hRec4M hGa4M
        (by have heq : p2 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates]) := by
              simp [p2, p1, p0, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hRec4 (by decide)) hGa4 xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hNb4Pre := (show lkSfV2CbPreAccel_fns = p3 ++ [lk_sf_v2_is_ba_mk_name,
      lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof,
      lk_sf_v2_nb5_run_bin, lk_sf_v2_native_bin5_cb] by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p3, p2, p1, p0, preMV, preSync, preH]
    simp [List.append_assoc]).symm ▸ pl_lift_prefix hxb hNb4 (by decide)
  exact ⟨hVer, hNb4Pre⟩

private theorem pl_nb5Rec_has_mr128 (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hStr4 : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_ro_str_eq_slice"
      (lkSfNbStrEqSliceRealSpec ro))
    (hFs4 : (sfV2CbNbHelperEnv ro Ψ Γbase).Has "lk_sf_nb_find_seg_start"
      (lkSfNbFindSegStartSpec ro)) :
    let preMV := lkSfV2NbHelper_fns ++ [lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns
    let p4 := preMV ++ [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof,
      lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]
    let p6 := p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize]
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
      (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
    (foldFnEnv ro Ψ Γbase p4).Has "lk_sf_v2_is_ba_mk_name" S_isBa ∧
    (foldFnEnv ro Ψ Γbase p6).Has "lk_sf_v2_nb5_recognize" S_rec5 := by
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p3 := preMV ++ [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof,
    lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb]
  let p4 := p3 ++ [lk_sf_v2_is_ba_mk_name]
  let p5 := p4 ++ [lk_sf_v2_nb5_table_find]
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => pl_lift_prefix hxb hg hnin
  have hBa5 : (foldFnEnv ro Ψ Γbase p4).Has "lk_sf_v2_is_ba_mk_name" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_is_ba_mk_name_wp ro _ Ψ pl_roIsPtr_mono pl_roObjTag_mono
        pl_roCtorGet_mono (pl_lift_base hxb hIp (by decide)) (pl_lift_base hxb hTg (by decide))
        (pl_lift_base hxb hGt (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTf5 : (foldFnEnv ro Ψ Γbase p5).Has "lk_sf_v2_nb5_table_find" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_table_find_wp ro _ Ψ (lkSfNbFindSegStartSpec_mono ro)
        (lkSfNbStrEqSliceRealSpec_mono ro)
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hFs4 (by decide))
        (by have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
              simp [p4, p3, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hStr4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro pl_roIsPtr_mono pl_roObjTag_mono pl_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hRec5 : (foldFnEnv ro Ψ Γbase (p5 ++
    [lk_sf_v2_nb5_recognize])).Has "lk_sf_v2_nb5_recognize" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_recognize_wp ro _ Ψ pl_roIsPtr_mono pl_roObjTag_mono
        pl_roExprGnd_mono pl_roCtorGet_mono pl_upNameEq_mono hTf5M hBa5M lkRoNatToU64SafeSpec_mono
        lkRoSizedBytesLenSafeSpec_mono (pl_lift_base hxb hIp (by decide))
        (pl_lift_base hxb hTg (by decide)) (pl_lift_base hxb hGd (by decide))
        (pl_lift_base hxb hGt (by decide)) (pl_lift_base hxb hNe (by decide)) hTf5
        (pl_lift_prefix hxb hBa5 (by decide)) (pl_lift_base hxb hNu (by decide))
        (pl_lift_base hxb hSl (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hP4Eq : p4 = preMV ++ [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof,
      lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name] := by
    simp [p4, p3, List.append_assoc]
  have hP6Eq : p5 ++ [lk_sf_v2_nb5_recognize] =
      (preMV ++ [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof,
        lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) ++
        [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize] := by
    simp [p5, hP4Eq, List.append_assoc]
  exact ⟨hP4Eq ▸ hBa5, hP6Eq ▸ hRec5⟩

private theorem pl_nb5Cb_has_mr128 (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hVer : (foldFnEnv ro Ψ Γbase (lkSfV2NbHelper_fns ++ [lk_sf_v2_sync_ctx_env] ++
      lkSfV2ModeVSrc_fns ++ [lk_sf_v2_nb_verify_exp_ty])).Has "lk_sf_v2_nb_verify_exp_ty"
      (lkSfV2NbVerifyExpTySpec
        (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
          (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec)
        (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
        c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
        lkDecExtCoreSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
        lkDecExtCoreSpec
    let S_ac := lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
      (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec lkNatFromU64Spec S_ml
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin5_cb"
      (lkSfV2NativeBin5CbSpec S_rec5 S_isBa lkSfCheckExprStd3Mr128Spec
        lkSfVerifyEnvPinnedRealSpec S_chk5 S_run5) := by
  obtain ⟨hStr4, hFs4, _, hBn, _, _, hAc, hAw, _⟩ :=
    pl_nbHelper_has_mr128 ro Ψ Γbase hxb hIp hTg hGt hGd hEn hNu hSl hSc hMal hFree hNat hInc
      hDec hApp hMkLit
  have ⟨hBa5, hRec5⟩ := pl_nb5Rec_has_mr128 ro Ψ Γbase hxb hIp hTg hGt hGd hNu hSl hNe hStr4 hFs4
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p0 := preMV ++ [lk_sf_v2_nb_verify_exp_ty]
  let p4 := preMV ++ [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof,
    lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]
  let p6 := p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize]
  let p7 := p6 ++ [lk_sf_v2_nb5_check_proof]
  let p8 := p7 ++ [lk_sf_v2_nb5_run_bin]
  have hClM : SpecMono (as := [i64]) (bs := []) (fun _ _ _ _ => False) :=
    fun _ _ _ _ _ _ hf => False.elim hf
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => pl_lift_prefix hxb hg hnin
  have hVerM := lkSfV2NbVerifyExpTySpec_mono pl_fp_mono (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 pl_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM pl_dec_mono
  have hBnM := pl_mkAppBn_mono pl_inc_mono pl_mkNatLit_mono pl_exprMkApp_mono
  have hAwM := pl_allocWork_mono
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro pl_roIsPtr_mono pl_roObjTag_mono pl_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hCp5 : (foldFnEnv ro Ψ Γbase p7).Has "lk_sf_v2_nb5_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_check_proof_wp ro _ Ψ pl_roCtorGet_mono pl_inc_mono
        pl_exprMkConst_mono hBnM pl_exprMkApp_mono pl_dec_mono hVerM
        (pl_lift_base hxb hGt (by decide)) (pl_lift_base hxb hInc (by decide))
        (pl_lift_base hxb hNil (by decide)) (pl_lift_base hxb hMc (by decide))
        (by have heq : p6 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize]) := by
              simp [p6, p4, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hBn (by decide))
        (pl_lift_base hxb hApp (by decide)) (pl_lift_base hxb hDec (by decide))
        (by have heq : p6 = p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
              lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
              lk_sf_v2_nb5_recognize] := by simp [p6, p4, p0, List.append_assoc]
            rw [heq]; exact pl_lift_prefix hxb hVer (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRb5 : (foldFnEnv ro Ψ Γbase p8).Has "lk_sf_v2_nb5_run_bin" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_run_bin_wp ro _ Ψ pl_allocCopySafe_mono hAwM
        c0MheapFreeSpec_mono_d2 pl_natU64_mono pl_mkNatLit_mono
        (by have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
              simp [p7, p6, p4, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hAc (by decide))
        (by have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
              simp [p7, p6, p4, preMV, preSync, List.append_assoc]
            rw [heq]; exact hLiftH hAw (by decide))
        (pl_lift_base hxb hFree (by decide)) (pl_lift_base hxb hNat (by decide))
        (pl_lift_base hxb hMkLit (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hPreEq : lkSfV2CbPreAccel_fns = p8 ++ [lk_sf_v2_native_bin5_cb] := by
    dsimp only [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p8, p7, p6, p4, preMV, preSync, preH]
    simp [List.append_assoc]
  have hRec5M := lkSfV2Nb5RecognizeSpec_mono ro pl_roIsPtr_mono pl_roObjTag_mono pl_roExprGnd_mono
    pl_roCtorGet_mono pl_upNameEq_mono hTf5M hBa5M lkRoNatToU64SafeSpec_mono
    lkRoSizedBytesLenSafeSpec_mono
  have hCp5M := lkSfV2Nb5CheckProofSpec_mono pl_roCtorGet_mono pl_inc_mono pl_exprMkConst_mono hBnM
    pl_exprMkApp_mono pl_dec_mono hVerM
  have hRb5M := lkSfV2Nb5RunBinSpec_mono ro hΨM pl_allocCopySafe_mono hAwM c0MheapFreeSpec_mono_d2
    pl_natU64_mono pl_mkNatLit_mono
  exact hPreEq.symm ▸
    foldFnEnv_has_of_wpRoInd_split (pre := p8) (post := []) hxb (by decide)
      (fun xs m Q hs =>
        lk_sf_v2_native_bin5_cb_wp ro _ Ψ hRec5M hBa5M lkSfCheckExprStd3Mr128Spec_mono
        lkSfVerifyEnvPinnedRealSpec_mono hCp5M hRb5M
        (by
          change (foldFnEnv ro Ψ Γbase (p6 ++
            [lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
          exact pl_lift_prefix hxb hRec5 (by decide))
        (by
          change (foldFnEnv ro Ψ Γbase (p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize,
            lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin])).Has _ _
          exact pl_lift_prefix hxb hBa5 (by decide))
        (pl_lift_base hxb hS3 (by decide)) (pl_lift_base hxb hPi (by decide))
        (pl_lift_prefix hxb hCp5 (by decide)) hRb5 xs m Q _ hs) (fun _ _ _ _ _ h => h)

public section

/-- **MR 128 Full 32-Function `sfV2AccelCbEnv` Lift (`sfV2AccelCbEnv_has_accel_cb_mr128`):**
lifts `lk_sf_v2_accel_cb` directly into `sfV2AccelCbEnv ro Ψ Γbase` with MR 128 safe-miss RO,
`UpNameAt` name equality, MR 128 `std3`, MR 128 fastpath, and arbitrary monotone TC specs! -/
theorem sfV2AccelCbEnv_has_accel_cb_mr128 (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64SafeSpec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSafeSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySafeSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSafeSpec)
    (hNe : Γbase.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3Mr128Spec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec))
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtCoreSpec)
    (hChk : Γbase.Has "lk_tc_check" S_chk) (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecExtCoreSpec)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppExtSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr"
      (lkCpp0MkResOkPairGenSpec
        (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)
        lkIncSpec lkExprMkAppExtSpec))
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatGenSpec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
        lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec)) :
    let S_ml := lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec S_ml lkExprMkAppExtSpec
    let S_u6 := lkSfNbMkU64ExprSpec lkNatFromU64Spec S_ml lkIncSpec lkExprMkAppExtSpec
    let S_me4 := lkSfNbMkExpectedTypeSpec S_bn S_u6 lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqMr128Spec lkExprEqualHeapSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
        lkDecExtCoreSpec
    let S_ac := lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_rec4 := lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec (lkSfNbTableFindRealSpec ro)
      (lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
        lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec)
    let S_rb4 := lkSfNbRunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec S_u6
    let S_nb4 := lkSfV2NativeBinCbSpec S_rec4
      (lkSfNbCbGatesSpec lkSfCheckExprStd3Mr128Spec lkSfVerifyEnvPinnedRealSpec
        (lkSfV2NbCheckProofSpec S_me4 S_ver) S_rb4)
    let S_isBa := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec Env.ProofsUpstreamBase.lkNameEqSpec
      (lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro))
      S_isBa lkRoNatToU64SafeSpec lkRoSizedBytesLenSafeSpec
    let S_chk5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstExtSpec S_bn
      lkExprMkAppExtSpec lkDecExtCoreSpec S_ver
    let S_run5 := lkSfV2Nb5RunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec lkNatFromU64Spec S_ml
    let S_nb5 := lkSfV2NativeBin5CbSpec S_rec5 S_isBa lkSfCheckExprStd3Mr128Spec
      lkSfVerifyEnvPinnedRealSpec S_chk5 S_run5
    let S_a3 := lkSfMkCsApp3Spec lkIncSpec lkDecExtCoreSpec S_ml lkNatFromU64Spec lkExprMkAppExtSpec
    let S_meM :=
      lkSfMkExpectedCsTypeSpec S_a3 lkDecExtCoreSpec lkNatFromU64Spec S_ml lkExprMkAppExtSpec
    let S_cpM := lkSfV2ModeVCheckProofSpec S_meM S_fp (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec S_chk S_deq
        lkDecExtCoreSpec
    let S_pr := lkCpp0MkProdNatNatGenSpec S_ml lkIncSpec lkDecExtCoreSpec lkExprMkAppExtSpec
    let S_rj := lkSfModeVRunJitSpec Ψ lkDecExtCoreSpec
      (lkCpp0MkResOkPairGenSpec S_pr lkIncSpec lkExprMkAppExtSpec) S_pr
    let S_mv := lkSfModeVCbSpec lkRoRecognizeWpTriggerSafeSpec
      (lkSfModeVCbGatesSpec lkSfCheckExprStd3Mr128Spec lkSfVerifyEnvPinnedRealSpec
        (lkSfModeVExecSpec S_cpM S_rj))
    (sfV2AccelCbEnv ro Ψ Γbase).Has "lk_sf_v2_accel_cb" (lkSfV2AccelCbSpec S_nb4 S_nb5 S_mv) := by
  have ⟨hVer, hNb4Pre⟩ := pl_nb4Cb_has_mr128 ro Ψ Γbase hxb hΨM hCkM hDqM hIp hTg hGt hGd hEn hNu
    hSl hSc hS3 hPi hFp hMal hFree hInit hTd hChk hDeq hIsSc hInc hDec hNat hNil hApp hMkLit
  have hNb5Pre := pl_nb5Cb_has_mr128 ro Ψ Γbase hxb hΨM hCkM hDqM hIp hTg hGt hGd hEn hNu hSl hSc
    hNe hS3 hPi hMal hFree hInc hDec hNat hNil hApp hMc hMkLit hVer
  have hMv := pl_modeVCb_has_mr128 ro Ψ Γbase hxb hΨM hCkM hDqM hRec hS3 hPi hFp hMal hFree hInit
    hTd hChk hDeq hInc hDec hIsSc hNat hApp hNil hMkLit hMkRes hMkProd
  have hClM : SpecMono (as := [i64]) (bs := []) (fun _ _ _ _ => False) :=
    fun _ _ _ _ _ _ hf => False.elim hf
  have hVerM := lkSfV2NbVerifyExpTySpec_mono pl_fp_mono (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 pl_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM pl_dec_mono
  have hBnM := pl_mkAppBn_mono pl_inc_mono pl_mkNatLit_mono pl_exprMkApp_mono
  have hU6M := pl_mkU64_mono pl_natU64_mono pl_mkNatLit_mono pl_inc_mono pl_exprMkApp_mono
  have hMe4M := pl_mkExpNb_mono hBnM hU6M pl_inc_mono pl_dec_mono pl_exprMkApp_mono
  have hAwM := pl_allocWork_mono
  have hRb4M := pl_runBin_mono (ro := ro) hΨM pl_allocCopySafe_mono hAwM hU6M
  have hRec4M := pl_recTrig_mono ro pl_extractArgsSafe_mono
  have hGa4M := pl_nbGates_mono lkSfCheckExprStd3Mr128Spec_mono
    lkSfVerifyEnvPinnedRealSpec_mono (lkSfV2NbCheckProofSpec_mono hMe4M hVerM) hRb4M
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro pl_roIsPtr_mono pl_roObjTag_mono pl_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hRec5M := lkSfV2Nb5RecognizeSpec_mono ro pl_roIsPtr_mono pl_roObjTag_mono pl_roExprGnd_mono
    pl_roCtorGet_mono pl_upNameEq_mono hTf5M hBa5M lkRoNatToU64SafeSpec_mono
    lkRoSizedBytesLenSafeSpec_mono
  have hCp5M := lkSfV2Nb5CheckProofSpec_mono pl_roCtorGet_mono pl_inc_mono pl_exprMkConst_mono hBnM
    pl_exprMkApp_mono pl_dec_mono hVerM
  have hRb5M := lkSfV2Nb5RunBinSpec_mono ro hΨM pl_allocCopySafe_mono hAwM c0MheapFreeSpec_mono_d2
    pl_natU64_mono pl_mkNatLit_mono
  have hA3M := pl_mkCsApp3_mono pl_dec_mono pl_mkNatLit_mono
    pl_natU64_mono pl_exprMkApp_mono
  have hMeMM := pl_mkExpCs_mono hA3M pl_dec_mono pl_natU64_mono
    pl_mkNatLit_mono pl_exprMkApp_mono
  have hCpMM := lkSfV2ModeVCheckProofSpec_mono hMeMM pl_fp_mono (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 pl_tcInit_mono lkTcDestroyExtCoreSpec_mono
    hCkM hDqM pl_dec_mono
  have hΨM' : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2 :=
    fun p a b xs m P1 P2 _ _ hP _ h => hΨM p a b xs m P1 P2 _ _ h hP
  have hRjM := lkSfModeVRunJitSpec_mono hΨM' pl_dec_mono pl_mkResOk_mono pl_mkProd_mono
  exact sfV2AccelCbEnv_has_accel_cb ro Ψ Γbase hxb
    (lkSfV2NativeBinCbSpec_mono hRec4M hGa4M)
    (lkSfV2NativeBin5CbSpec_mono hRec5M hBa5M lkSfCheckExprStd3Mr128Spec_mono
      lkSfVerifyEnvPinnedRealSpec_mono hCp5M hRb5M)
    (pl_modeVCb_mono lkRoRecognizeWpTriggerSafeSpec_mono
      (lkSfModeVCbGatesSpec_mono lkSfCheckExprStd3Mr128Spec_mono lkSfVerifyEnvPinnedRealSpec_mono
        (lkSfModeVExecSpec_mono hCpMM hRjM)))
    hNb4Pre hNb5Pre hMv

end -- public section

#assert_std3 sfV2AccelCbEnv_has_accel_cb_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugLifts
