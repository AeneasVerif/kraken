/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Rec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5Gates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 5-Arg NativeBin Callback Total Safety & Full `lk_sf_v2_accel_cb` Capstone
(`SingleFile/UnivV2AccelTcPlugNb5`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) total memory-safety proofs for:

1. **5-Arg NativeBin Callback Total Safety (`lkSfV2NativeBin5Cb_total_safe`):**
   - Proves total memory safety of `lk_sf_v2_native_bin5_cb` over `SfV2AccelCtxInv` on
     `[bvSolveVerifiedBin]`.
2. **Full Unified `lk_sf_v2_accel_cb` Composition (`lkSfV2AccelCb_total_safe_full`):**
   - Composes 4-arg NativeBin + 5-arg NativeBin + Mode-V/JIT with **ZERO** external
     `hNb4Safe` / `hNb5Safe` / `hMvSafe` hypotheses!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone Core.ProofsCoreAlgName
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Hook.Spec Accel.Hook.EnvPinned Accel.Hook.ProofGateSpec
open Decode Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpCanon NativeBinCb NativeBinWpCore
open NativeBinWp NativeBinMulti KissatWitness UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaTotalSafetyWpBase FullWpL2Plain
open UnivSafeAddIndGlueProofGate (SfDeqAfterChkSafe)
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueBuilders UnivSafeSnapPrepBase
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVTotalSafeCoreVm UnivModeVTotalSafeAll
open UnivModeVRootedCbSafeBase UnivModeVRootedCbSafeGate2 UnivModeVRootedCbSafeGate4
open UnivModeVRootedCbSafeKissat UnivModeVRootedCbSafeTop
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec lkSfVerifyEnvPinnedRealSpec_mono)
open UnivArenaTotalSafetyWpLoop (sfModeVRootsBag modeVBlobDen_preserve_of_den)
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeNb5Wp UnivV2AccelTcSafeNb5Wp2
open UnivV2AccelTcSafeModeVWp UnivV2AccelTcSafeCbCore UnivV2AccelTcSafeCbCoreVm
open UnivV2AccelTcSafeCbLifts UnivV2AccelTcSafeCbModes UnivV2AccelTcSafeCbGates
open UnivV2AccelTcSafeCb UnivV2AccelTcSafeDispatch
open UnivV2AccelTcPlugNb5Rec UnivV2AccelTcPlugNb5Gates
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugNb5 leaked arch imports: {arch.toList}"

/-! ## 1. Canonical Reach-Preserving `lk_sf_v2_native_bin5_cb` Lifter -/

private theorem nb5_foldFnEnv_mono_both {ro : RoState} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΨ : ∀ p as bs xs m Q X, Ψ₁ p as bs xs m Q X → Ψ₂ p as bs xs m Q X) :
    ∀ {fns : List Fn} {Γ₁ Γ₂ : Env}, Env.le Γ₁ Γ₂ →
      Env.le (foldFnEnv ro Ψ₁ Γ₁ fns) (foldFnEnv ro Ψ₂ Γ₂ fns)
  | [], _, _, hle => fun g a b xs m P _ h => hle g a b xs m P _ h
  | f :: fs, Γ₁, Γ₂, hle => by
    refine nb5_foldFnEnv_mono_both hΨ (fns := fs) fun g a b xs m P E h => ?_
    dsimp only [extendFnEnv] at h ⊢
    by_cases he : g = f.name
    · rw [ite_eq_left he] at h ⊢
      rcases h with ⟨rfl, rfl, hwp⟩
      exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle hΨ
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right he] at h ⊢; exact hle g a b xs m P _ h

private theorem nb5_lift_base {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hxb : EnvXFree Γ) (hg : Γ.Has g S) (hnin : g ∉ fs.map Fn.name) :
    (foldFnEnv ro Ψ Γ fs).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb _ _ _ _ _ _ X _ (hg xs m Q X hs)

private theorem nb5_lift_prefix {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env}
    {pre post : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hxb : EnvXFree Γ) (hg : (foldFnEnv ro Ψ Γ pre).Has g S) (hnin : g ∉ post.map Fn.name) :
    (foldFnEnv ro Ψ Γ (pre ++ post)).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem hnin]
  exact foldFnEnv_xFree ro Ψ Γ pre _ _ _ _ _ _ X _ (hg xs m Q X hs)

private theorem nb5_roIsPtr_mono : SpecMono lkRoIsPtrSpec := fun _ _ _ _ _ _ h hi => hi _ _ h
private theorem nb5_roObjTag_mono : SpecMono lkRoObjTagSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨a, hq⟩ | ⟨a, hq⟩ | ⟨hdr, R, a, b, hm, hq⟩
  · exact Or.inl ⟨a, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨a, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, R, a, b, hm, hi _ _ hq⟩)
private theorem nb5_roCtorGet_mono : SpecMono lkRoCtorGetSpec :=
  fun _ _ _ _ _ _ ⟨v, R, hm, hk⟩ hi => ⟨v, R, hm, hi _ _ hk⟩
private theorem nb5_roExprGnd_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, a, b, c, d, hq⟩ | ⟨hdr, d, R, a, b, c, e, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, a, b, c, d, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, a, b, c, e, hi _ _ hq⟩)
private theorem nb5_roNatU64_mono : SpecMono lkRoNatToU64Spec := by
  rintro ⟨o, dst, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨old, R, h1, hm, hk⟩ |
    ⟨hdr, mpA, mpD, v, old, R, h1, h2, hm, h3, h4, h5, h6, hk⟩ |
    ⟨mr, n, v0, R, hro, hm, h1, h2⟩
  · exact Or.inl ⟨old, R, h1, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  · refine Or.inr (Or.inl ⟨hdr, mpA, mpD, v, old, R, h1, h2, hm, h3, h4, h5, h6, ?_⟩)
    by_cases hle : v.ule 0x7FFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hle] at hk ⊢; exact hi _ _ hk
    · rw [ite_eq_right hle] at hk ⊢; exact fun m' hm' => hi _ _ (hk m' hm')
  · exact Or.inr (Or.inr ⟨mr, n, v0, R, hro, hm, fun hlt m' hm' => hi _ _ (h1 hlt m' hm'),
      fun hge => hi _ _ (h2 hge)⟩)
private theorem nb5_roSbLen_mono : SpecMono lkRoSizedBytesLenSpec := by
  rintro ⟨o, dst, ⟨⟩⟩ m Q1 Q2 _ _ ⟨mr, n, v0, R, hro, hm, h1, h2⟩ hi
  exact ⟨mr, n, v0, R, hro, hm, fun l m' hsz hl hm' => hi _ _ (h1 l m' hsz hl hm'),
    fun v' m' hm' => hi _ _ (h2 v' m' hm')⟩
private theorem nb5_nameEq_mono : SpecMono lkNameEqSpec :=
  fun _ _ _ _ _ _ ⟨N, na, nb, hc, hd, h1, h2, hq⟩ hi => ⟨N, na, nb, hc, hd, h1, h2, hi _ _ hq⟩
private theorem nb5_inc_mono : SpecMono lkIncSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkIncSpec] at h ⊢
  by_cases h0 : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
private theorem nb5_tcInit_mono : SpecMono lkTcInitSpec :=
  fun _ _ _ _ _ _ ⟨p, R, hm, hk⟩ hi => ⟨p, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
private theorem nb5_natU64_mono : SpecMono lkNatFromU64Spec := by
  rintro ⟨rt0, n0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi; dsimp only [lkNatFromU64Spec] at h ⊢
  by_cases hsm : n0.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at h ⊢; exact hi _ _ h
  · rw [ite_eq_right hsm] at h ⊢; rcases h with ⟨rgs, lv, rm, R, hm, hk⟩
    exact ⟨rgs, lv, rm, R, hm, fun p m' hp => hi _ _ (hk p m' hp)⟩
private theorem nb5_mkAppBn_mono {S_in : Spec [i64] []} {S_ml : Spec [i64, i64] [i64]}
    {S_ap : Spec [i64, i64, i64] [i64]}
    (hI : SpecMono S_in) (hM : SpecMono S_ml) (hA : SpecMono S_ap) :
    SpecMono (lkSfNbMkAppBorrowedNatSpec S_in S_ml S_ap) := by
  rintro ⟨rt, h, n, ⟨⟩⟩ m Q1 Q2 _ _ hsp hi; dsimp only [lkSfNbMkAppBorrowedNatSpec] at hsp ⊢
  refine lkCps_mono hI hsp fun ⟨⟩ m1 h1 => lkCps_mono hM h1 fun ⟨ne, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases h0 : ne = 0#64
  · rw [ite_eq_left h0] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right h0] at h2 ⊢
    refine lkCps_mono hI h2 fun ⟨⟩ m3 h3 => lkCps_mono hA h3 fun _ _ h4 => hi _ _ h4
private theorem nb5_fp_mono {S_eq : Spec [i64, i64, i64, i64] [i32]} (hEqM : ScSpecMono S_eq) :
    SpecMono (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq) := by
  rintro ⟨rt0, pool0, env0, po0, et0, ⟨⟩⟩ m0 Q1 Q2 _ _ h hi
  refine scCps_mono lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hb : cv = 0#32 ∨ po0 = 0#64 ∨ (po0 &&& 1#64) ≠ 0#64 ∨ et0 = 0#64 ∨ (et0 &&& 1#64) ≠ 0#64
  · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hb] at h1 ⊢
  refine scCps_mono (fun ⟨p, ⟨⟩⟩ m Q1 Q2 _ _ h hi => by
    dsimp only [lkObjTagSpec] at h ⊢; by_cases hsc : isTaggedScalar p = true
    · rw [ite_eq_left hsc] at h ⊢; exact hi _ _ h
    · rw [ite_eq_right hsc] at h ⊢; rcases h with ⟨hdr, R, hm, hq⟩; exact ⟨hdr, R, hm, hi _ _ hq⟩)
    h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases ht4 : tg ≠ 4#32; · rw [ite_eq_left ht4] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right ht4] at h2 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h2 fun ⟨us, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hu1 : us ≠ 1#64; · rw [ite_eq_left hu1] at h3 ⊢; exact hi _ _ h3
  rw [ite_eq_right hu1] at h3 ⊢
  refine scCps_mono (fun ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
    h3 fun ⟨nm, ⟨⟩⟩ m4 h4 => ?_
  refine scCps_mono lkEnvFindCleanCinfoSpec_mono h4 fun ⟨ci, ⟨⟩⟩ m5 h5 => ?_; dsimp only at h5 ⊢
  by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at h5 ⊢; exact hi _ _ h5
  rw [ite_eq_right hci] at h5 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h5 fun ⟨lps, ⟨⟩⟩ m6 h6 => ?_; dsimp only at h6 ⊢
  by_cases hlp : lps ≠ 1#64; · rw [ite_eq_left hlp] at h6 ⊢; exact hi _ _ h6
  rw [ite_eq_right hlp] at h6 ⊢
  refine scCps_mono (fun _ _ _ _ _ _ ⟨a, b, c, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨a, b, c, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩) h6 fun ⟨cty, ⟨⟩⟩ m7 h7 => ?_
  refine scCps_mono lkScFastAppLitEqRoSpec_mono h7 fun ⟨feq, ⟨⟩⟩ m8 h8 => ?_; dsimp only at h8 ⊢
  by_cases hfe : feq ≠ 0#32; · rw [ite_eq_left hfe] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hfe] at h8 ⊢
  by_cases hrt : rt0 = 0#64; · rw [ite_eq_left hrt] at h8 ⊢; exact hi _ _ h8
  rw [ite_eq_right hrt] at h8 ⊢
  exact scCps_mono hEqM h8 fun _ _ hq => hi _ _ hq
private theorem nb5_decMkNatLit_mono : SpecMono lkDecMkNatLitSpec := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkDecMkNatLitSpec, lkCpp0MkNatLitExprSpec, lkDecLitMkNatSpec, lkDecExprMkLitSpec,
    lkCtor1ObjSpec] at h ⊢
  rcases h with ⟨st, rest, a, b, R, hr, hd, hm, hoom, hok⟩
  refine ⟨st, rest, a, b, R, hr, hd, hm, fun st' ex' m' hp hm' => ?_,
    fun res st' m' hne hp hd' hm' => ?_⟩
  · have h1 := hoom st' ex' m' hp hm'; rw [ite_eq_left rfl] at h1 ⊢; exact hi _ _ h1
  · have h2 := hok res st' m' hne hp hd' hm'; rw [ite_eq_right hne] at h2 ⊢
    rcases h2 with ⟨st2, rest2, a2, b2, R2, hr2, hd2, hm2, hoom2, hok2⟩
    exact ⟨st2, rest2, a2, b2, R2, hr2, hd2, hm2,
      fun st3 ex3 m3 hp3 hm3 => hi _ _ (hoom2 st3 ex3 m3 hp3 hm3),
      fun r3 st3 m3 hne3 hp3 hd3 hm3 => hi _ _ (hok2 r3 st3 m3 hne3 hp3 hd3 hm3)⟩

private theorem nb5_has_native_bin5_cb_reach (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    {S_s3 : Spec [i64, i64, i64] [i32]} {S_pi : Spec [i64, i64, i64, i64] [i32]}
    {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_clr : Spec [i64] []} {S_td : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]} {S_app S_mkC : Spec [i64, i64, i64] [i64]}
    (hS3M : SpecMono S_s3) (hPiM : SpecMono S_pi) (hFpM : SpecMono S_fp)
    (hClM : SpecMono S_clr) (hTdM : SpecMono S_td)
    (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDeM : SpecMono S_dec) (hApM : SpecMono S_app) (hMcM : SpecMono S_mkC)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hNe : Γbase.Has "lk_name_eq" lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" S_s3)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" S_pi)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath" S_fp)
    (hClr : Γbase.Has "lk_tc_state_clear_caches" S_clr)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" S_td)
    (hChk : Γbase.Has "lk_tc_check" S_chk)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" S_deq)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" S_dec)
    (hApp : Γbase.Has "lk_expr_mk_app" S_app) (hMc : Γbase.Has "lk_expr_mk_const" S_mkC)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkCpp0MkNatLitExprReachSpec)
    (hMkLitRb : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec) :
    let S_bn := lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec S_app
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_ver := lkSfV2NbVerifyExpTySpec S_fp (lkSfSyncCtxEnvSpec S_clr)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec S_td S_chk S_deq S_dec
    let S_tf5 := lkSfV2Nb5TableFindSpec ro (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro)
    let S_ba5 := lkSfV2IsBaMkNameSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
    let S_rec5 := lkSfV2Nb5RecognizeSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
      lkRoCtorGetSpec lkNameEqSpec S_tf5 S_ba5 lkRoNatToU64Spec lkRoSizedBytesLenSpec
    let S_cp5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec S_mkC S_bn S_app S_dec S_ver
    let S_rb5 := lkSfV2Nb5RunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec S_aw c0MheapFreeSpec
      lkNatFromU64Spec lkDecMkNatLitSpec
    (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns).Has "lk_sf_v2_native_bin5_cb"
      (lkSfV2NativeBin5CbSpec S_rec5 S_ba5 S_s3 S_pi S_cp5 S_rb5) := by
  obtain ⟨hStr4, hFs4, _, hBn, _, _, hAc, hAw, _⟩ := sfV2CbNbHelperEnv_has_all ro Ψ Γbase hxb
    hDeM nb5_natU64_mono lkCpp0MkNatLitExprReachSpec_mono hApM hIp hTg hGt hGd hEn hNu hSl hSc
    hMal hFree hNat hInc hDec hApp hMkLit
  let preH := lkSfV2NbHelper_fns
  let preSync := preH ++ [lk_sf_v2_sync_ctx_env]
  let preMV := preSync ++ lkSfV2ModeVSrc_fns
  let p0 := preMV ++ [lk_sf_v2_nb_verify_exp_ty]
  let p3 := p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates, lk_sf_v2_native_bin_cb]
  let p4 := p3 ++ [lk_sf_v2_is_ba_mk_name]
  let p5 := p4 ++ [lk_sf_v2_nb5_table_find]
  let p6 := p5 ++ [lk_sf_v2_nb5_recognize]
  let p7 := p6 ++ [lk_sf_v2_nb5_check_proof]
  let p8 := p7 ++ [lk_sf_v2_nb5_run_bin]
  have hLiftH : ∀ {post : List Fn} {g as bs} {S : Spec as bs},
      (sfV2CbNbHelperEnv ro Ψ Γbase).Has g S → g ∉ post.map Fn.name →
      (foldFnEnv ro Ψ Γbase (preH ++ post)).Has g S := fun hg hnin => nb5_lift_prefix hxb hg hnin
  have hSync : (foldFnEnv ro Ψ Γbase preSync).Has "lk_sf_v2_sync_ctx_env"
      (lkSfSyncCtxEnvSpec S_clr) :=
    foldFnEnv_has_of_wpRoInd_split (pre := preH) (post := []) hxb (by decide)
      (fun xs m Q hs => FullWpCanon.func_wp_to_wpRoInd (lk_sf_v2_sync_ctx_env_wp _ hClM
        (nb5_lift_base hxb hClr (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hVerM := lkSfV2NbVerifyExpTySpec_mono hFpM (lkSfSyncCtxEnvSpec_mono hClM)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 nb5_tcInit_mono hTdM hCkM hDqM hDeM
  have hVer : (foldFnEnv ro Ψ Γbase p0).Has "lk_sf_v2_nb_verify_exp_ty" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := preMV) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb_verify_exp_ty_wp ro _ Ψ hFpM (lkSfSyncCtxEnvSpec_mono hClM)
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 nb5_tcInit_mono hTdM hCkM hDqM hDeM
        (nb5_lift_base hxb hFp (by decide)) (nb5_lift_prefix hxb hSync (by decide))
        (nb5_lift_base hxb hMal (by decide)) (nb5_lift_base hxb hFree (by decide))
        (nb5_lift_base hxb hInit (by decide)) (nb5_lift_base hxb hTd (by decide))
        (nb5_lift_base hxb hNil (by decide)) (nb5_lift_base hxb hChk (by decide))
        (nb5_lift_base hxb hDeq (by decide)) (nb5_lift_base hxb hDec (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hBnM := nb5_mkAppBn_mono nb5_inc_mono lkCpp0MkNatLitExprReachSpec_mono hApM
  have hBa5 : (foldFnEnv ro Ψ Γbase p4).Has "lk_sf_v2_is_ba_mk_name" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_is_ba_mk_name_wp ro _ Ψ nb5_roIsPtr_mono nb5_roObjTag_mono
        nb5_roCtorGet_mono (nb5_lift_base hxb hIp (by decide)) (nb5_lift_base hxb hTg (by decide))
        (nb5_lift_base hxb hGt (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hTf5 : (foldFnEnv ro Ψ Γbase p5).Has "lk_sf_v2_nb5_table_find" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p4) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_table_find_wp ro _ Ψ (lkSfNbFindSegStartSpec_mono ro)
        (lkSfNbStrEqSliceRealSpec_mono ro)
        (by
          have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
            simp [p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hFs4 (by decide))
        (by
          have heq : p4 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name]) := by
            simp [p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hStr4 (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hBa5M := lkSfV2IsBaMkNameSpec_mono ro nb5_roIsPtr_mono nb5_roObjTag_mono nb5_roCtorGet_mono
  have hTf5M := lkSfV2Nb5TableFindSpec_mono ro (lkSfNbFindSegStartSpec_mono ro)
    (lkSfNbStrEqSliceRealSpec_mono ro)
  have hRec5 : (foldFnEnv ro Ψ Γbase p6).Has "lk_sf_v2_nb5_recognize" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p5) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_recognize_wp ro _ Ψ nb5_roIsPtr_mono nb5_roObjTag_mono
        nb5_roExprGnd_mono nb5_roCtorGet_mono nb5_nameEq_mono hTf5M hBa5M nb5_roNatU64_mono
        nb5_roSbLen_mono (nb5_lift_base hxb hIp (by decide)) (nb5_lift_base hxb hTg (by decide))
        (nb5_lift_base hxb hGd (by decide)) (nb5_lift_base hxb hGt (by decide))
        (nb5_lift_base hxb hNe (by decide)) hTf5 (nb5_lift_prefix hxb hBa5 (by decide))
        (nb5_lift_base hxb hNu (by decide)) (nb5_lift_base hxb hSl (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hCp5 : (foldFnEnv ro Ψ Γbase p7).Has "lk_sf_v2_nb5_check_proof" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p6) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_check_proof_wp ro _ Ψ nb5_roCtorGet_mono nb5_inc_mono
        hMcM hBnM hApM hDeM hVerM (nb5_lift_base hxb hGt (by decide))
        (nb5_lift_base hxb hInc (by decide)) (nb5_lift_base hxb hNil (by decide))
        (nb5_lift_base hxb hMc (by decide))
        (by
          have heq : p6 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize]) := by
            simp [p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hBn (by decide))
        (nb5_lift_base hxb hApp (by decide)) (nb5_lift_base hxb hDec (by decide))
        (by
          have heq : p6 = p0 ++ [lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
              lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
              lk_sf_v2_nb5_recognize] := by simp [p6, p5, p4, p3, List.append_assoc]
          rw [heq]; exact nb5_lift_prefix hxb hVer (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hZbM : SpecMono lkSfNbZeroBytesSpec := by
    rintro ⟨p, w, ⟨⟩⟩ m Q1 Q2 _ _ ⟨R, hw, hm, hk⟩ hi
    exact ⟨R, hw, hm, fun m' hm' => hi _ _ (hk m' hm')⟩
  have hAwM : SpecMono (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) := by
    rintro ⟨rt, w, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfNbAllocZeroWorkSpec] at h ⊢
    refine lkCps_mono c0MheapMallocSpec_mono_d2 h fun ⟨p, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hp] at h1 ⊢
      exact lkCps_mono hZbM h1 fun _ m2 hm2 => hi _ _ hm2
  have hAcM : SpecMono lkSfNbAllocCopyBufRealSpec := by
    rintro ⟨rt, sb, ls, ⟨⟩⟩ m Q1 Q2 _ _ ⟨v, R, hm, hk⟩ hi
    refine ⟨v, R, hm, lkCps_mono c0MheapMallocSpec_mono_d2 hk fun ⟨p, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hp] at h1 ⊢
      rcases h1 with ⟨mr, n, dst, lv, R2, hro, hdl, hm2, hk1, hk2⟩
      exact ⟨mr, n, dst, lv, R2, hro, hdl, hm2,
        fun cp tl m2 h1 h2 h3 hm2' => by
          have h := hk1 cp tl m2 h1 h2 h3 hm2'; dsimp only at h ⊢
          rw [ite_eq_right (by decide)] at h ⊢; rcases h with ⟨v2, R3, hm3, hbr⟩
          refine ⟨v2, R3, hm3, ?_⟩
          by_cases hne : v2 ≠ v
          · rw [ite_eq_left hne] at hbr ⊢
            exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun _ _ hq => hi _ _ hq
          · rw [ite_eq_right hne] at hbr ⊢; exact hi _ _ hbr,
        fun v' m2 hm2' => by
          have h := hk2 v' m2 hm2'; dsimp only at h ⊢; rw [ite_eq_left rfl] at h ⊢
          exact lkCps_mono c0MheapFreeSpec_mono_d2 h fun _ _ hq => hi _ _ hq⟩
  have hRb5 : (foldFnEnv ro Ψ Γbase p8).Has "lk_sf_v2_nb5_run_bin" _ :=
    foldFnEnv_has_of_wpRoInd_split (pre := p7) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_v2_nb5_run_bin_wp ro _ Ψ hAcM hAwM
        c0MheapFreeSpec_mono_d2 nb5_natU64_mono nb5_decMkNatLit_mono
        (by
          have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
            simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hAc (by decide))
        (by
          have heq : p7 = preH ++ ([lk_sf_v2_sync_ctx_env] ++ lkSfV2ModeVSrc_fns ++
              [lk_sf_v2_nb_verify_exp_ty, lk_sf_v2_nb_check_proof, lk_sf_v2_nb_cb_gates,
               lk_sf_v2_native_bin_cb, lk_sf_v2_is_ba_mk_name, lk_sf_v2_nb5_table_find,
               lk_sf_v2_nb5_recognize, lk_sf_v2_nb5_check_proof]) := by
            simp [p7, p6, p5, p4, p3, p0, preMV, preSync, List.append_assoc]
          rw [heq]; exact hLiftH hAw (by decide))
        (nb5_lift_base hxb hFree (by decide)) (nb5_lift_base hxb hNat (by decide))
        (nb5_lift_base hxb hMkLitRb (by decide)) xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hRec5M := lkSfV2Nb5RecognizeSpec_mono ro nb5_roIsPtr_mono nb5_roObjTag_mono
    nb5_roExprGnd_mono nb5_roCtorGet_mono nb5_nameEq_mono hTf5M hBa5M nb5_roNatU64_mono
    nb5_roSbLen_mono
  have hCp5M := lkSfV2Nb5CheckProofSpec_mono nb5_roCtorGet_mono nb5_inc_mono hMcM hBnM hApM
    hDeM hVerM
  have hRb5M := lkSfV2Nb5RunBinSpec_mono ro hΨM hAcM hAwM c0MheapFreeSpec_mono_d2
    nb5_natU64_mono nb5_decMkNatLit_mono
  have hPreEq : lkSfV2CbPreAccel_fns = p8 ++ [lk_sf_v2_native_bin5_cb] := by
    simp [lkSfV2CbPreAccel_fns, lkSfV2NbCbSrc_fns, p8, p7, p6, p5, p4, p3, p0, preMV, preSync,
      preH, List.append_assoc]
  rw [hPreEq]
  exact foldFnEnv_has_of_wpRoInd_split (pre := p8) (post := []) hxb (by decide)
    (fun xs m Q hs => lk_sf_v2_native_bin5_cb_wp ro _ Ψ hRec5M hBa5M hS3M hPiM hCp5M hRb5M
      (by
        change (foldFnEnv ro Ψ Γbase p8).Has "lk_sf_v2_nb5_recognize" _
        have heq : p8 = p6 ++ [lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin] := by
          simp [p8, p7, List.append_assoc]
        rw [heq]; exact nb5_lift_prefix hxb hRec5 (by decide))
      (by
        change (foldFnEnv ro Ψ Γbase p8).Has "lk_sf_v2_is_ba_mk_name" _
        have heq : p8 = p4 ++ [lk_sf_v2_nb5_table_find, lk_sf_v2_nb5_recognize,
            lk_sf_v2_nb5_check_proof, lk_sf_v2_nb5_run_bin] := by
          simp [p8, p7, p6, p5, List.append_assoc]
        rw [heq]; exact nb5_lift_prefix hxb hBa5 (by decide))
      (nb5_lift_base hxb hS3 (by decide)) (nb5_lift_base hxb hPi (by decide))
      (nb5_lift_prefix hxb hCp5 (by decide)) hRb5 xs m Q _ hs)
    (fun _ _ _ _ _ h => h)


/-! ## 2. Post-Pin Proof-Gate & Run-Bin Tail for `lk_sf_v2_native_bin5_cb` -/

private theorem nb5_cb_afterPin {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool}
    (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {S_eq : Spec [i64, i64, i64, i64] [i32]}
    {rt wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec nbMrd nbFl nbRsv : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData envData1 : LkDecodeEnvData} {mvTc : LkDecodeTcStateData} {mvEnv : BitVec 64}
    {st : DecodeSt} {roots hBag : Bag} {F_mv F : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i64]}
    {e1P e2P e3P e4P aSymP aWP aHwpP b0N b1N baMkNm : BitVec 64}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat} {aSymE aWE aHwpE : LkExpr} {baNm : LkName}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hrt0 : rt ≠ 0#64) (henv0 : envP ≠ 0#64) (hShLen : 0 < shWords.length)
    (hsh0 : shWords[0]'hShLen ≠ 0#64) (hBagEq0 : hBag = mvTc.bag)
    (hbg1 : envData1.bag = envData.bag)
    (hEnvStep1 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData1)
    (hEnvDep1 : sfEnvDepthOk st envData1)
    (hMvSafe0 : UnivSafeAddIndGlueBase.sfSafeMvTcInv st tcSt mvEnv mvTc)
    (hShD0 : ∀ sh ∈ shWords, sh ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den st sh (.expr shE))
    (hRoots0 : SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords roots)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hb0Den : lkDecodeModel.den st b0N (.nat n0)) (hb1Den : lkDecodeModel.den st b1N (.nat n1))
    (hRB0 : HeapReach st.1 (fun q => 0 < roots q) b0N)
    (hRB1 : HeapReach st.1 (fun q => 0 < roots q) b1N)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (haSymDen : lkDecodeModel.den st aSymP (.expr aSymE))
    (hRSym : HeapReach st.1 (fun q => 0 < roots q) aSymP)
    (haWDen : lkDecodeModel.den st aWP (.expr aWE))
    (hRW : HeapReach st.1 (fun q => 0 < roots q) aWP)
    (haHwpDen : lkDecodeModel.den st aHwpP (.expr aHwpE))
    (hRPrf : HeapReach st.1 (fun q => 0 < roots q) aHwpP)
    (hCt0' : ∃ s0, LkTwoZoneCtor st.1 LkPersistMap.empty e 5 [e1P, aHwpP] s0)
    (hCt1 : ∃ s1, LkTwoZoneCtor st.1 LkPersistMap.empty e1P 5 [e2P, aWP] s1)
    (hCt2 : ∃ s2 b1p, LkTwoZoneCtor st.1 LkPersistMap.empty e2P 5 [e3P, b1p] s2)
    (hCt3 : ∃ s3 b0p, LkTwoZoneCtor st.1 LkPersistMap.empty e3P 5 [e4P, b0p] s3)
    (hCt4 : ∃ s4 hdp, LkTwoZoneCtor st.1 LkPersistMap.empty e4P 5 [hdp, aSymP] s4)
    (hBaL : LiveNameIn st.1 baMkNm baNm)
    (hRepackCtx : ∀ {stX : DecodeSt} {mvTcX : LkDecodeTcStateData} {mvEnvX : BitVec 64}
        {b0' b1' b2' b3' b4' b5' b6' : BitVec 64} {R_rest : Mem 64 → Prop} {mX : Mem 64},
      (∀ q v, 0 < roots q → lkDecodeModel.den st q v → lkDecodeModel.den stX q v) →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv stX tcSt mvEnvX mvTcX →
      (mvTcX.mem stX tcSt rt 0#64 mvEnvX ⋆
       lkSfNativeBinTrigMem nbTrig b0' b1' b2' b3' b4' b5' b6' ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64
         nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
       univPinArrayMem pins pes ⋆ F_mv ⋆ R_rest) mX →
      (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
        stX mvTcX.bag ⋆ R_rest) mX)
    (hRetZero : ∀ (werr' : BitVec 32) (envD' : LkDecodeEnvData) (st' : DecodeSt)
        (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
        sfEnvDepthOk st' envD' ∧ envD'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag) (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD'.mem st' envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          st' hBag' ⋆ F) m' → Q (0#64, ()) m')
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
        (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          st' hBag' ⋆ F) m' → Q (rawR, ()) m')
    (hm3 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      envData1.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64
        nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
      univPinArrayMem pins pes ⋆ F_mv ⋆ F) m3) :
    let S_bn :=
      lkSfNbMkAppBorrowedNatSpec lkIncSpec lkCpp0MkNatLitExprReachSpec lkExprMkAppReachSpec
    let S_aw := lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
    let S_ver := lkSfV2NbVerifyExpTySpec
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq)
      (lkSfSyncCtxEnvSpec lkTcStateClearCachesExtSpec)
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtSpec
      core.S_tcCheck core.S_tcIsDefEq lkDecReachSpec
    let S_cp5 := lkSfV2Nb5CheckProofSpec lkRoCtorGetSpec lkIncSpec lkExprMkConstReachSpec S_bn
      lkExprMkAppReachSpec lkDecReachSpec S_ver
    let S_rb5 := lkSfV2Nb5RunBinSpec ro Ψ lkSfNbAllocCopyBufRealSpec S_aw c0MheapFreeSpec
      lkNatFromU64Spec lkDecMkNatLitSpec
    lkCps S_cp5 (rt, wctx, nbCtx, e, baMkNm, ()) (fun (cOk, ()) m5 =>
      if cOk = 0#32 then Q (0#64, ()) m5 else lkCps S_rb5 (rt, wctx, nbCtx, ()) Q m5) m3 := by
  obtain ⟨shE0, hShDen0⟩ := hShD0 (shWords[0]'hShLen) (List.getElem_mem hShLen) hsh0
  have hShRoot : 0 < roots (shWords[0]'hShLen) :=
    hRoots0.2.2.2.2 (shWords[0]'hShLen) (List.getElem_mem hShLen) hsh0
  have hm3Cp : (lkDecodeModel.inv rt st (bagAdd envData1.bag (bagAdd mvTc.bag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      envData1.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64
        nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
        (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
      array64 singH shWords ⋆
      (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ univPinArrayMem pins pes ⋆
       F_mv ⋆ F)) m3 := by
    rw [hbg1, ← hBagEq0]; framecalc using hm3
  refine lkSfV2Nb5CheckProof_total_safe core hDeqPost hEqSafe hrt0 hShLen hEnvStep1 hMvSafe0
    (fun _ => ⟨hShDen0.2, TwoZoneReach.root (bagAdd_pos_right (bagAdd_pos_right hShRoot))⟩)
    hBaL hb0Den.2 hb1Den.2 hRB0 hRB1 haSymDen.2 hRSym haWDen.2 hRW haHwpDen.2
    (heapReach_mono_roots (fun _ h => bagAdd_pos_right h) hRPrf)
    hCt0' hCt1 hCt2 hCt3 hCt4 hm3Cp
    fun prfOk werr' st' ex' mvTc' mvEnv' m4 hprR' hEnvS' hMvSafe' hPrfOk hm4 => ?_
  have hpr' : LkDecodePreservesOn st st' roots
      (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
    hprR'.1.mono (fun _ h => bagAdd_pos_right h) fun q hq => by
      rcases hq with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h.2))
      · exact Or.inr (Or.inr (Or.inr fun mF hmF => by
          obtain ⟨_, m2, hu1, _, _, h2⟩ := sep_iff.mp hmF
          rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
          exact Or.inr (h m2 h2)))
  have hwf' : LkHeapWf st'.1 :=
    (lkDecodeInv_to_twoZoneExt_rc (m := m4) (by framecalc using hm4)).2.2.1
  have hEnvDep' : sfEnvDepthOk st' envData1 :=
    sfV2EnvDepthOk_preserve hEnvStep1 hEnvDep1 hwf'
      (fun q v hq hd => hprR'.1.1 q v (bagAdd_pos_left hq) hd)
  dsimp only
  by_cases hco : prfOk = 0#32
  · rw [ite_eq_left hco]
    have hmPack := hRepackCtx
      (R_rest :=
        lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆ envData1.mem st' envP ⋆ F)
      hpr'.1 hMvSafe' (by fperm hm4)
    exact hRetZero werr' envData1 st' ex' mvTc'.bag m4 hpr' (fun _ => ⟨hEnvS', hEnvDep', hbg1⟩)
      (by rw [ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)
  rw [ite_eq_right hco]
  obtain ⟨hwerr0', hb0Den', hb1Den'⟩ := hPrfOk hco
  -- Step 7: `lk_sf_v2_nb5_run_bin`!
  obtain ⟨mT, mRT, huT, hdT, ⟨hLenLeT, entriesT, hEntLT, hEntOkT, hmT0⟩, hmRT⟩ := sep_iff.mp
    (by fperm hm4 : (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ _) m4)
  have hEntLen1 : entriesT.length = 1 := hEntLT
  rcases entriesT with _ | ⟨⟨ent, trigBs⟩, _ | _⟩ <;> try (simp at hEntLen1)
  obtain ⟨hFnAddr, _, _, _, _⟩ := hEntOkT 0 (by decide) (by simp)
  dsimp only [List.getElem_cons_zero] at hFnAddr
  have hTblRepack : ∀ (R_t : Mem 64 → Prop) (mX : Mem 64),
      (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
       cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
       cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
       bytes ent.trigPtr trigBs ⋆ R_t) mX →
      (SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ R_t) mX := by
    intro R_t mX hmX
    refine sep_mono
      (P := lkSfNativeBinTableMem tbl [(ent, trigBs).1] ⋆ SfNativeBinTrigsMem [(ent, trigBs)])
      (P' := SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl)
      (fun _ hx => ⟨hLenLeT, [(ent, trigBs)], hEntLT, hEntOkT, hx⟩) ?_
    simp only [lkSfNativeBinTableMem, lkSfNativeBinEntryMem, SfNativeBinTrigsMem, sep_emp]
    rw [show (0#64 : BitVec 64) * 40#64 = 0#64 by decide, BitVec.add_zero] at hmX
    framecalc using hmX
  have hmTblUnp : (cell64 (tbl + 0#64 * 40#64 + 16#64) ent.fnPtr ⋆
      cell64 tbl ent.trigPtr ⋆ cell64 (tbl + 8#64) ent.trigLen ⋆
      cell64 (tbl + 24#64) ent.maxWork ⋆ cell64 (tbl + 32#64) ent.outLen ⋆
      bytes ent.trigPtr trigBs ⋆
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
         uc pi cpi cenv cver ⋆
       envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64
         nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
       lkSfNativeBinTrigMem nbTrig 0#64 b0N b1N (BitVec.ofNat 64 b0.size)
         (BitVec.ofNat 64 b1.size) (BitVec.ofNat 64 workCap) aHwpP ⋆
       array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F)) m4 := by
    have h0 := sep_iff.mpr ⟨mT, mRT, huT, hdT, hmT0, hmRT⟩
    simp only [lkSfNativeBinTableMem, lkSfNativeBinEntryMem, SfNativeBinTrigsMem,
      List.map_cons, List.map_nil, sep_emp] at h0
    rw [show (0#64 : BitVec 64) * 40#64 = 0#64 by decide, BitVec.add_zero]
    framecalc using h0
  have hUpMem : ∀ {st'' : DecodeSt} {R : Mem 64 → Prop} {mX : Mem 64},
      (∀ q sz tk, lkDecodeModel.rawLive st' q sz tk → lkDecodeModel.rawLive st'' q sz tk) →
      (envData1.mem st' envP ⋆ mvTc'.mem st' tcSt rt 0#64 mvEnv' ⋆ R) mX →
      (envData1.mem st'' envP ⋆ mvTc'.mem st'' tcSt rt 0#64 mvEnv' ⋆ R) mX := fun hgl hmX => by
    have h1 := sep_mono (P := envData1.mem st' envP) (fun _ h => envMem_mono_gl hgl h)
      (by fperm hmX)
    have h2 := sep_mono (P := mvTc'.mem st' tcSt rt 0#64 mvEnv') (fun _ h => tcMem_mono_gl hgl h)
      (by fperm h1)
    fperm h2
  refine lkSfV2Nb5RunBin_total_safe hΨNb hFnAddr hfit hwLe hb0Den' hb1Den' hEnc0 hEnc1
    (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hmTblUnp; framecalc using hmTblUnp)
    (fun st'' ex'' v0' v1' m5 hp'' hm5 => by
      have hwf'' : LkHeapWf st''.1 :=
        (lkDecodeInv_to_twoZoneExt_rc (m := m5) (by framecalc using hm5)).2.2.1
      have hEnvS'' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnvS'
        (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_left h)) fun _ _ => trivial) hwf''
      have hEnvDep'' := sfV2EnvDepthOk_preserve hEnvS' hEnvDep' hwf''
        (fun q v hq hd => hp''.1 q v (bagAdd_pos_right (bagAdd_pos_left hq)) hd)
      have hMvSafe'' := sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMvSafe'
        (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left h)))
          fun _ _ => trivial)
      have hpTot : LkDecodePreservesOn st st'' roots
          (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
        hpr'.trans (hp''.mono (fun _ h =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))) fun _ _ => trivial)
      have hgl'' : ∀ q sz tk, lkDecodeModel.rawLive st' q sz tk →
          lkDecodeModel.rawLive st'' q sz tk := fun q sz tk hl => hp''.2 q sz tk trivial hl
      have hm5M := hUpMem (mX := m5) hgl'' (by framecalc using hm5)
      have hm5T := hTblRepack _ m5 (by framecalc using hm5M)
      have hmPack := hRepackCtx (b0' := 0#64) (b1' := b0N) (b2' := b1N) (b3' := v0') (b4' := v1')
        (b5' := BitVec.ofNat 64 workCap) (b6' := aHwpP) (mX := m5)
        (R_rest := lkDecodeModel.inv rt st''
            (bagAdd ex'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
            uc pi cpi cenv cver ⋆ envData1.mem st'' envP ⋆ F)
        hpTot.1 hMvSafe''
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; framecalc using hm5T)
      have hba : bagAdd ex'' (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) =
          bagAdd (bagAdd ex'' ex') (bagAdd envData1.bag (bagAdd mvTc'.bag roots)) := by
        funext q; simp only [bagAdd]; omega
      rw [hba] at hmPack
      dsimp only [sfPropOomToWctx]; rw [ite_eq_left rfl]
      refine ⟨werr', _,
        by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hmPack; framecalc using hmPack,
        fun m6 hm6 => hRetZero 1#32 envData1 st'' (bagAdd ex'' ex') mvTc'.bag m6 hpTot
          (fun _ => ⟨hEnvS'', hEnvDep'', hbg1⟩)
          (by rw [ite_eq_right henv0, ite_eq_right henv0]
              unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem; framecalc using hm6)⟩)
    fun outE st'' m5 rcU64 hout0 hp'' hOutDen hm5 => by
      have hwf'' : LkHeapWf st''.1 :=
        (lkDecodeInv_to_twoZoneExt_rc (m := m5) (by framecalc using hm5)).2.2.1
      have hEnvS'' := sfSafeEnvInv_preserve (KeepRaw := fun _ => True) hEnvS'
        (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_left h)) fun _ _ => trivial) hwf''
      have hEnvDep'' := sfV2EnvDepthOk_preserve hEnvS' hEnvDep' hwf''
        (fun q v hq hd => hp''.1 q v (bagAdd_pos_right (bagAdd_pos_left hq)) hd)
      have hMvSafe'' := sfSafeMvTcInv_preserve (KeepRaw := fun _ => True) hMvSafe'
        (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left h)))
          fun _ _ => trivial)
      have hpTot : LkDecodePreservesOn st st'' roots
          (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) :=
        hpr'.trans (hp''.mono (fun _ h =>
          bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h))) fun _ _ => trivial)
      have hgl'' : ∀ q sz tk, lkDecodeModel.rawLive st' q sz tk →
          lkDecodeModel.rawLive st'' q sz tk := fun q sz tk hl => hp''.2 q sz tk trivial hl
      have hm5M := hUpMem (mX := m5) hgl'' (by framecalc using hm5)
      have hm5T := hTblRepack _ m5 (by framecalc using hm5M)
      have hmPack := hRepackCtx (b0' := 0#64) (b1' := b0N) (b2' := b1N)
        (b3' := BitVec.ofNat 64 b0.size) (b4' := BitVec.ofNat 64 b1.size)
        (b5' := BitVec.ofNat 64 workCap) (b6' := aHwpP) (mX := m5)
        (R_rest := lkDecodeModel.inv rt st''
            (bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots)))) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
            uc pi cpi cenv cver ⋆ envData1.mem st'' envP ⋆ F)
        hpTot.1 hMvSafe''
        (by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem; framecalc using hm5T)
      have hba :
          bagAdd (bagSingle outE) (bagAdd ex' (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) =
          bagAdd ex' (bagAdd (bagSingle outE) (bagAdd envData1.bag (bagAdd mvTc'.bag roots))) := by
        funext q; simp only [bagAdd]; omega
      rw [hba] at hmPack
      have houtNs : isTaggedScalar outE = false :=
        (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hOutDen.2).2.1
      have houtGnd : lkDataIsGround (LkExpr.lit (.natVal rcU64.toNat)).data = true :=
        lkDataIsGround_lit _
      exact hOut outE werr' envData1 st'' ex' mvTc'.bag m5 hpTot
        (fun _ => ⟨hEnvS'', hEnvDep'', hbg1⟩)
        (Or.inr ⟨.lit (.natVal rcU64.toNat), hOutDen, houtNs, houtGnd⟩)
        (fun hw => absurd hwerr0' hw)
        (by rw [ite_eq_right hout0, ite_eq_right henv0, ite_eq_right henv0]; framecalc using hmPack)


/-! ## 6. Public Capstone 1: `lkSfV2NativeBin5Cb_total_safe` -/

public section

/-- **5-Arg V2 NativeBin Callback Total Memory Safety (`lkSfV2NativeBin5Cb_total_safe`):**
proves `XPost := False`, `0` leaks, `LkDecodePreservesOn`, `sfSafeEnvInv` preservation
(`envData'.bag = envData.bag`), and ground NatLit output for compiled `lk_sf_v2_native_bin5_cb`
over `SfV2AccelCtxInv` on `[bvSolveVerifiedBin]` for ANY `Ψ` extending
`lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]`! -/
theorem lkSfV2NativeBin5Cb_total_safe {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool}
    (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {S_eq : Spec [i64, i64, i64, i64] [i32]}
    {rt wctx e envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {actx tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hEqM : ScSpecMono S_eq) (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hNe : Γbase.Has "lk_name_eq" lkNameEqSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtSpec)
    (hChk : Γbase.Has "lk_tc_check" core.S_tcCheck)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" core.S_tcIsDefEq)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecReachSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppReachSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstReachSpec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkCpp0MkNatLitExprReachSpec)
    (hMkLitRb : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec)
    (hEvBound : ∀ nm, mvM.evalWpName = some nm → lkNameNumBounded nm)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → nbCtx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧
        roExprNamesDepthOk (lkExprToRo eE) ∧ lkExprHead5NumBounded eE)
    (hERoot : 0 < roots e)
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
             pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
             st hBag ⋆ F) m)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns
      "lk_sf_v2_native_bin5_cb" [i64, i64, i64, i64, i64] [i64]
      (rt, wctx, e, nbCtx, ev, ()) m Q (fun _ _ _ _ => False) := by
  apply nb5_has_native_bin5_cb_reach ro Ψ Γbase hxb hΨM lkSfCheckExprStd3RoSpec_mono
    lkSfVerifyEnvPinnedRealSpec_mono (nb5_fp_mono hEqM) lkTcStateClearCachesExtSpec_mono
    lkTcDestroyExtSpec_mono core.hChkM core.hDeqM lkDecReachSpec_mono lkExprMkAppReachSpec_mono
    lkExprMkConstReachSpec_mono hIp hTg hGt hGd hEn hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree
    hInit hTd hChk hDeq hNat hInc hDec hApp hMc hNil hMkLit hMkLitRb
  dsimp only [lkSfV2NativeBin5CbSpec]
  have hRetZero : ∀ (werr' : BitVec 32) (envD' : LkDecodeEnvData) (st' : DecodeSt)
      (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
        sfEnvDepthOk st' envD' ∧ envD'.bag = envData.bag) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag) (bagAdd hBag' roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD'.mem st' envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          st' hBag' ⋆ F) m' → Q (0#64, ()) m' := fun werr' envD' st' ex' hBag' m' hpr hev hm' =>
    hOut 0#64 werr' envD' st' ex' hBag' m' hpr hev (Or.inl rfl) (fun _ => rfl)
      (by simpa [bagAdd_empty_left] using hm')
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ nbCtx = 0#64 ∨ e = 0#64 ∨ ev = 0#64
  · rw [ite_eq_left h0]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => let ⟨a, b⟩ := hEnvSafe h; ⟨a, b, rfl⟩) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hnb0, h03⟩ := not_or.mp h02; have ⟨he0, hev0⟩ := not_or.mp h03
  by_cases henv0 : envP = 0#64
  · have hEnv0M : ∃ R0, (cell64 wctx 0#64 ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp else cell64 (0#64 + 48#64) 0#64) ⋆ R0) m := by
      rw [ite_eq_left rfl, sep_emp]; unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm
      rw [henv0] at hm; exact ⟨_, by framecalc using hm⟩
    obtain ⟨R0, hm0E⟩ := hEnv0M
    refine ⟨0#64, 0#64, R0, hm0E, ?_⟩; rw [ite_eq_left (Or.inl rfl)]
    exact hRetZero 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => absurd henv0 h) (by rwa [bagAdd_empty_left])
  obtain ⟨hEnvStep0, hEnvDep0⟩ := hEnvSafe henv0
  rw [ite_eq_right henv0, ite_eq_right henv0] at hm
  have hEnvMv0 : UnivModeVTotalSafeBase.sfSafeEnvInv st envP envData := by
    obtain ⟨mE, _, _, _, hmE, _⟩ := sep_iff.mp (by fperm hm : (envData.mem st envP ⋆ _) m)
    exact (sfSnapEnvInv_of_step_depth hmE hEnvStep0 hEnvDep0).2
  obtain ⟨R0, hmUp0⟩ : ∃ R0, (cell64 wctx envP ⋆ cell64 (envP + 48#64) 0#64 ⋆ R0) m := by
    obtain ⟨mE, mR, huE, hdE, hmE, hmR⟩ := sep_iff.mp (by fperm hm :
      (envData.mem st envP ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆
         lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
         SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
           pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
           st hBag ⋆ F)) m)
    obtain ⟨Ru, hmu⟩ := envData.upEnv_zero (m := mE) (R := emp) (by rwa [sep_emp])
    have hComb := sep_iff.mpr ⟨mE, mR, huE, hdE, hmu, hmR⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hComb; exact ⟨_, by framecalc using hComb⟩
  refine ⟨envP, 0#64, R0, by rw [ite_eq_right henv0]; exact hmUp0, ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact henv0 h; exact h rfl)]
  -- Unpack `SfV2AccelCtxInv`
  obtain ⟨mCtx, mRest, huC, hdC, hCtx, hmRest⟩ := sep_iff.mp (by fperm hm :
    (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st hBag ⋆
     (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ F)) m)
  rcases hCtx with ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL,
    hTbl, _, _, hSingH, hShL, hSba, hZba, hU64, hExec, hDen0, hHead0, hSba0, hZba0, hShD0, hRoots0,
    mvTc, mvEnv, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, hBagEq0, hMvSafe0, hmCtx⟩
  let F_mv : Mem 64 → Prop :=
    lkSfHookCfgMem hkCfg rsl ev pins np ⋆ lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
    lkSfV2AccelCtxMem actx mctx nbCtx
  have hmUnp : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
      lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64
        nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
      univPinArrayMem pins pes ⋆ F_mv ⋆ F) m := by
    have h0 := sep_iff.mpr ⟨mCtx, mRest, huC, hdC, hmCtx, hmRest⟩
    rw [show BitVec.ofNat 64 [bvSolveVerifiedBin].length = 1#64 from rfl] at h0
    dsimp only [F_mv]; framecalc using h0
  have hRepackCtx : ∀ {stX : DecodeSt} {mvTcX : LkDecodeTcStateData} {mvEnvX : BitVec 64}
      {b0' b1' b2' b3' b4' b5' b6' : BitVec 64} {R_rest : Mem 64 → Prop} {mX : Mem 64},
      (∀ q v, 0 < roots q → lkDecodeModel.den st q v → lkDecodeModel.den stX q v) →
      UnivSafeAddIndGlueBase.sfSafeMvTcInv stX tcSt mvEnvX mvTcX →
      (mvTcX.mem stX tcSt rt 0#64 mvEnvX ⋆
       lkSfNativeBinTrigMem nbTrig b0' b1' b2' b3' b4' b5' b6' ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64
         nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
       univPinArrayMem pins pes ⋆ F_mv ⋆ R_rest) mX →
      (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
        stX mvTcX.bag ⋆ R_rest) mX := by
    intro stX mvTcX mvEnvX b0' b1' b2' b3' b4' b5' b6' R_rest mX hprD hMvX hmX
    have hDenX := modeVBlobDen_preserve_of_den hDen0 hprD hRoots0.1
    have hHeadX : ∃ headE, lkDecodeModel.den stX u64H (.expr headE) ∧
        lkDataIsGround headE.data = true :=
      let ⟨hE0, hD, hG⟩ := hHead0; ⟨hE0, hprD _ _ hRoots0.2.2.2.1 hD, hG⟩
    have hSbaX : ∃ sbaE, lkDecodeModel.den stX sbaH (.expr sbaE) :=
      let ⟨sE, hD⟩ := hSba0; ⟨sE, hprD _ _ hRoots0.2.1 hD⟩
    have hZbaX : ∃ zbaE, lkDecodeModel.den stX zbaH (.expr zbaE) :=
      let ⟨zE, hD⟩ := hZba0; ⟨zE, hprD _ _ hRoots0.2.2.1 hD⟩
    have hShX : ∀ sh ∈ shWords, sh ≠ 0#64 → ∃ shE, lkDecodeModel.den stX sh (.expr shE) :=
      fun sh hmem hne =>
        let ⟨shE, hD⟩ := hShD0 sh hmem hne; ⟨shE, hprD _ _ (hRoots0.2.2.2.2 sh hmem hne) hD⟩
    refine sep_mono
      (P := mvTcX.mem stX tcSt rt 0#64 mvEnvX ⋆
        lkSfHookCfgMem hkCfg rsl ev pins np ⋆ lkSfWpTriggerMem mvTrig t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem mctx tcSt hkCfg mvTrig roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem nbTrig b0' b1' b2' b3' b4' b5' b6' ⋆
        lkSfNativeBinCtxMem nbCtx tcSt pins np tbl (BitVec.ofNat 64 [bvSolveVerifiedBin].length)
          nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
        lkSfV2AccelCtxMem actx mctx nbCtx ⋆ SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
        array64 singH shWords ⋆ univPinArrayMem pins pes)
      (P' := SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
        stX mvTcX.bag)
      (fun _ hx => ⟨hActx, hTcSt, hHkCfg, hMvTr, hMctx, hNbTr, hNbCtx, hPins, hNp1, hNpLe, hPesL,
        hTbl, by decide, by decide, hSingH, hShL, hSba, hZba, hU64, hExec,
        hDenX, hHeadX, hSbaX, hZbaX, hShX, hRoots0,
        mvTcX, mvEnvX, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
        b0', b1', b2', b3', b4', b5', b6', nbMrd, nbFl, nbRsv, rfl, hMvX, hx⟩)
      (by
        dsimp only [F_mv] at hmX
        rw [show BitVec.ofNat 64 [bvSolveVerifiedBin].length = 1#64 from rfl]
        framecalc using hmX)
  have hPackCur : ∀ b0' b1' b2' b3' b4' b5' b6' (envD' : LkDecodeEnvData) mX,
      envD'.bag = envData.bag →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envD' → sfEnvDepthOk st envD' →
      (lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
       TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
         uc pi cpi cenv cver ⋆
       envD'.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
       lkSfNativeBinTrigMem nbTrig b0' b1' b2' b3' b4' b5' b6' ⋆
       lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64
         nbTrig singH sbaH zbaH u64H nbMrd nbFl nbRsv ⋆
       SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆ array64 singH shWords ⋆
       univPinArrayMem pins pes ⋆ F_mv ⋆ F) mX → Q (0#64, ()) mX :=
    fun b0' b1' b2' b3' b4' b5' b6' envD' mX hbg hES hED hmX => by
      have hmP := hRepackCtx (b0' := b0') (b1' := b1') (b2' := b2') (b3' := b3')
        (b4' := b4') (b5' := b5') (b6' := b6')
        (R_rest := lkDecodeModel.inv rt st (bagAdd envD'.bag (bagAdd hBag roots)) ⋆
          TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ envD'.mem st envP ⋆ F) (mX := mX)
        (fun _ _ _ h => h) hMvSafe0 (by framecalc using hmX)
      rw [← hBagEq0] at hmP
      exact hRetZero 0#32 envD' st bagEmpty hBag mX (LkDecodePreservesOn.refl _ _ _)
        (fun _ => ⟨hES, hED, hbg⟩)
        (by rw [ite_eq_right henv0, ite_eq_right henv0, bagAdd_empty_left]; framecalc using hmP)
  have hNpNe0 : np ≠ 0#64 := fun h => by rw [h] at hNp1; simp at hNp1
  refine ⟨tcSt, pins, np, tbl, 1#64, nbTrig, singH, _,
    by unfold lkSfNativeBinCtxMem at hmUnp; framecalc using hmUnp, ?_⟩
  rw [ite_eq_right (by
    rintro (h | h | h | h | h | h | h | h)
    · exact hTcSt h
    · exact hPins h
    · exact hNpNe0 h
    · exact hTbl h
    · cases h
    · cases h
    · exact hNbTr h
    · exact hSingH h)]
  -- Step 1: `lk_sf_v2_nb5_recognize`
  obtain ⟨eE, heDen, heDep, heBnd⟩ := hE hrt0 hw0 hnb0 he0 henv0
  cases hevM : mvM.evalWpName with
  | none =>
    have hD := hDen0.2.1; rw [hevM] at hD; exact absurd hD hev0
  | some evNm =>
    have hEvL : LiveNameIn st.1 ev evNm := by
      have hD := hDen0.2.1; rw [hevM] at hD; exact hD.2.2
    have hRE0 : HeapReach st.1 (fun q => 0 < roots q) e := TwoZoneReach.root hERoot
    have hmRec0 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆
        SfNativeBinTableMem ro [bvSolveVerifiedBin] tbl ⋆
        lkSfNativeBinTrigMem nbTrig nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
        (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆ envData.mem st envP ⋆ mvTc.mem st tcSt rt 0#64 mvEnv ⋆
         lkSfNativeBinCtxMem nbCtx tcSt pins np tbl 1#64 nbTrig singH sbaH zbaH u64H nbMrd nbFl
          nbRsv ⋆
         array64 singH shWords ⋆ univPinArrayMem pins pes ⋆ F_mv ⋆ F)) m := by
      framecalc using hmUnp
    refine lkSfV2Nb5Recognize_total_safe ro hev0 heDen.2 hRE0 hEvL heBnd (hEvBound evNm hevM) heDep
      hmRec0
      (fun w0 w1 w2 w3 w4 w5 w6 m1 hm1 => by
        dsimp only; rw [ite_eq_left rfl]
        exact hPackCur w0 w1 w2 w3 w4 w5 w6 envData m1 rfl hEnvStep0 hEnvDep0
          (by framecalc using hm1))
      fun e1P e2P e3P e4P aSymP aWP aHwpP b0N b1N b0 b1 workCap n0 n1 aSymE aWE aHwpE m1
          hfit hwLe hb0Den hb1Den hRB0 hRB1 hEnc0 hEnc1 haSymDen hRSym haWDen hRW haHwpDen
          hRPrf hPrfDep hCt0 hCt1 hCt2 hCt3 hCt4 hm1 => ?_
    dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    -- Step 2: check `idx < nEnt1` and `sh = singH[0] ≠ 0`
    have hShLen : 0 < shWords.length := by simp at hShL; omega
    have hmSh0 : ∃ Rsh, (cell64 (singH + 0#64 * 8#64) (shWords[0]'hShLen) ⋆ Rsh) m1 := by
      rcases shWords with _ | ⟨sh0, shTl⟩
      · simp at hShLen
      · unfold array64 at hm1; simp only [List.getElem_cons_zero, BitVec.zero_mul, BitVec.add_zero]
        exact ⟨_, by framecalc using hm1⟩
    obtain ⟨Rsh, hRsh⟩ := hmSh0
    refine ⟨0#64, 1#64, singH, _,
      by unfold lkSfNativeBinCtxMem lkSfNativeBinTrigMem at hm1; framecalc using hm1, ?_⟩
    rw [ite_eq_right (by decide : ¬ ((0#64 : BitVec 64).ult 1#64) = false)]
    refine ⟨shWords[0]'hShLen, Rsh, hRsh, ?_⟩
    by_cases hsh0 : shWords[0]'hShLen = 0#64
    · rw [ite_eq_left hsh0]
      exact hPackCur _ _ _ _ _ _ _ envData m1 rfl hEnvStep0 hEnvDep0 (by framecalc using hm1)
    rw [ite_eq_right hsh0]
    -- Step 3: `lkSfV2Nb5PinScanLoopSpec`
    obtain ⟨_, mObj1, hRo1, _, _, _, hmSp1, _⟩ := lkDecodeInv_split_mObj (by fperm hm1 :
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd hBag roots)) ⋆ _) m1)
    have hNpMul : np.toNat * 32 < 2 ^ 64 := by omega
    refine ⟨pins, np, pes.map Prod.fst, by simp [hPesL], hNpMul, ?_⟩
    have hPinPos : ∀ (xs : List PinEntryTuple) (p : PinEntryTuple), p ∈ xs → p.1 ≠ 0#64 →
        0 < bagOfPins (xs.map fun e => (e.1, e.2.1)) p.1 := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons x tl ih =>
        intro p hp hne; rcases List.mem_cons.mp hp with rfl | hm
        · simp only [List.map_cons, bagOfPins]
          exact bagAdd_pos_left (by simp [bagOfOpt, hne, bagSingle])
        · simp only [List.map_cons, bagOfPins]
          exact bagAdd_pos_right (bagAdd_pos_right (ih p hm hne))
    have hPinsLive : ∀ (j : Nat) (hj : j < pes.length),
        LiveNameIn st.1 (pes[j]'hj).1 (mvM.pins[j]'(by
          have := hDen0.2.2.2.2.2.2.1; omega)).name ∧ 0 < roots (pes[j]'hj).1 := fun j hj => by
      obtain ⟨hne1, _, _, _, hnmD, _, _⟩ :=
        hDen0.2.2.2.2.2.2.2 j hj (by have := hDen0.2.2.2.2.2.2.1; omega)
      have hR := hRoots0.1 (pes[j]'hj).1 (by
        unfold sfModeVRootsBag; exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
          (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
            (hPinPos pes (pes[j]'hj) (List.getElem_mem hj) hne1)))))))
      exact ⟨hnmD.2, hR⟩
    refine lkSfV2Nb5PinScanLoop_total_safe ro hRo1 0 pes mvM.pins hDen0.2.2.2.2.2.2.1 hPinsLive
      (by
        rw [show pins + BitVec.ofNat 64 (0 * 32) = pins by simp]
        unfold lkSfNativeBinCtxMem at hmSp1; framecalc using hmSp1)
      fun baMkNm hBaRes => ?_
    by_cases hba0 : baMkNm = 0#64
    · rw [ite_eq_left hba0]
      exact hPackCur _ _ _ _ _ _ _ envData m1 rfl hEnvStep0 hEnvDep0 (by framecalc using hm1)
    rw [ite_eq_right hba0]
    rcases hBaRes with h0 | ⟨baNm, hBaL, _⟩; · exact absurd h0 hba0
    -- Step 4: `lk_sf_check_expr_std3`
    refine ⟨aHwpP, _, by unfold lkSfNativeBinTrigMem at hm1; framecalc using hm1, ?_⟩
    refine lkSfCheckExprStd3_decode_total_safe hEnvMv0
      (fun mObjX hRoX => lkDecodeObjsRo_roExpr hRoX haHwpDen.2) hPrfDep
      (by framecalc using hm1) fun stdOk m2 hm2 => ?_
    dsimp only
    by_cases hso : stdOk = 0#32
    · rw [ite_eq_left hso]
      exact hPackCur _ _ _ _ _ _ _ envData m2 rfl hEnvStep0 hEnvDep0
        (by dsimp only [F_mv]; framecalc using hm2)
    rw [ite_eq_right hso]
    -- Step 5: `lk_sf_verify_env_pinned`
    refine ⟨pins, np, _, by unfold lkSfNativeBinCtxMem at hm2; framecalc using hm2, ?_⟩
    refine lkSfVerifyEnvPinned_snapEnv_total_safe hNpLe hPesL hDen0.2.2.2.2.2.2 hEnvMv0
      (by framecalc using hm2) fun pinOk envData1 m3 hEnvEq1 hm3 => ?_
    have hbg1 : envData1.bag = envData.bag := by rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> rfl
    have hEnvStep1 : UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData1 := by
      rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> exact hEnvStep0
    have hEnvDep1 : sfEnvDepthOk st envData1 := by
      rcases hEnvEq1 with rfl | ⟨_, _, rfl⟩ <;> exact hEnvDep0
    dsimp only
    by_cases hpo : pinOk = 0#32
    · rw [ite_eq_left hpo]
      exact hPackCur _ _ _ _ _ _ _ envData1 m3 hbg1 hEnvStep1 hEnvDep1
        (by rw [hbg1]; dsimp only [F_mv]; framecalc using hm3)
    rw [ite_eq_right hpo]
    -- Step 6: `lk_sf_v2_nb5_check_proof`
    exact nb5_cb_afterPin ro Ψ hΨNb core hDeqPost hEqSafe hrt0 henv0 hShLen hsh0 hBagEq0 hbg1
      hEnvStep1 hEnvDep1 hMvSafe0 hShD0 hRoots0 hfit hwLe hb0Den hb1Den hRB0 hRB1 hEnc0 hEnc1
      haSymDen hRSym haWDen hRW haHwpDen hRPrf ⟨_, hCt0⟩ hCt1 hCt2 hCt3 hCt4 hBaL
      hRepackCtx hRetZero hOut (by dsimp only [F_mv]; framecalc using hm3)

end

private theorem nb5_foldFnEnv_post_mono_mem {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ₀ : Env} {g : Sym} {as bs : List Ty},
      g ∈ fns.map Fn.name → SpecMono (foldFnEnv ro Ψ Γ₀ fns g as bs)
  | [], _, _, _, _, hm => by cases hm
  | f :: fs, Γ₀, g, as, bs, hm => by
    dsimp only [foldFnEnv]
    by_cases htl : g ∈ fs.map Fn.name
    · exact nb5_foldFnEnv_post_mono_mem htl
    · rcases List.mem_cons.mp hm with rfl | hmem
      · intro xs m Q₁ Q₂ X₁ X₂ h himp
        rw [foldFnEnv_eq_of_not_mem htl] at h ⊢
        dsimp only [extendFnEnv] at h ⊢
        rw [ite_eq_left rfl] at h ⊢
        rcases h with ⟨h1, h2, hwp⟩; subst h1 h2
        exact ⟨rfl, rfl, wpRoInd_conseq (RoState.CodeExtends.refl ro) (Env.le_refl _)
          (fun _ _ _ _ _ _ _ hp => hp) (fun r m' hq => himp r m' hq) (fun _ _ _ _ hx => hx)
          _ m hwp⟩
      · exact False.elim (htl hmem)

/-! ## 7. Public Capstone 2: Full `lk_sf_v2_accel_cb` (`ZERO` External `hNb4`/`hNb5`/`hMv`) -/

public section

/-- **Full Unified V2 `lk_sf_v2_accel_cb` Total Memory Safety (`lkSfV2AccelCb_total_safe_full`):**
composes ALL THREE compiled sub-callbacks (`lk_sf_v2_native_bin_cb`, `lk_sf_v2_native_bin5_cb`,
and `lk_sf_v2_mode_v_cb`) directly via `lkSfV2AccelCb_total_safe` with **ZERO external
`hNb4Safe`, `hNb5Safe`, or `hMvSafe` hypotheses**! -/
theorem lkSfV2AccelCb_total_safe_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {modeV : Bool}
    (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env)
    (hxb : EnvXFree Γbase) (hΨM : ∀ p a b, SpecMono (Ψ p a b))
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    {S_eq : Spec [i64, i64, i64, i64] [i32]}
    {rt wctx e actx envP wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64}
    {uc pi cpi : BitVec 32}
    {tcSt hkCfg mvTrig mctx nbTrig nbCtx pins np tbl singH
     rsl ev roH pm cw cs sbaH zbaH u64H pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {shWords : List (BitVec 64)}
    {envData : LkDecodeEnvData} {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hNbAdj : nbCtx = nbTrig + 56#64)
    (core : SfTcCoreTotalSafe L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro rt)
    (hDeqPost : SfDeqAfterChkSafe core.S_tcIsDefEq rt)
    (hEqM : ScSpecMono S_eq) (hEqSafe : SfExprEqualTotalSafe S_eq rt)
    (hIp : Γbase.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTg : Γbase.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGt : Γbase.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGd : Γbase.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEn : Γbase.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hNu : Γbase.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hSl : Γbase.Has "lk_ro_sized_bytes_len" lkRoSizedBytesLenSpec)
    (hSc : Γbase.Has "lk_ro_sized_bytes_copy" lkRoSizedBytesCopySpec)
    (hIsSc : Γbase.Has "lk_is_scalar" lkIsScalarSpec)
    (hNe : Γbase.Has "lk_name_eq" lkNameEqSpec)
    (hRec : Γbase.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerRootedSpec)
    (hS3 : Γbase.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec)
    (hPi : Γbase.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec)
    (hFp : Γbase.Has "lk_env_const_proof_fastpath"
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) lkScFastAppLitEqRoSpec S_eq))
    (hClr : Γbase.Has "lk_tc_state_clear_caches" lkTcStateClearCachesExtSpec)
    (hMal : Γbase.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γbase.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γbase.Has "lk_tc_init" lkTcInitSpec)
    (hTd : Γbase.Has "lk_tc_destroy" lkTcDestroyExtSpec)
    (hChk : Γbase.Has "lk_tc_check" core.S_tcCheck)
    (hDeq : Γbase.Has "lk_tc_is_def_eq" core.S_tcIsDefEq)
    (hNat : Γbase.Has "lk_nat_from_u64" lkNatFromU64ReachSpec)
    (hNatRb : Γbase.Has "lk_nat_from_u64" lkNatFromU64Spec)
    (hInc : Γbase.Has "lk_inc" lkIncSpec) (hDec : Γbase.Has "lk_dec" lkDecReachSpec)
    (hApp : Γbase.Has "lk_expr_mk_app" lkExprMkAppReachSpec)
    (hAppRb : Γbase.Has "lk_expr_mk_app" lkDecExprMkAppSpec)
    (hMc : Γbase.Has "lk_expr_mk_const" lkExprMkConstReachSpec)
    (hNil : Γbase.Has "lk_list_nil" lkSfListNilSpec)
    (hMkLit : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkCpp0MkNatLitExprReachSpec)
    (hMkLitRb : Γbase.Has "lk_cpp0_mk_nat_lit_expr" lkDecMkNatLitSpec)
    (hMkRes : Γbase.Has "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec)
    (hMkProd : Γbase.Has "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec)
    (hJitExec : ∀ (pN iN sL : BitVec 64) (nP nI : Nat) (stJ : DecodeSt) (rootsJ : Bag)
        (F_exec : Mem 64 → Prop) (m0 : Mem 64) (K : Post [i32]),
      rt ≠ 0#64 → lkDecodeModel.den stJ pN (.nat nP) → lkDecodeModel.den stJ iN (.nat nI) →
      (lkDecodeModel.inv rt stJ rootsJ ⋆
       cell64 (mctx + 64#64) 0#64 ⋆ cell64 (mctx + 72#64) 0#64 ⋆ F_exec) m0 →
      (∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
        LkDecodePreservesOn stJ st' rootsJ (fun _ => True) →
        (rcN = 0#64 ∨ ∃ nR : Nat, lkDecodeModel.den st' rcN (.nat nR)) →
        (bufN = 0#64 ∨ ∃ nB : Nat, lkDecodeModel.den st' bufN (.nat nB)) →
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
              (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) rootsJ))) ⋆
         cell64 (mctx + 64#64) rcN ⋆ cell64 (mctx + 72#64) bufN ⋆ F_exec) m' →
        K (ret, ()) m') →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32]
        (rt, pN, iN, sL, mctx + 64#64, mctx + 72#64, ()) m0 K (fun _ _ _ _ => False))
    (hMvMeta : SfModeVBlobSafeMeta mvM)
    (hEvBound : ∀ nm, mvM.evalWpName = some nm → lkNameNumBounded nm)
    (hE : rt ≠ 0#64 → wctx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧
        roExprNamesDepthOk (lkExprToRo eE) ∧ lkExprHead5NumBounded eE)
    (hERoot : 0 < roots e)
    (hEnvSafe : envP ≠ 0#64 →
      UnivDeclStepTotalSafeBase.sfSafeEnvInv st envP envData ∧ sfEnvDepthOk st envData)
    (hm : (lkDecodeModel.inv rt st
             (bagAdd (if envP = 0#64 then bagEmpty else envData.bag) (bagAdd hBag roots)) ⋆
           TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
             uc pi cpi cenv cver ⋆
           (if envP = 0#64 then emp else envData.mem st envP) ⋆
           SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
             pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
             st hBag ⋆ F) m)
    (hOut : ∀ (rawR : BitVec 64) (werr' : BitVec 32) (envData' : LkDecodeEnvData)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envData' ∧
        sfEnvDepthOk st' envData' ∧ envData'.bag = envData.bag) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false ∧ lkDataIsGround outE.data = true) →
      (werr' ≠ 0#32 → rawR = 0#64) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd (if envP = 0#64 then bagEmpty else envData'.bag) (bagAdd hBag' roots)))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envData'.mem st' envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          st' hBag' ⋆ F) m' →
      Q (rawR, ()) m') :
    sfV2AccelCbEnv ro Ψ Γbase "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]
      (rt, wctx, e, actx, ()) m Q (fun _ _ _ _ => False) := by
  have hSfV2CtxMono : ∀ {st0 : DecodeSt} {ex0 hBag0 : Bag} {mx : Mem 64},
      SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st0
        hBag0 mx →
      SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd ex0 roots) st0 hBag0 mx := by
    intro st0 ex0 hBag0 mx hCtx
    rcases hCtx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, hR, rest⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, ?_, rest⟩
    exact ⟨fun q hq => bagAdd_pos_right (hR.1 q hq), bagAdd_pos_right hR.2.1,
      bagAdd_pos_right hR.2.2.1, bagAdd_pos_right hR.2.2.2.1,
      fun sh hmem hne => bagAdd_pos_right (hR.2.2.2.2 sh hmem hne)⟩
  have hSfV2CtxUnmono : ∀ {st0 : DecodeSt} {ex0 hBag0 : Bag} {mx : Mem 64},
      SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords roots →
      SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd ex0 roots) st0 hBag0 mx →
      SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st0
        hBag0 mx := by
    intro st0 ex0 hBag0 mx hR0 hCtx
    rcases hCtx with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      h18, h19, h20, h21, h22, h23, h24, h25, _, rest⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, hR0, rest⟩
  have hRoots0 : SfV2RootsIn rsl ev roH pm cw cs sbaH zbaH u64H pes shWords roots := by
    obtain ⟨_, _, _, _, hCtx, _⟩ := sep_iff.mp (by fperm hm :
      (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st hBag ⋆
       _) m)
    exact hCtx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Wait: inside `lkSfV2AccelCb_total_safe`, `hNb4Safe`, `hNb5Safe`, `hMvSafe` are called at
  -- arbitrary `st0`! Notice `st0` is ONLY reached from `st` via `LkDecodePreservesOn`, so let's
  -- run `lk_sf_v2_accel_cb` via `sfV2AccelCbEnv_has_accel_cb` directly (so `st0` inherits `hE`
  -- through `LkDecodePreservesOn`!).
  apply sfV2AccelCbEnv_has_accel_cb ro Ψ Γbase hxb
    (nb5_foldFnEnv_post_mono_mem (by decide))
    (nb5_foldFnEnv_post_mono_mem (by decide))
    (nb5_foldFnEnv_post_mono_mem (by decide))
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
  dsimp only [lkSfV2AccelCbSpec]
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ actx = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hOut 0#64 0#32 envData st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _)
      (fun h => let ⟨a, b⟩ := hEnvSafe h; ⟨a, b, rfl⟩) (Or.inl rfl) (fun h => absurd rfl h)
      (by simp only [↓reduceIte, bagAdd_empty_left]; exact hm)
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hact0, he0⟩ := not_or.mp h02
  have hUnp : ∀ {stX : DecodeSt} {hBagX : Bag} {R : Mem 64 → Prop} {mX : Mem 64},
      (SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots stX hBagX ⋆
       R) mX →
      mctx ≠ 0#64 ∧ nbCtx ≠ 0#64 ∧ hkCfg ≠ 0#64 ∧
      (∃ R1, (cell64 actx mctx ⋆ cell64 (actx + 8#64) nbCtx ⋆
        cell64 (mctx + 8#64) hkCfg ⋆ cell64 (hkCfg + 8#64) ev ⋆ R1) mX) := by
    intro stX hBagX R mX hmX
    obtain ⟨m1, m2, hu, hd, hC, hR⟩ := sep_iff.mp hmX
    rcases hC with ⟨_, _, hhk, _, hm0, _, hnb0, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hmC⟩
    have hmAll := sep_iff.mpr ⟨m1, m2, hu, hd, hmC, hR⟩
    unfold lkSfV2AccelCtxMem lkSfModeVCtxMem lkSfHookCfgMem at hmAll
    exact ⟨hm0, hnb0, hhk, _, by framecalc using hmAll⟩
  obtain ⟨hmc0, hnb0, hhk0, _, hmPtr0⟩ := hUnp (by fperm hm)
  refine ⟨nbCtx, _, by fperm hmPtr0, ?_⟩; rw [ite_eq_right hnb0]
  have hE1 : rt ≠ 0#64 → wctx ≠ 0#64 → nbCtx ≠ 0#64 → e ≠ 0#64 → envP ≠ 0#64 →
      ∃ eE : LkExpr, lkDecodeModel.den st e (.expr eE) ∧ roExprNamesDepthOk (lkExprToRo eE) :=
    fun a b _ c d => let ⟨eE, h1, h2, _⟩ := hE a b c d; ⟨eE, h1, h2⟩
  -- Helper: Mode-V fallback after `nb4` and `nb5` miss
  have hFallbackMv : ∀ (envD : LkDecodeEnvData) (stX : DecodeSt) (exX hBagX : Bag) (mX : Mem 64),
      LkDecodePreservesOn st stX roots
        (fun q => q = tcSt ∨ q = wctx ∨ (envP ≠ 0#64 ∧ q = envP) ∨ ∀ mF, F mF → q ∈ mF) →
      (envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv stX envP envD ∧
        sfEnvDepthOk stX envD ∧ envD.bag = envData.bag) →
      (lkDecodeModel.inv rt stX
          (bagAdd (if envP = 0#64 then bagEmpty else envD.bag)
            (bagAdd hBagX (bagAdd exX roots))) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
          uc pi cpi cenv cver ⋆
        (if envP = 0#64 then emp else envD.mem stX envP) ⋆
        SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
          pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots
          stX hBagX ⋆ F) mX →
      ∃ (mctx' : BitVec 64) (Rm : Mem 64 → Prop), (cell64 actx mctx' ⋆ Rm) mX ∧
        if mctx' = 0#64 then Q (0#64, ()) mX
        else lkCps (foldFnEnv ro Ψ Γbase lkSfV2CbPreAccel_fns "lk_sf_v2_mode_v_cb"
            [i64, i64, i64, i64] [i64]) (rt, wctx, e, mctx', ()) Q mX := by
    intro envD stX exX hBagX mX hprX hEnvX hmX
    obtain ⟨_, _, _, _, hmPtrX⟩ := hUnp (by fperm hmX)
    refine ⟨mctx, _, by fperm hmPtrX, ?_⟩; rw [ite_eq_right hmc0]
    have hmXM := sep_mono
      (P := SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots stX hBagX)
      (fun _ h => hSfV2CtxMono (ex0 := exX) h) (by fperm hmX)
    refine lkSfV2ModeVCb_total_safe ro [bvSolveVerifiedBin] Ψ Γbase hxb
      (fun p a b xs m0 P1 P2 E1 E2 hP _ h => hΨM p a b xs m0 P1 P2 E1 E2 h hP)
      core hDeqPost hEqM hEqSafe hRec hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq hInc hDec
      hIsSc hNat hApp hNil hMkLit hMkRes hMkProd hJitExec hMvMeta
      (fun a b _ c d =>
        let ⟨eE, hd, hdep, _⟩ := hE a b c d
        ⟨eE, hprX.1 e (.expr eE) hERoot hd, hdep⟩)
      (bagAdd_pos_right hERoot)
      (fun h => let ⟨a, b, _⟩ := hEnvX h; ⟨a, b⟩)
      (by fperm hmXM)
      fun rawR werr' envD' st' ex' hBag' m' hprM hEnvM hResM hwM hm' => ?_
    have hprTot := hprX.trans (hprM.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h))
    have hEnvTot : envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st' envP envD' ∧
        sfEnvDepthOk st' envD' ∧ envD'.bag = envData.bag :=
      fun h => let ⟨a, b, c⟩ := hEnvM h; ⟨a, b, c.trans (hEnvX h).2.2⟩
    have hmUn := sep_mono
      (P := SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
        pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
        (bagAdd exX roots) st' hBag')
      (fun _ h => hSfV2CtxUnmono hRoots0 h) (by fperm hm')
    have hbg : bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
          (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag)
            (bagAdd hBag' (bagAdd exX roots)))) =
        bagAdd (bagAdd ex' exX) (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
          (bagAdd (if envP = 0#64 then bagEmpty else envD'.bag) (bagAdd hBag' roots))) := by
      funext q; simp only [bagAdd]; omega
    rw [hbg] at hmUn
    exact hOut rawR werr' envD' st' (bagAdd ex' exX) hBag' m' hprTot hEnvTot hResM hwM
      (by fperm hmUn)
  -- Dispatch 1: 4-arg NativeBin (`lkSfV2NativeBinCb_total_safe` lifted to `Ψ`)
  refine nb5_foldFnEnv_mono_both hΨNb (Env.le_refl _) _ _ _ _ _ _ _
    (lkSfV2NativeBinCb_total_safe ro Γbase hxb hNbAdj core hDeqPost hEqM hEqSafe
      hIp hTg hGt hGd hEn hNu hSl hSc hIsSc hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
      hNat hNatRb hInc hDec hApp hAppRb hNil hMkLit hMkLitRb hE1 hERoot hEnvSafe hm
      fun res4 werr1 envD1 st1 ex1 hBag1 m1 hpr1 hEnv1 hRes4 hw1 hm1' => ?_)
  refine ⟨werr1, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm1'; fperm hm1', ?_⟩
  by_cases hr4 : res4 ≠ 0#64 ∨ werr1 ≠ 0#32
  · rw [ite_eq_left hr4]
    have hRes4' : res4 = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st1 res4 (.expr outE) ∧
        isTaggedScalar res4 = false ∧ lkDataIsGround outE.data = true :=
      hRes4.imp_right fun ⟨outE, _, _, _, _, _, hd, hns, hg⟩ => ⟨outE, hd, hns, hg⟩
    exact hOut res4 werr1 envD1 st1 ex1 hBag1 m1 hpr1 hEnv1 hRes4' hw1 hm1'
  rw [ite_eq_right hr4]
  have hr40 : res4 = 0#64 := Classical.not_not.mp (fun h => hr4 (Or.inl h))
  have hw10 : werr1 = 0#32 := Classical.not_not.mp (fun h => hr4 (Or.inr h))
  subst hr40; subst hw10
  obtain ⟨_, _, _, _, hmPtr1⟩ := hUnp (by fperm hm1')
  refine ⟨mctx, _, by fperm hmPtr1, ?_⟩; rw [ite_eq_right hmc0]
  refine ⟨hkCfg, _, by fperm hmPtr1, ?_⟩; rw [ite_eq_right hhk0]
  refine ⟨nbCtx, ev, _, by fperm hmPtr1, ?_⟩
  -- Dispatch 2: 5-arg NativeBin (`lkSfV2NativeBin5Cb_total_safe`!)
  have hbg1 : bagAdd ex1 (bagAdd (if (0#64 : BitVec 64) = 0#64 then bagEmpty else bagSingle 0#64)
        (bagAdd (if envP = 0#64 then bagEmpty else envD1.bag) (bagAdd hBag1 roots))) =
      bagAdd (if envP = 0#64 then bagEmpty else envD1.bag) (bagAdd hBag1 (bagAdd ex1 roots)) := by
    simp only [↓reduceIte, bagAdd_empty_left]; funext q; simp only [bagAdd]; omega
  rw [hbg1] at hm1'
  have hm1M := sep_mono
    (P := SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords roots st1 hBag1)
    (fun _ h => hSfV2CtxMono (ex0 := ex1) h) (by fperm hm1')
  refine lkSfV2NativeBin5Cb_total_safe ro Ψ Γbase hxb hΨM hΨNb core hDeqPost hEqM hEqSafe
    hIp hTg hGt hGd hEn hNu hSl hSc hNe hS3 hPi hFp hClr hMal hFree hInit hTd hChk hDeq
    hNatRb hInc hDec hApp hMc hNil hMkLit hMkLitRb hEvBound
    (fun a b _ c d =>
      let ⟨eE, hd, hdep, hbnd⟩ := hE a b c d
      ⟨eE, hpr1.1 e (.expr eE) hERoot hd, hdep, hbnd⟩)
    (bagAdd_pos_right hERoot)
    (fun h => let ⟨a, b, _⟩ := hEnv1 h; ⟨a, b⟩)
    (by fperm hm1M)
    fun res5 werr2 envD2 st2 ex2 hBag2 m2 hpr2 hEnv2 hRes5 hw2 hm2 => ?_
  have hpr12 := hpr1.trans (hpr2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h))
  have hEnv12 : envP ≠ 0#64 → UnivDeclStepTotalSafeBase.sfSafeEnvInv st2 envP envD2 ∧
      sfEnvDepthOk st2 envD2 ∧ envD2.bag = envData.bag :=
    fun h => let ⟨a, b, c⟩ := hEnv2 h; ⟨a, b, c.trans (hEnv1 h).2.2⟩
  have hm2Un := sep_mono
    (P := SfV2AccelCtxInv ro [bvSolveVerifiedBin] rt actx tcSt hkCfg mvTrig mctx nbTrig nbCtx
      pins np tbl singH rsl ev roH pm cw cs sbaH zbaH u64H pExec pes mvM shWords
      (bagAdd ex1 roots) st2 hBag2)
    (fun _ h => hSfV2CtxUnmono hRoots0 h) (by fperm hm2)
  refine ⟨werr2, _, by unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hm2Un; fperm hm2Un, ?_⟩
  by_cases hr5 : res5 ≠ 0#64 ∨ werr2 ≠ 0#32
  · rw [ite_eq_left hr5]
    have hbg2 : bagAdd ex2 (bagAdd (if res5 = 0#64 then bagEmpty else bagSingle res5)
          (bagAdd (if envP = 0#64 then bagEmpty else envD2.bag)
            (bagAdd hBag2 (bagAdd ex1 roots)))) =
        bagAdd (bagAdd ex2 ex1) (bagAdd (if res5 = 0#64 then bagEmpty else bagSingle res5)
          (bagAdd (if envP = 0#64 then bagEmpty else envD2.bag) (bagAdd hBag2 roots))) := by
      funext q; simp only [bagAdd]; omega
    rw [hbg2] at hm2Un
    exact hOut res5 werr2 envD2 st2 (bagAdd ex2 ex1) hBag2 m2 hpr12 hEnv12 hRes5 hw2
      (by fperm hm2Un)
  rw [ite_eq_right hr5]
  have hr50 : res5 = 0#64 := Classical.not_not.mp (fun h => hr5 (Or.inl h))
  have hw20 : werr2 = 0#32 := Classical.not_not.mp (fun h => hr5 (Or.inr h))
  subst hr50; subst hw20
  have hbg2 : bagAdd ex2 (bagAdd (if (0#64 : BitVec 64) = 0#64 then bagEmpty else bagSingle 0#64)
        (bagAdd (if envP = 0#64 then bagEmpty else envD2.bag) (bagAdd hBag2 (bagAdd ex1 roots)))) =
      bagAdd (if envP = 0#64 then bagEmpty else envD2.bag)
        (bagAdd hBag2 (bagAdd (bagAdd ex2 ex1) roots)) := by
    simp only [↓reduceIte, bagAdd_empty_left]; funext q; simp only [bagAdd]; omega
  rw [hbg2] at hm2Un
  exact hFallbackMv envD2 st2 (bagAdd ex2 ex1) hBag2 m2 hpr12 hEnv12 (by fperm hm2Un)

end


/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfV2NativeBin5Cb_total_safe
#assert_std3 lkSfV2AccelCb_total_safe_full

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb5
