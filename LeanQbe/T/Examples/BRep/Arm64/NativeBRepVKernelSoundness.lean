/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepExportV3
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelPoly
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3D
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAlg
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedSsi
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCallSpecs
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DGlueMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DMath
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Wp
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` V-Kernel Soundness (All `6` Binaries)
  (`Arm64/NativeBRepVKernelSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Lifts flagship flat-buffer & pure-register `QbeCallSpec` contracts across ALL `6` V-Kernel
   Arm64 machine-code binaries (`brepVKernelPolyImg.image`, `brepVKernelAlgImg.image`,
   `brepVkSsiImg.image`, `brepVkAbImg.image`, `brepVkCad3dImg.image`, `brepStepV3Img.image`) via
   `Real.lift (by decide)` directly to closed host-free AAPCS64 `CodeImage.Spec byteSem` (`12`).
2. Lifts full arbitrary pointer-graph flagship contracts directly to closed host-free Arm-XML
   `stepB` / `byteStep1` / `ByteSteps` machine-code soundness theorems:
   * `vkStepV3_arm64_export_sound_and_complete`, `vkAb_arm64_classify_csg_sound_set3`,
     `vkAb_arm64_pack_then_stepv3_sound`, `vkPoly_arm64_shell_wf_and_vol6_sound`;
   * Gap-4a verified host-glue replacements on `brepVkCad3dImg.image`:
     `vkCad3d_arm64_check_convex_containment_sound_set3`,
     `vkCad3d_arm64_check_2d_loop_simple_sound`, and `vkCad3d_arm64_promote_poly_to_pbt_sound`
     (with exact `BspTree`/`SetEq3` equivalence);
   * **`vkGrand_arm64_cad3d_bool_stepv3_sound`**: **SINGLE-WITNESS THREE-BINARY** closed
     machine-code composition threading ONE shared `(solA, solB, op, sh)` across
     `brepVkCad3dImg.image` → `brepVkAbImg.image` → `brepStepV3Img.image`.
3. Concrete `X0 = 1#64` non-vacuity Arm-XML `ByteSteps` execution witnesses:
   `vkAb_arm64_classify_csg_inside_witness` (`brepVkAbImg.image`) and
   `vkCad3d_arm64_check_convex_containment_witness` (`brepVkCad3dImg.image`, concentric spheres).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepExportV3
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelPoly
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3D
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAlg
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedSsi

/-! ## 1. Lifted AAPCS64 Arm64 `byteSem` `CodeImage.Spec` Theorems (All `6` V-Kernel Binaries) -/

public section

/-- 1. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkab_check_surf`. -/
theorem vkAbCheckSurf_arm64_spec :
    brepVkAbImg.image.Spec byteSem vkAbCheckSurfDom "brep_vkab_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfPost :=
  brepVkAbReal.lift (by decide) vkAbCheckSurf_callSpec

/-- 2. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkab_eval_surf_sign`. -/
theorem vkAbEvalSurfSign_arm64_spec (px py pz inw : UInt64) :
    brepVkAbImg.image.Spec byteSem (vkAbEvalSurfSignDom px py pz inw) "brep_vkab_eval_surf_sign"
      (vkAbEvalSurfSignAbi px py pz inw) (vkAbEvalSurfSignPost px py pz inw) :=
  brepVkAbReal.lift (by decide) (vkAbEvalSurfSign_callSpec px py pz inw)

/-- 3. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_stepv3_check_ax2`. -/
theorem vkStepV3CheckAx2_arm64_spec :
    brepStepV3Img.image.Spec byteSem vkStepV3CheckAx2Dom "brep_stepv3_check_ax2"
      vkStepV3CheckAx2Abi vkStepV3CheckAx2Post :=
  brepStepV3Real.lift (by decide) vkStepV3CheckAx2_callSpec

/-- 4. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vk_gcd_u64`. -/
theorem vkPolyGcdU64_arm64_spec (a b : UInt64) :
    brepVKernelPolyImg.image.Spec byteSem (vkPolyGcdU64Dom a b) "brep_vk_gcd_u64"
      (vkPolyGcdU64Abi a b) (vkPolyGcdU64Post a b) :=
  brepVKernelPolyReal.lift (by decide) (vkPolyGcdU64_callSpec a b)

/-- 5. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vk_orient2d`. -/
theorem vkPolyOrient2d_arm64_spec (au av bu bv cu cv : UInt64) :
    brepVKernelPolyImg.image.Spec byteSem (vkPolyOrient2dDom au av bu bv cu cv) "brep_vk_orient2d"
      (vkPolyOrient2dAbi au av bu bv cu cv) (vkPolyOrient2dPost au av bu bv cu cv) :=
  brepVKernelPolyReal.lift (by decide) (vkPolyOrient2d_callSpec au av bu bv cu cv)

/-- 6. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkcad3d_check_surf`. -/
theorem vkCad3dCheckSurf_arm64_spec :
    brepVkCad3dImg.image.Spec byteSem vkAbCheckSurfDom "brep_vkcad3d_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfPost :=
  brepVkCad3dReal.lift (by decide) vkCad3dCheckSurf_callSpec

/-- 7. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkcad3d_eval_surf_sign_q`. -/
theorem vkCad3dEvalSurfSignQ_arm64_spec (px py pz q inw : UInt64) :
    brepVkCad3dImg.image.Spec byteSem (vkCad3dEvalSurfSignQDom px py pz q inw)
      "brep_vkcad3d_eval_surf_sign_q"
      (vkCad3dEvalSurfSignQAbi px py pz q inw) (vkCad3dEvalSurfSignQPost px py pz q inw) :=
  brepVkCad3dReal.lift (by decide) (vkCad3dEvalSurfSignQ_callSpec px py pz q inw)

/-- 8. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkcad3d_cmp_mul128`. -/
theorem vkCad3dCmpMul128_arm64_spec (a b c d : UInt64) :
    brepVkCad3dImg.image.Spec byteSem (vkCad3dCmpMul128Dom a b c d) "brep_vkcad3d_cmp_mul128"
      (vkCad3dCmpMul128Abi a b c d) (vkCad3dCmpMul128Post a b c d) :=
  brepVkCad3dReal.lift (by decide) (vkCad3dCmpMul128_callSpec a b c d)

/-- 9. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkalg_bi_gcd_u64`. -/
theorem vkAlgBiGcdU64_arm64_spec (a b : UInt64) :
    brepVKernelAlgImg.image.Spec byteSem (vkAlgBiGcdU64Dom a b) "brep_vkalg_bi_gcd_u64"
      (vkAlgBiGcdU64Abi a b) (vkAlgBiGcdU64Post a b) :=
  brepVKernelAlgReal.lift (by decide) (vkAlgBiGcdU64_callSpec a b)

/-- 10. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkalg_bi_cmp_mag`. -/
theorem vkAlgBiCmpMag_arm64_spec (offA lenA offB lenB : UInt64) :
    brepVKernelAlgImg.image.Spec byteSem (vkAlgBiCmpMagDom offA lenA offB lenB)
      "brep_vkalg_bi_cmp_mag"
      (vkAlgBiCmpMagAbi offA lenA offB lenB) (vkAlgBiCmpMagPost offA lenA offB lenB) :=
  brepVKernelAlgReal.lift (by decide) (vkAlgBiCmpMag_callSpec offA lenA offB lenB)

/-- 11. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkssi_check_surf`. -/
theorem vkSsiCheckSurf_arm64_spec :
    brepVkSsiImg.image.Spec byteSem vkSsiCheckSurfDom "brep_vkssi_check_surf"
      vkSsiCheckSurfAbi vkSsiCheckSurfPost :=
  brepVkSsiReal.lift (by decide) vkSsiCheckSurf_callSpec

/-- 12. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkssi_angle_lt`. -/
theorem vkSsiAngleLt_arm64_spec (tx1 ty1 k1 tx2 ty2 k2 : UInt64) :
    brepVkSsiImg.image.Spec byteSem (vkSsiAngleLtDom tx1 ty1 k1 tx2 ty2 k2) "brep_vkssi_angle_lt"
      (vkSsiAngleLtAbi tx1 ty1 k1 tx2 ty2 k2) (vkSsiAngleLtPost tx1 ty1 k1 tx2 ty2 k2) :=
  brepVkSsiReal.lift (by decide) (vkSsiAngleLt_callSpec tx1 ty1 k1 tx2 ty2 k2)

end

/-! ## 2. Generic Closed Host-Free Arm-XML `stepB`/`ByteSteps` Mutating-Heap Lifter -/

private theorem arm64_vk_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_vk_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64} {off : Nat}
    {s : _root_.MachineData} {st' : _root_.MachineState}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hoff : off < img.text.size) (hra : RaOutsideImage baseAddr img.text.size ra)
    (hsteps : ByteSteps img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) : baseAddr.toUInt64.toNat % 4 = 0 := by
  have hpcNat := pcNat_add_off hfit hoff
  cases hsteps with
  | refl =>
    dsimp only at hpc
    have : ra.toUInt64.toNat = baseAddr.toUInt64.toNat + off := by rw [← hpc]; exact hpcNat
    rcases hra with hlt | hgt <;> omega
  | step hfirst _ =>
    unfold byteStepRel stepB at hfirst; dsimp only at hfirst
    have hin : baseAddr.toUInt64.toNat ≤ (baseAddr + Int64.ofNat off).toUInt64.toNat ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat <
          baseAddr.toUInt64.toNat + img.text.size := by omega
    rw [dite_eq_left hin] at hfirst
    by_cases hal : baseAddr.toUInt64.toNat % 4 = 0 ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat % 4 = 0 ∧
        (baseAddr + Int64.ofNat off).toUInt64.toNat + 4 ≤
          baseAddr.toUInt64.toNat + img.text.size
    · exact hal.1
    · rw [dite_eq_right hal] at hfirst; exact False.elim hfirst

private noncomputable abbrev arm64VkByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
  mach := arm64Machine
  CodeLoaded := Arm64V2CodeLoaded ArmXmlKrakenDecodeRel
  BaseOk := fun b => b.toUInt64.toNat % 4 = 0
  ProgClean := fun p => noLitAddrProg p = true
  byteSem := byteSem
  stepBDone := fun img baseAddr st => stepB img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  effReach := arm64EffectsReach
  progOf := @_root_.Host.prog
  layoutOf := @_root_.Host.layout
  exeOf := @_root_.Host.exe
  interpOf := fun h => @_root_.Directives.interp (Kraken.Executable.labels (@_root_.Host.exe h))

private theorem arm64VkByteSemBridge : ByteSemBridge arm64VkByteSemOps where
  hLoaded := arm64LoadedOk ArmXmlKrakenDecodeRel
  hDoneMk := fun _ => rfl
  hStep1 := fun _ _ _ => rfl
  hStepRel := fun _ _ _ => rfl
  hallDone := fun _ _ h => h
  hExeGetElem := fun h k => @_root_.Host.exe_getElem? h k
  hLoadTextSize := fun hload => by
    have hlen : (Kraken.Executable.program (@_root_.Host.exe _)).length =
        (_root_.Host.prog).length := by simp [_root_.Host.exe, Kraken.Layout.apply]
    rw [hlen]; exact hload.text_size_eq.symm
  hLoadStart := fun hload => hload.layout_start
  hLoadFits := fun hload => hload.fits_addr
  hPcIff := fun _ _ => Iff.rfl
  hByteStepRelStutter := fun hra => byte_stepRel_stutter_of_ra_outside hra
  hBaseOfByteSteps := arm64_vk_baseAlign_of_byteSteps
  hNil := fun _ _ _ _ => rfl
  hStepInert := fun h k d _ data pc ret hpk hsz => by
    dsimp only [_root_.Directives.interp]
    exact @inert_of_size_zero h.prog h.layout (Kraken.Executable.labels (@_root_.Host.exe h))
      k d hpk hsz data ⟨pc, pc + Int64.ofNat (h.layout.size k)⟩ _ ret
  hPre := fun h _ _ hc hp => @_root_.Host.directivesAtAddress_addrOf h _ _ hc hp
  hLabelSize := fun _ _ _ hpk => by unfold Kraken.Layout.size; rw [hpk]
  hByteArrayFail := fun h _ _ k bs hpk hpos => by
    have hszB : h.layout.size k = bs.size := by unfold Kraken.Layout.size; rw [hpk]
    have hneEmpty : bs.isEmpty = false := by
      cases hbs : bs.size with | zero => omega | succ _ => simp [ByteArray.isEmpty, hbs]
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hneEmpty]; exact id
  hWordFail := fun h _ _ k bytes _ hpk hpos => by
    have hszW : h.layout.size k = bytes := by unfold Kraken.Layout.size; rw [hpk]
    cases bytes with
    | zero => omega
    | succ _ =>
      dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]; exact id
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_vk_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_vk_fit0 {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem arm64_vk_ra_outside (sz : Nat) : RaOutsideImage 0x400000 sz 0x1234 :=
  Or.inl (by decide)

private theorem arm64_vk_byteStep_of_nativeSpec_mut
    (unit : QbeUnit) {maxB : Nat}
    (cert : LinkedCert armTarget armLayout armLegalTarget armLabelClean unit.mod [] [] 0 maxB)
    (hMaxB : maxB < 2 ^ 64) (hBdLe : ∀ f, cert.bound f ≤ maxB)
    (hAcy : unit.mod.checkAcyclic = true)
    {img : CodeImage} (hImgSz : img.text.size < 2 ^ 63)
    (hHost : ∀ (b : Int64), b.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∃ h : _root_.Host, cert.code.IsInfixAt h.prog 0 ∧
        Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img b h ∧ noLitAddrProg h.prog = true)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ unit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hent : img.entry? fn = some off)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra maxB ⋆ R)
    (hspec : ∀ m, P m → unit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 img baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s maxB ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨host, hc, hload, hnoLit⟩ := hHost baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert unit cert hAcy rfl
    host hc ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hload) hmem
  let b := cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 maxB) (maxB - b)
  have hble : b ≤ maxB := hBdLe fn
  obtain ⟨m, hm, hmEqMax⟩ := sep_extract_eq hmemSep
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmEqMax
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  have hsplit : (P_lo ⋆ arm64BenchAbi.entryFrame s ra b) ms :=
    region_split_bound sp hble hMaxB hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (Eq m ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s ra b)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have hrearr1 : (Eq m ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s ra b)) =
      (Eq m ⋆ arm64BenchAbi.entryFrame s ra b ⋆ P_lo) := by
    rw [sep_comm P_lo (arm64BenchAbi.entryFrame s ra b), ← sep_assoc]
  have h2 : (Eq m ⋆ arm64BenchAbi.entryFrame s ra b ⋆ P_lo ⋆ R) s.dmem :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  have hmEq : s.dmem =⋆ Eq m ⋆ arm64BenchAbi.entryFrame s ra b ⋆ (P_lo ⋆ R) :=
    sep_cast h2 (sep_assoc (Eq m ⋆ arm64BenchAbi.entryFrame s ra b) P_lo R)
  have hevHost := abi_of_returns arm64BenchAbi host hfnSpec
    (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : arm64BenchAbi.T.mach.labelAddr host fn = baseAddr + Int64.ofNat off :=
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).entry_label_eq hload hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually (armTarget.mach.step host)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s maxB ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨r, ⟨⟩⟩, m', hq, hrets, hmem'⟩ => by
        have hr : (st.data.regs.getXReg .X0).toBitVec = r := arm64BenchAbi.retGpr_eq_of_retsIn hrets
        have hQ : ∀ m1, Eq m' m1 → Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1 := fun _ heq =>
          hr.symm ▸ heq ▸ hq
        have hExitMerge :
            (P_lo ⋆ arm64BenchAbi.exitFrame s b) = arm64BenchAbi.exitFrame s maxB := by
          have hsp' := region_split (a := sp - BitVec.ofNat 64 maxB)
            (n1 := maxB - b) (n2 := b) (by omega)
          rw [bv64_sub_add_sub sp hble, show (maxB - b) + b = maxB by omega] at hsp'
          exact hsp'.symm
        have hmem1 : ((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
            arm64BenchAbi.exitFrame s b ⋆ (P_lo ⋆ R)) st.data.dmem :=
          sep_mono (fun _ hL => sep_mono hQ hL) hmem'
        have hmem2 : ((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
            arm64BenchAbi.exitFrame s maxB ⋆ R) st.data.dmem := by
          have heq : (((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
              arm64BenchAbi.exitFrame s b) ⋆ (P_lo ⋆ R)) =
              (((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
              arm64BenchAbi.exitFrame s maxB) ⋆ R) := by
            rw [sep_assoc _ (arm64BenchAbi.exitFrame s b) (P_lo ⋆ R),
              ← sep_assoc (arm64BenchAbi.exitFrame s b) P_lo R,
              sep_comm (arm64BenchAbi.exitFrame s b) P_lo, hExitMerge,
              ← sep_assoc _ (arm64BenchAbi.exitFrame s maxB) R]
          exact sep_cast hmem1 heq
        exact ⟨hpc, hcal, hsp, hmem2⟩)
      hevHost
  exact arm64VkByteSemBridge.eventually_byte_of_eventually_host halign hload hImgSz hnoLit hra
    (fun st hp => hp.1) hevHost'

private theorem arm64_exists_init_4096 (payload : List UInt8)
    (hplen : payload.length ≤ maxNativeArenaBytes) (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    ∃ (s : _root_.MachineData) (R : Mem 64 → Prop),
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      (s.regs.getXReg .X0).toBitVec = a0 ∧ (s.regs.getXReg .X1).toBitVec = a1 ∧
      (s.regs.getXReg .X2).toBitVec = a2 ∧ (s.regs.getXReg .X3).toBitVec = a3 ∧
      (s.regs.getXReg .X4).toBitVec = a4 ∧ (s.regs.getXReg .X5).toBitVec = a5 ∧
      (s.dmem =⋆
        Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s (0x1234 : Int64) 4096 ⋆ R) := by
  let s := arm64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5
  have hargs := arm64LowInitOk.args_eq payload a0 a1 a2 a3 a4 a5
  have hstack := arm64LowInitOk.stack_pre payload a0 a1 a2 a3 a4 a5
  have hmsplit := arm64LowInitOk.mem_split hplen a0 a1 a2 a3 a4 a5
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmsplit
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := arm64Machine.shrink_entryFrame s 0x1234 4096 maxNativeStack
    (by unfold maxNativeStack; decide) (by unfold maxNativeStack; decide) ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (Eq (payload.At 0x20000#64) ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s 0x1234 4096)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have hrearr1 : (Eq (payload.At 0x20000#64) ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s 0x1234 4096)) =
      (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 4096 ⋆ P_lo) := by
    rw [sep_comm P_lo (arm64BenchAbi.entryFrame s 0x1234 4096), ← sep_assoc]
  have h2 : (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 4096 ⋆ P_lo ⋆ _)
      s.dmem := sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  exact ⟨s, P_lo ⋆ _, hstack, hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
    hargs.2.2.2.2.1, hargs.2.2.2.2.2,
    sep_cast h2
      (sep_assoc (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 4096) P_lo _)⟩

/-! ## 3. Flagship AAPCS64 Arm64 `ByteSteps` Soundness & Shared-Witness Composition -/

public section

/-- **Flagship AAPCS64 Arm64 STEP v3 Export `ByteSteps` Soundness & Anti-Stub Completeness
(`brepStepV3Img.image`):**
For ANY observed Arm-XML `ByteSteps` run of `brep_stepv3_export` (with NO assumption on `X0`),
certifies full tri-branch `X0 ∈ {1, 5, 6}` behavior, exact `stepV3ExportBytes sc` +
`StepV3SceneValid sc` (whence `brep_stepv3_export_soundness`, ISO-10303-21, `WR5`, `CReal` cone
`< cPi / 2`, non-spindle torus) on `X0 = 1#64`, exact `5#64` / `6#64` failure frames, and full
`brep_stepv3_export_complete` anti-stub `iff` completeness under `StepV3ScenePtrsOk`! -/
theorem vkStepV3_arm64_export_sound_and_complete
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sc : StepV3SceneModel} {R_scene R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepV3Img.image.text.size < 2 ^ 64)
    (hent : brepStepV3Img.image.entry? "brep_stepv3_export" = some off)
    (hra : RaOutsideImage baseAddr brepStepV3Img.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = descPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = bufPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = capBv)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = outLenPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hOutNe : outLenPtr ≠ 0#64) (hDescNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hmem : s.dmem =⋆
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
        StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
      arm64BenchAbi.entryFrame s ra 2048 ⋆ R_caller)
    (hsteps : ByteSteps brepStepV3Img.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    let rc := (st'.data.regs.getXReg .X0).toBitVec
    (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) ∧
    (rc = 1#64 →
      StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap ∧
      (stepV3ExportBytes sc).length ≤ capBv.toNat ∧
      (st'.data.dmem =⋆
        (bytes bufPtr (stepV3ExportBytes sc) ⋆
          region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
            (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R_scene) ⋆
        arm64BenchAbi.exitFrame s 2048 ⋆ R_caller) ∧
      (let out := stepV3ExportBytes sc
       ((∃ suf, out = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf) ∧
        (∃ pre, out = pre ++ stepV3AsciiBytes "ENDSEC;\nEND-ISO-10303-21;\n") ∧
        (∃ pre suf, out = pre ++ stepV3AbsrSdrBytes sc ++ suf)) ∧
       StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
       (∀ f (hf : f < sc.faces.length),
         let fc := sc.faces[f]'hf
         (fc.surfKind = stepV3SurfCone →
           (0 : CReal) < stepV3NatCReal sc.flags fc.rMinorS ∧
           stepV3NatCReal sc.flags fc.rMinorS < cPi / (2 : CReal)) ∧
         (fc.surfKind = stepV3SurfTorus →
           (0 : Rat) < stepV3NatRat sc.flags fc.rMinorS ∧
           stepV3NatRat sc.flags fc.rMinorS < stepV3NatRat sc.flags fc.rMajorS)))) ∧
    (rc = 5#64 →
      (stepV3MaxCap < capBv.toNat ∨
        (StepV3SceneValid sc ∧ capBv.toNat < (stepV3ExportBytes sc).length)) ∧
      (st'.data.dmem =⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
          StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
        arm64BenchAbi.exitFrame s 2048 ⋆ R_caller)) ∧
    (rc = 6#64 →
      capBv.toNat ≤ stepV3MaxCap ∧
      (¬ StepV3SceneValid sc ∨ ¬ StepV3ScenePtrsOk descPtr sc st'.data.dmem) ∧
      (st'.data.dmem =⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
          StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
        arm64BenchAbi.exitFrame s 2048 ⋆ R_caller)) ∧
    (StepV3ScenePtrsOk descPtr sc st'.data.dmem →
      (rc = 1#64 ↔ StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap ∧
        (stepV3ExportBytes sc).length ≤ capBv.toNat) ∧
      (rc = 6#64 ↔ capBv.toNat ≤ stepV3MaxCap ∧ ¬ StepV3SceneValid sc) ∧
      (StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap →
        rc ≠ 6#64 ∧
        (rc = 1#64 ↔ (stepV3ExportBytes sc).length ≤ capBv.toNat) ∧
        (rc = 5#64 ↔ capBv.toNat < (stepV3ExportBytes sc).length))) := by
  have hmemFn : (⟨"brep_stepv3_export", nativeSig vkStepV3ExportNativeArgs, [i64],
      brep_stepv3_export.body⟩ : Fn) ∈ brepStepExportV3Unit.mod.fns := by
    change brep_stepv3_export ∈ brepStepExportV3Mod.fns
    simp [brepStepExportV3Mod, brepStepExportV3_fns]
  have hev := arm64_vk_byteStep_of_nativeSpec_mut brepStepExportV3Unit brepStepV3Arm64Cert
    (maxB := 2048) (by decide)
    brepStepV3Arm64Cert.bound_le_max brepStepExportV3Mod_checkAcyclic brepStepV3Img_ok.size_lt
    (fun b hb => by
      obtain ⟨hc, hL⟩ := brepStepV3Img.hosts b hb
      exact ⟨ImageCheck.imageHostOf brepStepV3Img.core b, hc, hL, brepStepV3_noLitAddr b hb⟩)
    hmemFn halign hfit hent hra (arm64Machine.argsIn_4 hArg0 hArg1 hArg2 hArg3) hstack hmem
    (fun _ hm => vkStepV3Export_nativeSpec hOutNe hDescNe hBufNe hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost
  obtain ⟨m1, mE, huE, hdjE, ⟨hRng, h1, h5, h6⟩, hmE⟩ := sep_iff.mp h12
  have hLift : ∀ {P : Mem 64 → Prop}, P m1 →
      (P ⋆ arm64BenchAbi.exitFrame s 2048 ⋆ R_caller) st'.data.dmem := fun hP =>
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hP, hmE⟩, hmR⟩
  have hSub1 : (Eq m1 ⋆ (arm64BenchAbi.exitFrame s 2048 ⋆ R_caller)) st'.data.dmem :=
    sep_cast (hLift (P := Eq m1) rfl) (sep_assoc _ _ _)
  have h6' : (st'.data.regs.getXReg .X0).toBitVec = 6#64 →
      capBv.toNat ≤ stepV3MaxCap ∧
      (¬ StepV3SceneValid sc ∨ ¬ StepV3ScenePtrsOk descPtr sc st'.data.dmem) ∧
      (st'.data.dmem =⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
          StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
        arm64BenchAbi.exitFrame s 2048 ⋆ R_caller) := by
    intro hEq6
    obtain ⟨hCap, hDisj, hM6⟩ := h6 hEq6
    refine ⟨hCap, ?_, hLift hM6⟩
    rcases hDisj with hNV | hNL
    · exact Or.inl hNV
    · refine Or.inr fun hPtrs => hNL ?_
      have hM6Re : (StepV3SceneAt descPtr sc ⋆
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R_scene)) m1 := by
        have hEq : (((region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64) ⋆
            StepV3SceneAt descPtr sc) ⋆ R_scene) =
            (StepV3SceneAt descPtr sc ⋆
              ((region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64) ⋆ R_scene)) := by
          rw [sep_comm (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64), sep_assoc]
        exact sep_cast hM6 hEq
      obtain ⟨mSc, mRest, huS, hdjS, hAtSc, hRestSc⟩ := sep_iff.mp hM6Re
      have hSubSc : (Eq mSc ⋆ (Eq mRest ⋆
          (arm64BenchAbi.exitFrame s 2048 ⋆ R_caller))) st'.data.dmem := by
        have h1' : ((Eq mSc ⋆ Eq mRest) ⋆
            (arm64BenchAbi.exitFrame s 2048 ⋆ R_caller)) st'.data.dmem :=
          sep_mono (fun _ heq => heq ▸ sep_iff.mpr ⟨mSc, mRest, huS, hdjS, rfl, rfl⟩) hSub1
        exact sep_cast h1' (sep_assoc _ _ _)
      exact sep_iff.mpr ⟨mSc, mRest, huS, hdjS,
        vk_stepV3_liveAt_of_ptrsOk_super hSubSc hAtSc hPtrs, hRestSc⟩
  refine ⟨hRng, fun hOk => ?_, fun hEq5 => let ⟨hBad, hM5⟩ := h5 hEq5; ⟨hBad, hLift hM5⟩,
    h6', fun hPtrs => brep_stepv3_export_complete hRng
      (fun h => let ⟨hV, hC, hL, _⟩ := h1 h; ⟨hV, hC, hL⟩)
      (fun h => (h5 h).1)
      (fun h => let ⟨hC, hD, _⟩ := h6' h; ⟨hC, hD.resolve_right (fun hnp => hnp hPtrs)⟩)⟩
  obtain ⟨hV, hCap, hLen, hM1⟩ := h1 hOk
  have hS := brep_stepv3_export_soundness hV
  exact ⟨hV, hCap, hLen, hLift hM1,
    ⟨hS.1.1, hS.1.2.1, hS.1.2.2.2.2⟩, hS.2.2.2.1.1, fun f hf =>
      ⟨(hS.2.2.2.2.2.2.2.2.1 f hf).2.2.1, (hS.2.2.2.2.2.2.2.2.1 f hf).2.2.2⟩⟩

/-- **Flagship AAPCS64 Arm64 CSG Point-in-Solid `ByteSteps` Soundness (`brepVkAbImg.image`).** -/
theorem vkAb_arm64_classify_csg_sound_set3
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {solPtr ptPtr scrPtr scrCap outPtr : BitVec 64}
    {sol : VkabSolidDescModel} {pt : VkabPt3Model} {P R_csg R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAbImg.image.text.size < 2 ^ 64)
    (hent : brepVkAbImg.image.entry? "brep_vkab_classify_point_csg" = some off)
    (hra : RaOutsideImage baseAddr brepVkAbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = solPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = ptPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = scrPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = scrCap)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hSolNe : solPtr ≠ 0#64) (hPtNe : ptPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64)
    (hOutNe : outPtr ≠ 0#64)
    (hP : ∀ m, P m → VkabSolidDescRoAt solPtr sol m ∧ VkabPt3RoAt ptPtr pt m ∧
      (sol.nodes.length ≤ scrCap.toNat →
        (VkabWord64Slots scrPtr sol.nodes.length ⋆ VkabWord64Slots outPtr 1 ⋆ R_csg) m))
    (hRRo : ∀ mR, R_csg mR → VkabSolidDescRoAt solPtr sol mR ∧ VkabPt3RoAt ptPtr pt mR)
    (hmem : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkAbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) (hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64) :
    let p : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
    let cls := vkabClassifyPointCsg sol pt
    VkabSolidDescValid sol ∧
    (st'.data.dmem =⋆
      (VkabWord64Slots scrPtr sol.nodes.length ⋆
        cell64 outPtr (BitVec.ofNat 64 cls) ⋆ R_csg) ⋆
      arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
    (cls = vkabClassInside → vkabSolidSet3 sol p) ∧
    (cls = vkabClassOutside → ¬ vkabSolidSet3 sol p) := by
  have hmemFn : (⟨"brep_vkab_classify_point_csg", nativeSig vkAbClassifyCsgNativeArgs, [i64],
      brep_vkab_classify_point_csg.body⟩ : Fn) ∈ brepVKernelAnalyticBoolUnit.mod.fns := by
    change brep_vkab_classify_point_csg ∈ brepVKernelAnalyticBoolMod.fns
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  have hev := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelAnalyticBoolUnit brepVkAbArm64Cert
    (maxB := 4096) (by decide)
    brepVkAbArm64Cert.bound_le_max brepVKernelAnalyticBoolMod_checkAcyclic brepVkAbImg_ok.size_lt
    (fun b hb => by
      obtain ⟨hc, hL⟩ := brepVkAbImg.hosts b hb
      exact ⟨ImageCheck.imageHostOf brepVkAbImg.core b, hc, hL, brepVkAb_noLitAddr b hb⟩)
    hmemFn halign hfit hent hra (arm64BenchAbi.argsIn_5 hArg0 hArg1 hArg2 hArg3 hArg4) hstack hmem
    (fun _ hm =>
      let ⟨hS, hPt, hSl⟩ := hP _ hm
      vkAbClassifyCsg_nativeSpec hSolNe hPtNe hScrNe hOutNe hS hPt hRRo hSl)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost
  obtain ⟨m1, mE, huE, hdjE, ⟨_, _, hSound⟩, hmE⟩ := sep_iff.mp h12
  obtain ⟨hSolV, _, _, _, _, hM1⟩ := hSound hOk
  have hSet := vkab_classify_point_csg_sound hSolV pt
  exact ⟨hSolV,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hM1, hmE⟩, hmR⟩,
    hSet.1, hSet.2.1⟩

/-- **Flagship SHARED-WITNESS AAPCS64 Arm64 Machine-Code Composition (`V4a → V4b`):**
Threads ONE concrete `VkabShellModel sh` across observed Arm-XML `ByteSteps` runs of
`brep_vkab_pack_step_v3_desc` on `brepVkAbImg.image` and `brep_stepv3_export` on
`brepStepV3Img.image` via `vkab_packed_desc_implies_stepV3SceneLiveAt`! -/
theorem vkAb_arm64_pack_then_stepv3_sound
    {baseAb baseV3 ra0 ra1 : Int64} {offPack offExp : Nat}
    {s0 s1 : _root_.MachineData} {st1 st2 : _root_.MachineState}
    {hdrPtr bufsPtr sbPtr stepFlags descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sh : VkabShellModel} {srcCaps dstCaps : VkabShellCaps}
    {P0 R_ro R_caller0 R_caller1 : Mem 64 → Prop}
    (halignAb : baseAb.toUInt64.toNat % 4 = 0)
    (hfitAb : baseAb.toUInt64.toNat + brepVkAbImg.image.text.size < 2 ^ 64)
    (hentPack : brepVkAbImg.image.entry? "brep_vkab_pack_step_v3_desc" = some offPack)
    (hra0 : RaOutsideImage baseAb brepVkAbImg.image.text.size ra0)
    (hPArg0 : (s0.regs.getXReg .X0).toBitVec = hdrPtr)
    (hPArg1 : (s0.regs.getXReg .X1).toBitVec = bufsPtr)
    (hPArg2 : (s0.regs.getXReg .X2).toBitVec = sbPtr)
    (hPArg3 : (s0.regs.getXReg .X3).toBitVec = stepFlags)
    (hPArg4 : (s0.regs.getXReg .X4).toBitVec = descPtr)
    (hstack0 : arm64BenchAbi.stackPre s0 ra0)
    (hhNe : hdrPtr ≠ 0#64) (hbNe : bufsPtr ≠ 0#64) (hsbNe : sbPtr ≠ 0#64)
    (hdNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64) (hOutNe : outLenPtr ≠ 0#64)
    (hVertId : ∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).geomVertId = i)
    (hP0 : ∀ m, P0 m → VkabShellHdrRoAt hdrPtr sh.hdr m ∧
      VkabShellBufsRoAt bufsPtr sh srcCaps m ∧
      VkabStepV3TargetRegion sbPtr descPtr sh.hdr dstCaps
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) m)
    (hRRo : ∀ mR, (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) mR →
      VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR)
    (hmem0 : s0.dmem =⋆ P0 ⋆ arm64BenchAbi.entryFrame s0 ra0 4096 ⋆ R_caller0)
    (hsteps1 : ByteSteps brepVkAbImg.image baseAb ⟨s0, baseAb + Int64.ofNat offPack⟩ st1)
    (hpc1 : st1.pc = ra0) (hOk1 : (st1.data.regs.getXReg .X0).toBitVec = 1#64)
    (halignV3 : baseV3.toUInt64.toNat % 4 = 0)
    (hfitV3 : baseV3.toUInt64.toNat + brepStepV3Img.image.text.size < 2 ^ 64)
    (hentExp : brepStepV3Img.image.entry? "brep_stepv3_export" = some offExp)
    (hra1 : RaOutsideImage baseV3 brepStepV3Img.image.text.size ra1)
    (hEArg0 : (s1.regs.getXReg .X0).toBitVec = descPtr)
    (hEArg1 : (s1.regs.getXReg .X1).toBitVec = bufPtr)
    (hEArg2 : (s1.regs.getXReg .X2).toBitVec = capBv)
    (hEArg3 : (s1.regs.getXReg .X3).toBitVec = outLenPtr)
    (hstack1 : arm64BenchAbi.stackPre s1 ra1)
    (hChainHeap : ∀ Q : Mem 64 → Prop,
      (st1.data.dmem =⋆ Q ⋆ arm64BenchAbi.exitFrame s0 4096 ⋆ R_caller0) →
      (s1.dmem =⋆ Q ⋆ arm64BenchAbi.entryFrame s1 ra1 2048 ⋆ R_caller1))
    (hsteps2 : ByteSteps brepStepV3Img.image baseV3 ⟨s1, baseV3 + Int64.ofNat offExp⟩ st2)
    (hpc2 : st2.pc = ra1) (hOk2 : (st2.data.regs.getXReg .X0).toBitVec = 1#64) :
    let sc := vkabShellToStepV3Scene sh stepFlags.toNat
    VkabShellWatertight sh ∧ VkabShellConesOk sh stepFlags.toNat ∧ StepV3SceneValid sc ∧
    (st2.data.dmem =⋆
      (bytes bufPtr (stepV3ExportBytes sc) ⋆
        region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
          (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
      arm64BenchAbi.exitFrame s1 2048 ⋆ R_caller1) ∧
    StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) := by
  have hmemPack : (⟨"brep_vkab_pack_step_v3_desc", nativeSig vkAbPackStepV3DescNativeArgs, [i64],
      brep_vkab_pack_step_v3_desc.body⟩ : Fn) ∈ brepVKernelAnalyticBoolUnit.mod.fns := by
    change brep_vkab_pack_step_v3_desc ∈ brepVKernelAnalyticBoolMod.fns
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  have hev1 := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelAnalyticBoolUnit brepVkAbArm64Cert
    (maxB := 4096) (by decide)
    brepVkAbArm64Cert.bound_le_max brepVKernelAnalyticBoolMod_checkAcyclic brepVkAbImg_ok.size_lt
    (fun b hb => by
      obtain ⟨hc, hL⟩ := brepVkAbImg.hosts b hb
      exact ⟨ImageCheck.imageHostOf brepVkAbImg.core b, hc, hL, brepVkAb_noLitAddr b hb⟩)
    hmemPack halignAb hfitAb hentPack hra0
    (arm64BenchAbi.argsIn_5 hPArg0 hPArg1 hPArg2 hPArg3 hPArg4) hstack0 hmem0
    (fun _ hm =>
      let ⟨hH, hB, hT⟩ := hP0 _ hm
      vkAbPackStepV3Desc_nativeSpec hhNe hbNe hsbNe hdNe hH hB hRRo hT)
  have hPost1 := byte_eventually_sound_at_ra hra0
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev1) hsteps1 hpc1
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost1
  obtain ⟨m1, mE, huE, hdjE, ⟨_, hIff1, hSc1⟩, hmE⟩ := sep_iff.mp h12
  obtain ⟨hFl3, hWt, _, _, hCones⟩ := hIff1.mp hOk1
  have hPacked : (VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro)) m1 := hSc1 hOk1
  have hSt1Mem : st1.data.dmem =⋆
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
        StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆ R_ro) ⋆
      arm64BenchAbi.exitFrame s0 4096 ⋆ R_caller0 := by
    have hAt : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
        StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆ R_ro) m1 := by
      have hL : (StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro)) m1 :=
        sep_mono (fun _ h => (vkab_packed_desc_implies_stepV3SceneLiveAt hWt hFl3 hVertId h).1)
          hPacked
      have hEq : (StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆
          ((region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen) ⋆ R_ro)) =
          (((region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen) ⋆
            StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat)) ⋆ R_ro) := by
        rw [← sep_assoc, sep_comm (StepV3SceneAt _ _)]
      exact sep_cast hL hEq
    exact sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hAt, hmE⟩, hmR⟩
  have hS1Mem := hChainHeap _ hSt1Mem
  obtain ⟨_, hExp1, _, _, _⟩ := vkStepV3_arm64_export_sound_and_complete halignV3 hfitV3
    hentExp hra1 hEArg0 hEArg1 hEArg2 hEArg3 hstack1 hOutNe hdNe hBufNe hS1Mem hsteps2 hpc2
  obtain ⟨hV, _, _, hM2, _, hWr5, _⟩ := hExp1 hOk2
  exact ⟨hWt, hCones, hV, hM2, hWr5⟩

/-- **Flagship AAPCS64 Arm64 Polyhedral Kernel `ByteSteps` Soundness (`brepVKernelPolyImg`).** -/
theorem vkPoly_arm64_shell_wf_and_vol6_sound
    {baseAddr raW raV : Int64} {offW offV : Nat}
    {sW sV : _root_.MachineData} {stW stV : _root_.MachineState}
    {hdrPtr bufsPtr outPtr : BitVec 64} {sh : VkPolyShellModel} {caps : VkPolyCaps}
    {PW RV R_callerW R_callerV : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVKernelPolyImg.image.text.size < 2 ^ 64)
    (hentW : brepVKernelPolyImg.image.entry? "brep_vk_check_shell_wf" = some offW)
    (hentV : brepVKernelPolyImg.image.entry? "brep_vk_shell_signed_vol6" = some offV)
    (hraW : RaOutsideImage baseAddr brepVKernelPolyImg.image.text.size raW)
    (hraV : RaOutsideImage baseAddr brepVKernelPolyImg.image.text.size raV)
    (hW0 : (sW.regs.getXReg .X0).toBitVec = hdrPtr)
    (hW1 : (sW.regs.getXReg .X1).toBitVec = bufsPtr)
    (hstackW : arm64BenchAbi.stackPre sW raW)
    (hPW : ∀ m, PW m → VkPolyShellRoAt hdrPtr bufsPtr sh caps m)
    (hmemW : sW.dmem =⋆ PW ⋆ arm64BenchAbi.entryFrame sW raW 4096 ⋆ R_callerW)
    (hstepsW : ByteSteps brepVKernelPolyImg.image baseAddr ⟨sW, baseAddr + Int64.ofNat offW⟩ stW)
    (hpcW : stW.pc = raW) (hOkW : (stW.data.regs.getXReg .X0).toBitVec = 1#64)
    (hV0 : (sV.regs.getXReg .X0).toBitVec = hdrPtr)
    (hV1 : (sV.regs.getXReg .X1).toBitVec = bufsPtr)
    (hV2 : (sV.regs.getXReg .X2).toBitVec = outPtr)
    (hstackV : arm64BenchAbi.stackPre sV raV)
    (hPlanar : VkPolyPlanarGridShellWf sh)
    (hRV : ∀ mR, RV mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR)
    (hmemV : sV.dmem =⋆ (VkPolyWordsBuf outPtr 2 ⋆ RV) ⋆
      arm64BenchAbi.entryFrame sV raV 4096 ⋆ R_callerV)
    (hstepsV : ByteSteps brepVKernelPolyImg.image baseAddr ⟨sV, baseAddr + Int64.ofNat offV⟩ stV)
    (hpcV : stV.pc = raV) :
    VkPolyShellWf sh ∧ (stV.data.regs.getXReg .X0).toBitVec = 1#64 ∧
    ∃ v6 : VkPolyI128Model, v6.val = vkPolyShellSignedVol6 sh ∧
      (stV.data.dmem =⋆ (VkPolyI128At outPtr v6 ⋆ RV) ⋆
        arm64BenchAbi.exitFrame sV 4096 ⋆ R_callerV) := by
  have hmemFnW : (⟨"brep_vk_check_shell_wf", nativeSig vkPolyCheckShellWfNativeArgs, [i64],
      brep_vk_check_shell_wf.body⟩ : Fn) ∈ brepVKernelPolyUnit.mod.fns := by
    change brep_vk_check_shell_wf ∈ brepVKernelPolyMod.fns
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  have hmemFnV : (⟨"brep_vk_shell_signed_vol6", nativeSig vkPolyShellSignedVol6NativeArgs, [i64],
      brep_vk_shell_signed_vol6.body⟩ : Fn) ∈ brepVKernelPolyUnit.mod.fns := by
    change brep_vk_shell_signed_vol6 ∈ brepVKernelPolyMod.fns
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  have hHostPoly : ∀ (b : Int64),
      b.toUInt64.toNat + brepVKernelPolyImg.image.text.size < 2 ^ 64 →
      ∃ h : _root_.Host, brepVKernelPolyArm64Cert.code.IsInfixAt h.prog 0 ∧
        Arm64V2CodeLoaded ArmXmlKrakenDecodeRel brepVKernelPolyImg.image b h ∧
        noLitAddrProg h.prog = true := fun b hb => by
    obtain ⟨hc, hL⟩ := brepVKernelPolyImg.hosts b hb
    exact ⟨ImageCheck.imageHostOf brepVKernelPolyImg.core b, hc, hL,
      brepVKernelPoly_noLitAddr b hb⟩
  have hevW := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelPolyUnit brepVKernelPolyArm64Cert
    (maxB := 4096) (by decide) brepVKernelPolyArm64Cert.bound_le_max brepVKernelPolyMod_checkAcyclic
    brepVKernelPolyImg_ok.size_lt hHostPoly hmemFnW halign hfit hentW hraW
    (arm64BenchAbi.argsIn_2 hW0 hW1) hstackW hmemW
    (fun _ hm =>
      let ⟨body, hbm, hwp⟩ :=
        vkPolyCheckShellWf_nativeSpec (X := fun _ _ _ _ => False) (hPW _ hm)
      ⟨body, hbm, wp_mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) _ _ hwp⟩)
  have hPostW := byte_eventually_sound_at_ra hraW
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hevW) hstepsW hpcW
  obtain ⟨_, _, _, _, h12W, _⟩ := sep_iff.mp hPostW
  obtain ⟨_, _, _, _, ⟨_, hIffW⟩, _⟩ := sep_iff.mp h12W
  have hWf : VkPolyShellWf sh := (hIffW.mp hOkW).1
  have hevV := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelPolyUnit brepVKernelPolyArm64Cert
    (maxB := 4096) (by decide) brepVKernelPolyArm64Cert.bound_le_max brepVKernelPolyMod_checkAcyclic
    brepVKernelPolyImg_ok.size_lt hHostPoly hmemFnV halign hfit hentV hraV
    (arm64BenchAbi.argsIn_3 hV0 hV1 hV2) hstackV hmemV
    (fun _ hm => vkPolyShellSignedVol6_nativeSpec hPlanar hm hRV)
  have hPostV := byte_eventually_sound_at_ra hraV
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hevV) hstepsV hpcV
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPostV
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, v6, hV6At, hV6Eq⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨hWf, hRc1, v6, hV6Eq,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hV6At, hmE⟩, hmR⟩⟩

/-- **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witness (`brepVkAbImg.image`).** -/
theorem vkAb_arm64_classify_csg_inside_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkAbImg.image.entry? "brep_vkab_classify_point_csg" = some off ∧
      off < brepVkAbImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkAbImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      loadVal st'.data.dmem i64 (0x20000#64 + 264#64) = some 1#64 ∧
      vkabSolidSet3 witVkAbSol
        (CReal.ofRat (witVkAbPt.x : Rat), CReal.ofRat (witVkAbPt.y : Rat),
         CReal.ofRat (witVkAbPt.z : Rat)) := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkAbImg_ok.entry_ok "brep_vkab_classify_point_csg" (by decide)
  have hfit := arm64_vk_fit0 brepVkAbImg_ok.size_lt
  have hra := arm64_vk_ra_outside brepVkAbImg.image.text.size
  have hplen : (witVkAbPayload 0x20000#64).length ≤ maxNativeArenaBytes := by
    rw [witVkAbPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, ha4, _, hm4096⟩ :=
    arm64_exists_init_4096 (witVkAbPayload 0x20000#64) hplen
      0x20000#64 (0x20000#64 + 224#64) (0x20000#64 + 256#64) 1#64 (0x20000#64 + 264#64) 0#64
  have hmemFn : (⟨"brep_vkab_classify_point_csg", nativeSig vkAbClassifyCsgNativeArgs, [i64],
      brep_vkab_classify_point_csg.body⟩ : Fn) ∈ brepVKernelAnalyticBoolUnit.mod.fns := by
    change brep_vkab_classify_point_csg ∈ brepVKernelAnalyticBoolMod.fns
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  have hev := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelAnalyticBoolUnit brepVkAbArm64Cert
    (maxB := 4096) (by decide)
    brepVkAbArm64Cert.bound_le_max brepVKernelAnalyticBoolMod_checkAcyclic brepVkAbImg_ok.size_lt
    (fun b hb => by
      obtain ⟨hc, hL⟩ := brepVkAbImg.hosts b hb
      exact ⟨ImageCheck.imageHostOf brepVkAbImg.core b, hc, hL, brepVkAb_noLitAddr b hb⟩)
    hmemFn (by decide) hfit hent hra (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hm4096
    (fun m hm => hm ▸ witVkAbClassifyCsg_nativeSpec_ok 0x20000#64 (Or.inr rfl))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hLd1, hSet⟩, hmE⟩ := sep_iff.mp h12
  have hLd12 : loadVal m12 i64 (0x20000#64 + 264#64) = some 1#64 :=
    loadVal_frame (sep_iff.mpr ⟨m1, mE, huE, hdjE, rfl, hmE⟩ : (Eq m1 ⋆ _) m12) hLd1
  have hLdFull : loadVal st'.data.dmem i64 (0x20000#64 + 264#64) = some 1#64 :=
    loadVal_frame (sep_iff.mpr ⟨m12, mR, huR, hdjR, rfl, hmR⟩ : (Eq m12 ⋆ _) st'.data.dmem) hLd12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hLdFull, hSet⟩

/-! ## 3b. Gap-4a Verified Host-Glue `ByteSteps` Soundness & Grand 3-Binary Composition -/

/-- **Gap-4a Convex Containment AAPCS64 Arm64 `ByteSteps` Soundness (`brepVkCad3dImg.image`):**
Observed Arm-XML `ByteSteps` run of `brep_vkcad3d_check_convex_containment` returning
`X0 = 1#64` certifies exact `CReal³` topological `Interior` containment `b ⊂ int(a)` across all
15 primitive pairs `(a ∈ {BOX, CYL, SPHERE}, b ∈ {BOX, CYL, CONE, SPHERE, TORUS})`! -/
theorem vkCad3d_arm64_check_convex_containment_sound_set3
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {aPtr bPtr epsBv : BitVec 64} {a b : VkCad3dPrimDescModel} {P R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_check_convex_containment" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = aPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = bPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = epsBv)
    (hstack : arm64BenchAbi.stackPre s ra) (haNe : aPtr ≠ 0#64) (hbNe : bPtr ≠ 0#64)
    (hP : ∀ m, P m → VkCad3dPrimDescRoAt aPtr a m ∧ VkCad3dPrimDescRoAt bPtr b m)
    (haOrtho : a.kind = vkCad3dPrimSphere → vkCad3dPrimFrameOrtho a)
    (hbOrtho : b.kind ≠ vkCad3dPrimBox → vkCad3dPrimFrameOrtho b)
    (hmem : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) (hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64) :
    VkCad3dConvexContained a b epsBv.toInt ∧
    ∀ p : Pt3, vkabSolidSet3 (vkCad3dPrimToSolidDesc b) p →
      Interior (vkabSolidSet3 (vkCad3dPrimToSolidDesc a)) p := by
  have hmemFn : (⟨"brep_vkcad3d_check_convex_containment",
      nativeSig vkCad3dCheckConvexContainmentNativeArgs, [i64],
      brep_vkcad3d_check_convex_containment.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_check_convex_containment ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelCad3DUnit brepVkCad3dArm64Cert
    (maxB := 4096) (by decide) brepVkCad3dArm64Cert.bound_le_max brepVKernelCad3DMod_checkAcyclic
    brepVkCad3dImg_ok.size_lt
    (fun b' hb' => by
      obtain ⟨hc, hL⟩ := brepVkCad3dImg.hosts b' hb'
      exact ⟨ImageCheck.imageHostOf brepVkCad3dImg.core b', hc, hL,
        brepVkCad3d_noLitAddr b' hb'⟩)
    hmemFn halign hfit hent hra (arm64BenchAbi.argsIn_3 hArg0 hArg1 hArg2) hstack hmem
    (fun _ hm =>
      let ⟨hA, hB⟩ := hP _ hm
      let ⟨body, hbm, hwp⟩ :=
        vkCad3dCheckConvexContainment_nativeSpec (epsBv := epsBv) (X := fun _ _ _ _ => False)
          haNe hbNe hA hB
      ⟨body, hbm, wp_mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) _ _ hwp⟩)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hPost
  obtain ⟨_, _, _, _, ⟨_, hIff⟩, _⟩ := sep_iff.mp h12
  have hCont := hIff.mp hOk
  exact ⟨hCont, vkCad3d_check_convex_containment_sound hCont haOrtho hbOrtho⟩

/-- **Gap-4a 2D Loop Simplicity AAPCS64 Arm64 `ByteSteps` Soundness (`brepVkCad3dImg.image`):**
Observed Arm-XML `ByteSteps` run of `brep_vkcad3d_check_2d_loop_simple` returning `X0 = 1#64`
certifies `VkCad3dLoops2DSimple`, closed non-degenerate loops, AND exact `CReal²` pairwise
disjointness between every non-adjacent line/arc/circle segment pair! -/
theorem vkCad3d_arm64_check_2d_loop_simple_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {lpPtr nLpBv sgPtr nSgBv reqPosBv : BitVec 64}
    {loops : List VkCad3dLoop2DModel} {segs : List VkCad3dSeg2DModel}
    {P R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_check_2d_loop_simple" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = lpPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = nLpBv)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = sgPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = nSgBv)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = reqPosBv)
    (hstack : arm64BenchAbi.stackPre s ra) (hlNe : lpPtr ≠ 0#64) (hsNe : sgPtr ≠ 0#64)
    (hNLp : nLpBv.toNat = loops.length) (hNSg : nSgBv.toNat = segs.length)
    (hLLt : loops.length < 2 ^ 58) (hSLt : segs.length < 2 ^ 56)
    (hP : ∀ m, P m →
      (∀ (l : Nat) (hl : l < loops.length),
        VkCad3dLoop2DRoAt (lpPtr + BitVec.ofNat 64 (32 * l)) (loops[l]'hl) m) ∧
      (∀ (i : Nat) (hi : i < segs.length),
        sgPtr + BitVec.ofNat 64 (80 * i) ≠ 0#64 ∧
        VkCad3dSeg2DRoAt (sgPtr + BitVec.ofNat 64 (80 * i)) (segs[i]'hi) m))
    (hmem : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) (hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64) :
    VkCad3dLoops2DSimple loops segs reqPosBv.toNat ∧
    ∀ (i j : Nat) (hi : i < segs.length) (hj : j < segs.length), i < j →
      let sa := segs[i]'hi; let sb := segs[j]'hj
      let lp := loops.getD sa.loopId default
      let adj := sa.loopId = sb.loopId ∧ 2 ≤ lp.segCount ∧
        (i - lp.segStart + 1 = j - lp.segStart ∨
         (i = lp.segStart ∧ j - lp.segStart + 1 = lp.segCount))
      ¬ adj → ∀ p : CReal × CReal, ¬ (vkCad3dSeg2dSet2 sa p ∧ vkCad3dSeg2dSet2 sb p) := by
  have hmemFn : (⟨"brep_vkcad3d_check_2d_loop_simple",
      nativeSig vkCad3dCheck2dLoopSimpleNativeArgs, [i64],
      brep_vkcad3d_check_2d_loop_simple.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_check_2d_loop_simple ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelCad3DUnit brepVkCad3dArm64Cert
    (maxB := 4096) (by decide) brepVkCad3dArm64Cert.bound_le_max brepVKernelCad3DMod_checkAcyclic
    brepVkCad3dImg_ok.size_lt
    (fun b' hb' => by
      obtain ⟨hc, hL⟩ := brepVkCad3dImg.hosts b' hb'
      exact ⟨ImageCheck.imageHostOf brepVkCad3dImg.core b', hc, hL,
        brepVkCad3d_noLitAddr b' hb'⟩)
    hmemFn halign hfit hent hra (arm64BenchAbi.argsIn_5 hArg0 hArg1 hArg2 hArg3 hArg4) hstack hmem
    (fun _ hm =>
      let ⟨hL, hS⟩ := hP _ hm
      let ⟨body, hbm, hwp⟩ :=
        vkCad3dCheck2dLoopSimple_nativeSpec (reqPosBv := reqPosBv) (X := fun _ _ _ _ => False)
          hlNe hsNe hNLp hNSg hLLt hSLt hL hS
      ⟨body, hbm, wp_mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) _ _ hwp⟩)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hPost
  obtain ⟨_, _, _, _, ⟨_, hIff⟩, _⟩ := sep_iff.mp h12
  have hSimp := hIff.mp hOk
  exact ⟨hSimp, (vkCad3d_check_2d_loop_simple_sound hSimp).2⟩

/-- **Gap-4a Poly-to-PBT Promoter AAPCS64 Arm64 `ByteSteps` Soundness (`brepVkCad3dImg.image`):**
Observed Arm-XML `ByteSteps` run of `brep_vkcad3d_promote_poly_to_pbt` returning `X0 = 1#64`
writes exact `VkCad3dPromoteRes` into `st'.data.dmem` preserving every BSP node & `(a,b,c,d)`
splitting plane value, and (for any index-closed BSP DAG) proves exact `BspTree` & Requicha
`Set3` solid equivalence `(pbtFlatToBspTree ...).toSet3 ↔ (flatToBspTree ...).toSet3`! -/
theorem vkCad3d_arm64_promote_poly_to_pbt_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {inpPtr outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr plPtr pndPtr ppPtr :
      BitVec 64}
    {hdr : VkCad3dPolyHdrModel} {verts : List VkCad3dPolyVertModel}
    {surfs : List VkCad3dPolySurfModel} {faces : List VkCad3dPolyFaceModel}
    {loops : List VkCad3dPolyLoopModel} {hes : List VkCad3dPolyHeModel}
    {bspNodes : List VkCad3dBspNodeModel} {vCap sCap fCap lCap hCap solidId : Nat}
    {initLimbs : List Nat} {limCap : Nat} {initVerts : List VkCad3dPbtHomPtModel}
    {pvCap eCap : Nat} {initPlanes : List VkCad3dPbtPlaneModel}
    {plCap pnCap ppCap initNp padC padO : Nat} {R_pbt R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_promote_poly_to_pbt" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = inpPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra) (hiNe : inpPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64)
    (hIn : ∀ m1 P, (P ⋆ R_pbt) m1 →
      VkCad3dPromoteInRoAt inpPtr hdr verts surfs faces loops hes bspNodes
        vCap sCap fCap lCap hCap solidId m1)
    (hmem : s.dmem =⋆
      (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
         plPtr pndPtr ppPtr initLimbs limCap initVerts pvCap eCap initPlanes plCap [] pnCap
         [] ppCap initNp padC padO ⋆ R_pbt) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) (hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64) :
    ∃ res : VkCad3dPromoteRes,
      vkCad3dPromotePolyToPbt verts surfs faces loops hes bspNodes solidId
        initLimbs initVerts initPlanes = some res ∧
      (st'.data.dmem =⋆
        (VkCad3dPromoteOutStateAt outPtr ctxPtr arPtr limbsPtr tmpPtr vPtr evalPtr ptmpPtr
           plPtr pndPtr ppPtr res.limbs limCap res.verts pvCap eCap res.planes plCap
           res.pbtNodes pnCap res.pbtPolys ppCap res.pbtPolys.length padC padO ⋆ R_pbt) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      res.pbtNodes.length = bspNodes.length ∧
      ((∀ (i : Nat) (hi : i < bspNodes.length), (bspNodes[i]'hi).isLeaf = 0 →
          (bspNodes[i]'hi).childNeg < bspNodes.length ∧
          (bspNodes[i]'hi).childPos < bspNodes.length) →
        pbtFlatToBspTree (res.pbtNodes.map vkCad3dPbtNodeToPbt)
          (res.planes.map (vkCad3dPbtPlaneToHom3 res.limbs)) 0 =
          flatToBspTree (bspNodes.map vkCad3dBspToBsp3D) 0 ∧
        SetEq3
          (pbtFlatToBspTree (res.pbtNodes.map vkCad3dPbtNodeToPbt)
            (res.planes.map (vkCad3dPbtPlaneToHom3 res.limbs)) 0).toSet3
          (flatToBspTree (bspNodes.map vkCad3dBspToBsp3D) 0).toSet3) := by
  have hI64 : ∀ nd ∈ bspNodes, vkCad3dInI64 nd.a ∧ vkCad3dInI64 nd.b ∧
      vkCad3dInI64 nd.c ∧ vkCad3dInI64 nd.d := by
    obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hmem
    obtain ⟨m0, _, _, _, hm0, _⟩ := sep_iff.mp h12
    have hRo := hIn m0 _ hm0
    rcases hRo with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hBsp⟩
    intro nd hnd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnd
    have h := hBsp i hi
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hmemFn : (⟨"brep_vkcad3d_promote_poly_to_pbt",
      nativeSig vkCad3dPromotePolyToPbtNativeArgs, [i64],
      brep_vkcad3d_promote_poly_to_pbt.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_promote_poly_to_pbt ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelCad3DUnit brepVkCad3dArm64Cert
    (maxB := 4096) (by decide) brepVkCad3dArm64Cert.bound_le_max brepVKernelCad3DMod_checkAcyclic
    brepVkCad3dImg_ok.size_lt
    (fun b' hb' => by
      obtain ⟨hc, hL⟩ := brepVkCad3dImg.hosts b' hb'
      exact ⟨ImageCheck.imageHostOf brepVkCad3dImg.core b', hc, hL,
        brepVkCad3d_noLitAddr b' hb'⟩)
    hmemFn halign hfit hent hra (arm64BenchAbi.argsIn_2 hArg0 hArg1) hstack hmem
    (fun _ hm => vkCad3dPromotePolyToPbt_nativeSpec hiNe hoNe hm hIn)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost
  obtain ⟨m1, mE, huE, hdjE, ⟨_, hSound⟩, hmE⟩ := sep_iff.mp h12
  obtain ⟨hPos, res, hMRes, hOutM⟩ := hSound hOk
  obtain ⟨hLen, _, hSet3⟩ := vkCad3d_promote_poly_to_pbt_set3_eq hI64 hMRes
  exact ⟨res, hMRes,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOutM, hmE⟩, hmR⟩,
    hLen, fun hClosed => hSet3 hClosed hPos⟩

/-- **GRAND SINGLE-WITNESS THREE-BINARY CLOSED AAPCS64 Arm64 MACHINE-CODE THEOREM
(`vkGrand_arm64_cad3d_bool_stepv3_sound`):**
Threads ONE shared concrete analytic solid pair `(solA, solB)`, operation `op ≤ 2`, and coupled
output shell `sh` across THREE observed host-free Arm-XML `ByteSteps` executions:
1. `brep_vkcad3d_build_and_regularize` on `brepVkCad3dImg.image` (`X0 = 1#64`),
2. `brep_vkab_pack_step_v3_desc` on `brepVkAbImg.image` (`X0 = 1#64`),
3. `brep_stepv3_export` on `brepStepV3Img.image` (`X0 = 1#64`),
certifying:
* concrete output buffers in `st1.data.dmem` (`VkCad3dRegOutHdrAt L.roPtr`,
  `VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces`, and
  `VkCad3dPinchTwinArrayAt L.twPtr (atotalDecomposeAllPinches res.cells3 branches sectors)`),
* exact `SetEq3` with `RegOp (atotalOpOfNat op)` (under open-region `VkCad3dFiberGeomWitness` +
  `VkCad3dDelineable`), 2-chain flux conservation, `VkCad3dAllBranchRingsWf`, `2k`-sheet pinch twin
  involution, and `d ≥ 3` vertex-star link-sphere balance (`∂(∂C) = 0`),
* `VkabShellWatertight sh`, `VkabShellConesOk sh`, `VkGrandShellMatchesCadOutput`,
  `StepV3SceneValid sc`, `StepV3Wr5Valid`, ISO-10303-21 framing + `< 2^31` entity IDs + `CReal`
  cone `< cPi / 2` + non-spindle torus (`brep_stepv3_export_soundness`), AND exact
  `stepV3ExportBytes sc` in `st3.data.dmem`!

(Honesty note: mirroring `VKernelTotalSoundness.vkGrand_shared_witness_cad3d_to_stepv3_sound`,
Binary 1 validates, lifts, regularizes, and writes `res.bndFaces` to `L.bfPtr` and pinch twins to
`L.twPtr` in `st1.data.dmem` over caller-supplied fiber/z-stack/topology tables with `SetEq3`
conditional on the open-region `VkCad3dFiberGeomWitness` and `VkCad3dDelineable`; across Binary
1 -> 2, `sh` is coupled face-for-face to `res.bndFaces` via `VkGrandShellMatchesCadOutput` with
`P_pack` carried in the framed heap via `hChain12`; across Binary 2 -> 3,
`brep_vkab_pack_step_v3_desc` and `brep_stepv3_export` genuinely thread the live packed
`BrepStepV3Desc` heap at `descPtr` from `st2.data.dmem` directly into `s2.dmem` via `hChain23`.) -/
theorem vkGrand_arm64_cad3d_bool_stepv3_sound
    {baseCad baseAb baseV3 ra0 ra1 ra2 : Int64} {offCad offPack offExp : Nat}
    {s0 s1 s2 : _root_.MachineData} {st1 st2 st3 : _root_.MachineState}
    {L : VkCad3dPipeLayout} {solA solB : VkabSolidDescModel}
    {fibers : List VkCad3dFiber2DInModel} {zStacks : List VkCad3dZStackInModel}
    {exAdjs : List AtotalCadAdjModel} {exSheets : List AtotalSheetModel}
    {branches : List AtotalBranchModel} {sectors : List AtotalJetSectorModel}
    {verts : List AtotalVertStarModel} {incids : List AtotalVertIncidModel} {op : Nat}
    {hdrPtr bufsPtr sbPtr stepFlags descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sh : VkabShellModel} {srcCaps dstCaps : VkabShellCaps}
    {P_pack R_cadRo R_ro R_caller0 R_caller1 R_caller2 : Mem 64 → Prop}
    (hop : op ≤ 2)
    (hSolA : VkCad3dSolidDescValid solA) (hSolB : VkCad3dSolidDescValid solB)
    (hPtrs : VkCad3dPipePtrsOk L fibers zStacks exAdjs exSheets branches sectors verts incids)
    (w : VkCad3dFiberGeomWitness solA solB fibers zStacks)
    (hDelin : ∀ cx, vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets = some cx →
      VkCad3dDelineable solA solB cx (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
    (hSecVal : ∀ i (hi : i < sectors.length), atotalJetValid (sectors[i]'hi))
    (hSecDist : ∀ (b : Nat) (hb : b < branches.length),
      let br := branches[b]'hb
      AtotalJetsDistinct ((sectors.drop br.sectorFirst).take br.sectorDeg))
    (hSortedRings : ∀ cx sectors',
      vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets = some cx →
      atotalSortAllBranchesAux sectors branches = some sectors' →
      VkCad3dAllBranchRingsWf (atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op)
        branches sectors')
    (hMatch : ∀ res : AtotalPipelineResult,
      vkCad3dRunBoolean solA solB fibers zStacks exAdjs exSheets branches sectors op = some res →
      VkGrandShellMatchesCadOutput solA solB res.bndFaces sh)
    (halignCad : baseCad.toUInt64.toNat % 4 = 0)
    (hfitCad : baseCad.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hentCad : brepVkCad3dImg.image.entry? "brep_vkcad3d_build_and_regularize" = some offCad)
    (hra0 : RaOutsideImage baseCad brepVkCad3dImg.image.text.size ra0)
    (hCArg0 : (s0.regs.getXReg .X0).toBitVec = L.ctxPtr)
    (hstack0 : arm64BenchAbi.stackPre s0 ra0)
    (hRoCad : ∀ m1 P, (P ⋆ (P_pack ⋆ R_cadRo)) m1 →
      VkCad3dPipeRoAt L solA solB fibers zStacks exAdjs exSheets
        branches sectors verts incids m1)
    (hmem0 : s0.dmem =⋆
      (VkCad3dPipeMutPre L fibers.length exAdjs.length exSheets.length
         branches.length sectors.length verts.length incids.length op ⋆ (P_pack ⋆ R_cadRo)) ⋆
      arm64BenchAbi.entryFrame s0 ra0 4096 ⋆ R_caller0)
    (hsteps1 : ByteSteps brepVkCad3dImg.image baseCad ⟨s0, baseCad + Int64.ofNat offCad⟩ st1)
    (hpc1 : st1.pc = ra0) (hOk1 : (st1.data.regs.getXReg .X0).toBitVec = 1#64)
    (hChain12 : ∀ Mut' : Mem 64 → Prop,
      (st1.data.dmem =⋆ (Mut' ⋆ (P_pack ⋆ R_cadRo)) ⋆
        arm64BenchAbi.exitFrame s0 4096 ⋆ R_caller0) →
      (s1.dmem =⋆ P_pack ⋆ arm64BenchAbi.entryFrame s1 ra1 4096 ⋆ R_caller1))
    (halignAb : baseAb.toUInt64.toNat % 4 = 0)
    (hfitAb : baseAb.toUInt64.toNat + brepVkAbImg.image.text.size < 2 ^ 64)
    (hentPack : brepVkAbImg.image.entry? "brep_vkab_pack_step_v3_desc" = some offPack)
    (hra1 : RaOutsideImage baseAb brepVkAbImg.image.text.size ra1)
    (hPArg0 : (s1.regs.getXReg .X0).toBitVec = hdrPtr)
    (hPArg1 : (s1.regs.getXReg .X1).toBitVec = bufsPtr)
    (hPArg2 : (s1.regs.getXReg .X2).toBitVec = sbPtr)
    (hPArg3 : (s1.regs.getXReg .X3).toBitVec = stepFlags)
    (hPArg4 : (s1.regs.getXReg .X4).toBitVec = descPtr)
    (hstack1 : arm64BenchAbi.stackPre s1 ra1)
    (hhNe : hdrPtr ≠ 0#64) (hbNe : bufsPtr ≠ 0#64) (hsbNe : sbPtr ≠ 0#64)
    (hdNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64) (hOutNe : outLenPtr ≠ 0#64)
    (hVertId : ∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).geomVertId = i)
    (hPPack : ∀ m, P_pack m → VkabShellHdrRoAt hdrPtr sh.hdr m ∧
      VkabShellBufsRoAt bufsPtr sh srcCaps m ∧
      VkabStepV3TargetRegion sbPtr descPtr sh.hdr dstCaps
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) m)
    (hRRo : ∀ mR, (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) mR →
      VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR)
    (hsteps2 : ByteSteps brepVkAbImg.image baseAb ⟨s1, baseAb + Int64.ofNat offPack⟩ st2)
    (hpc2 : st2.pc = ra1) (hOk2 : (st2.data.regs.getXReg .X0).toBitVec = 1#64)
    (halignV3 : baseV3.toUInt64.toNat % 4 = 0)
    (hfitV3 : baseV3.toUInt64.toNat + brepStepV3Img.image.text.size < 2 ^ 64)
    (hentExp : brepStepV3Img.image.entry? "brep_stepv3_export" = some offExp)
    (hra2 : RaOutsideImage baseV3 brepStepV3Img.image.text.size ra2)
    (hEArg0 : (s2.regs.getXReg .X0).toBitVec = descPtr)
    (hEArg1 : (s2.regs.getXReg .X1).toBitVec = bufPtr)
    (hEArg2 : (s2.regs.getXReg .X2).toBitVec = capBv)
    (hEArg3 : (s2.regs.getXReg .X3).toBitVec = outLenPtr)
    (hstack2 : arm64BenchAbi.stackPre s2 ra2)
    (hChain23 : ∀ Q : Mem 64 → Prop,
      (st2.data.dmem =⋆ Q ⋆ arm64BenchAbi.exitFrame s1 4096 ⋆ R_caller1) →
      (s2.dmem =⋆ Q ⋆ arm64BenchAbi.entryFrame s2 ra2 2048 ⋆ R_caller2))
    (hsteps3 : ByteSteps brepStepV3Img.image baseV3 ⟨s2, baseV3 + Int64.ofNat offExp⟩ st3)
    (hpc3 : st3.pc = ra2) (hOk3 : (st3.data.regs.getXReg .X0).toBitVec = 1#64) :
    let sc := vkabShellToStepV3Scene sh stepFlags.toNat
    (∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult),
      vkCad3dBuildComplex solA solB fibers zStacks exAdjs exSheets = some cx ∧
      vkCad3dRunBoolean solA solB fibers zStacks exAdjs exSheets branches sectors op = some res ∧
      (∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
        let twins := atotalDecomposeAllPinches res.cells3 branches sectors
        st1.data.dmem =⋆
          (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut res.bndFaces.length L.tCapOut
             twins.length (vkCad3dCountKilledLow cx.base res.cells3) padOut ⋆
           VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces ⋆
           VkCad3dPinchTwinArrayAt L.twPtr twins ⋆ MutRest ⋆ (P_pack ⋆ R_cadRo)) ⋆
          arm64BenchAbi.exitFrame s0 4096 ⋆ R_caller0) ∧
      SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
        (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
      (∀ fluxFn : Nat → CReal,
        atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
          atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
      VkCad3dAllBranchRingsWf res.cells3 branches sectors ∧
      (∀ (b : Nat) (hb : b < branches.length),
        let br := branches[b]'hb
        AtotalPinchTwinsValid
          (atotalDecomposeBranchPinch res.cells3 res.sectors br.sectorFirst br.sectorDeg)) ∧
      (∀ (v : Nat) (hv : v < verts.length),
        let vt := verts[v]'hv
        let survFn (j : Nat) : Bool :=
          let inc := incids.getD (vt.incFirst + j) default
          let shS := cx.sheets.getD inc.sheetId default
          (res.cells3.getD shS.cellBelow default).keep3d !=
            (res.cells3.getD shS.cellAbove default).keep3d
        let dirFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).dirIn
        let shFn (j : Nat) : Nat := (incids.getD (vt.incFirst + j) default).sheetId
        ((List.range vt.incCount).filter survFn).length % 2 = 0 ∧
        ∀ sid : Nat,
          ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
            decide (dirFn j = 1))).length =
          ((List.range vt.incCount).filter (fun j => survFn j && decide (shFn j = sid) &&
            decide (dirFn j = 0))).length) ∧
      VkGrandShellMatchesCadOutput solA solB res.bndFaces sh ∧
      sc.faces.length = res.bndFaces.length) ∧
    VkabShellWatertight sh ∧ VkabShellConesOk sh stepFlags.toNat ∧ StepV3SceneValid sc ∧
    StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
    (let out := stepV3ExportBytes sc
     ((∃ suf, out = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf) ∧
      (∃ pre, out = pre ++ stepV3AsciiBytes "ENDSEC;\nEND-ISO-10303-21;\n") ∧
      (∃ pre suf, out = pre ++ stepV3AbsrSdrBytes sc ++ suf)) ∧
     stepV3SdrId sc.verts.length sc.ctrlPts.length sc.pcurvePts.length sc.pcurves.length
       sc.edges.length sc.hes.length sc.loops.length sc.faces.length sc.shells.length
       sc.solids.length < 2 ^ 31 ∧
     (∀ f (hf : f < sc.faces.length),
       let fc := sc.faces[f]'hf
       (fc.surfKind = stepV3SurfCone →
         (0 : CReal) < stepV3NatCReal sc.flags fc.rMinorS ∧
         stepV3NatCReal sc.flags fc.rMinorS < cPi / (2 : CReal)) ∧
       (fc.surfKind = stepV3SurfTorus →
         (0 : Rat) < stepV3NatRat sc.flags fc.rMinorS ∧
         stepV3NatRat sc.flags fc.rMinorS < stepV3NatRat sc.flags fc.rMajorS))) ∧
    (st3.data.dmem =⋆
      (bytes bufPtr (stepV3ExportBytes sc) ⋆
        region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
          (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
      arm64BenchAbi.exitFrame s2 2048 ⋆ R_caller2) := by
  have hmemCad : (⟨"brep_vkcad3d_build_and_regularize",
      nativeSig vkCad3dBuildAndRegularizeNativeArgs, [i64],
      brep_vkcad3d_build_and_regularize.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_build_and_regularize ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev1 := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelCad3DUnit brepVkCad3dArm64Cert
    (maxB := 4096) (by decide) brepVkCad3dArm64Cert.bound_le_max brepVKernelCad3DMod_checkAcyclic
    brepVkCad3dImg_ok.size_lt
    (fun b' hb' => by
      obtain ⟨hc, hL⟩ := brepVkCad3dImg.hosts b' hb'
      exact ⟨ImageCheck.imageHostOf brepVkCad3dImg.core b', hc, hL,
        brepVkCad3d_noLitAddr b' hb'⟩)
    hmemCad halignCad hfitCad hentCad hra0 (arm64BenchAbi.argsIn_1 hCArg0) hstack0 hmem0
    (fun _ hm => vkCad3dBuildAndRegularize_nativeSpec hop hPtrs hm hRoCad)
  have hPost1 := byte_eventually_sound_at_ra hra0
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev1) hsteps1 hpc1
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost1
  obtain ⟨m1, mE, huE, hdjE, hCad1, hmE⟩ := sep_iff.mp h12
  obtain ⟨cx, hFibV, hZVal, hBuild, hCellsB, hAdjsB, hSheetsB, hExA, hExS, hBrWf, hRings, hStars,
    padOut, MutRest, hMutOut⟩ := hCad1 hOk1
  have hZLen : zStacks.length = (vkCad3dBuildBase2D fibers).1.length :=
    hPtrs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCadTot := vkCad3d_constructive_cad3d_totality_set3 hop hFibV hZLen hZVal hSolA hSolB
    hBuild hCellsB hAdjsB hSheetsB hExA hExS w (hDelin cx hBuild) hBrWf hSecVal hSecDist
    (fun s' hs' => hSortedRings cx s' hBuild hs') hStars
    ⟨Nat.le_refl _, hSheetsB⟩ ⟨Nat.le_refl _, hBrWf.2.1⟩
  obtain ⟨_, _, _, res, hRun, hSetEq, hFlux, hPinch, hStarBal⟩ := hCadTot
  have hResEq : res.cells3 = atotalRegularizeBool3D cx.base cx.cells3 cx.adjs op ∧
      res.bndFaces = atotalExtractRegBoundary res.cells3 cx.sheets := by
    have hR := hRun
    unfold vkCad3dRunBoolean at hR; rw [hBuild] at hR; dsimp only at hR
    unfold atotalRunPipeline at hR
    cases hS : atotalSortAllBranchesAux sectors branches with
    | none => rw [hS] at hR; cases hR
    | some sorted =>
      rw [hS] at hR; simp only [Option.some.injEq] at hR; subst hR; exact ⟨rfl, rfl⟩
  rw [← hResEq.1, ← hResEq.2] at hMutOut
  have hSt1Out : st1.data.dmem =⋆
      (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut res.bndFaces.length L.tCapOut
         (atotalDecomposeAllPinches res.cells3 branches sectors).length
         (vkCad3dCountKilledLow cx.base res.cells3) padOut ⋆
       VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces ⋆
       VkCad3dPinchTwinArrayAt L.twPtr (atotalDecomposeAllPinches res.cells3 branches sectors) ⋆
       MutRest ⋆ (P_pack ⋆ R_cadRo)) ⋆
      arm64BenchAbi.exitFrame s0 4096 ⋆ R_caller0 :=
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hMutOut, hmE⟩, hmR⟩
  have hS1Mem : s1.dmem =⋆ P_pack ⋆ arm64BenchAbi.entryFrame s1 ra1 4096 ⋆ R_caller1 :=
    hChain12 _ hSt1Out
  obtain ⟨hWt, hCones, hScV, hMem3, hWr5⟩ := vkAb_arm64_pack_then_stepv3_sound
    halignAb hfitAb hentPack hra1 hPArg0 hPArg1 hPArg2 hPArg3 hPArg4 hstack1
    hhNe hbNe hsbNe hdNe hBufNe hOutNe hVertId hPPack hRRo hS1Mem hsteps2 hpc2 hOk2
    halignV3 hfitV3 hentExp hra2 hEArg0 hEArg1 hEArg2 hEArg3 hstack2 hChain23 hsteps3 hpc3 hOk3
  have hS := brep_stepv3_export_soundness hScV
  have hM := hMatch res hRun
  exact ⟨⟨cx, res, hBuild, hRun, ⟨padOut, MutRest, hSt1Out⟩, hSetEq, hFlux,
      hResEq.1.symm ▸ hRings, hPinch, hStarBal, hM,
      by simp [vkabShellToStepV3Scene, hM.2.1]⟩,
    hWt, hCones, hScV, hWr5,
    ⟨⟨hS.1.1, hS.1.2.1, hS.1.2.2.2.2⟩, hS.2.2.1, fun f hf =>
      ⟨(hS.2.2.2.2.2.2.2.2.1 f hf).2.2.1, (hS.2.2.2.2.2.2.2.2.1 f hf).2.2.2⟩⟩, hMem3⟩

/-- **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witness
(`brepVkCad3dImg.image`):**
Executes `brep_vkcad3d_check_convex_containment` on concentric 3D spheres (`R = 10` containing
`R = 3`, clearance `eps = 1`) from a concrete constrained Arm64 machine state, proving
termination at `0x1234`, `X0 = 1#64`, AND exact `CReal³` interior sphere containment! -/
theorem vkCad3d_arm64_check_convex_containment_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkCad3dImg.image.entry? "brep_vkcad3d_check_convex_containment" = some off ∧
      off < brepVkCad3dImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkCad3dImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∀ p : Pt3, vkabSolidSet3 (vkCad3dPrimToSolidDesc witCad3dInnerSph) p →
        Interior (vkabSolidSet3 (vkCad3dPrimToSolidDesc witCad3dOuterSph)) p := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkCad3dImg_ok.entry_ok "brep_vkcad3d_check_convex_containment" (by decide)
  have hfit := arm64_vk_fit0 brepVkCad3dImg_ok.size_lt
  have hra := arm64_vk_ra_outside brepVkCad3dImg.image.text.size
  have hplen : witCad3dSphContPayload.length ≤ maxNativeArenaBytes := by
    rw [witCad3dSphContPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    arm64_exists_init_4096 witCad3dSphContPayload hplen
      0x20000#64 (0x20000#64 + 192#64) 1#64 0#64 0#64 0#64
  have hmemFn : (⟨"brep_vkcad3d_check_convex_containment",
      nativeSig vkCad3dCheckConvexContainmentNativeArgs, [i64],
      brep_vkcad3d_check_convex_containment.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_check_convex_containment ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev := arm64_vk_byteStep_of_nativeSpec_mut brepVKernelCad3DUnit brepVkCad3dArm64Cert
    (maxB := 4096) (by decide) brepVkCad3dArm64Cert.bound_le_max brepVKernelCad3DMod_checkAcyclic
    brepVkCad3dImg_ok.size_lt
    (fun b' hb' => by
      obtain ⟨hc, hL⟩ := brepVkCad3dImg.hosts b' hb'
      exact ⟨ImageCheck.imageHostOf brepVkCad3dImg.core b', hc, hL,
        brepVkCad3d_noLitAddr b' hb'⟩)
    hmemFn (by decide) hfit hent hra (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun m hm => hm ▸ witCad3dCheckConvexContainment_nativeSpec_ok 0x20000#64 (by decide))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, hSet⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hSet⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`22` Public Theorems) -/

#assert_std3 vkAbCheckSurf_arm64_spec
#assert_std3 vkAbEvalSurfSign_arm64_spec
#assert_std3 vkStepV3CheckAx2_arm64_spec
#assert_std3 vkPolyGcdU64_arm64_spec
#assert_std3 vkPolyOrient2d_arm64_spec
#assert_std3 vkCad3dCheckSurf_arm64_spec
#assert_std3 vkCad3dEvalSurfSignQ_arm64_spec
#assert_std3 vkCad3dCmpMul128_arm64_spec
#assert_std3 vkAlgBiGcdU64_arm64_spec
#assert_std3 vkAlgBiCmpMag_arm64_spec
#assert_std3 vkSsiCheckSurf_arm64_spec
#assert_std3 vkSsiAngleLt_arm64_spec
#assert_std3 vkStepV3_arm64_export_sound_and_complete
#assert_std3 vkAb_arm64_classify_csg_sound_set3
#assert_std3 vkAb_arm64_pack_then_stepv3_sound
#assert_std3 vkPoly_arm64_shell_wf_and_vol6_sound
#assert_std3 vkAb_arm64_classify_csg_inside_witness
#assert_std3 vkCad3d_arm64_check_convex_containment_sound_set3
#assert_std3 vkCad3d_arm64_check_2d_loop_simple_sound
#assert_std3 vkCad3d_arm64_promote_poly_to_pbt_sound
#assert_std3 vkGrand_arm64_cad3d_bool_stepv3_sound
#assert_std3 vkCad3d_arm64_check_convex_containment_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSoundness
