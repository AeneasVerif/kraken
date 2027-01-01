/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Soundness for Stage P2
  (`Arm64/NativeBRepVKernelAnalyticXformSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Arm-XML `ByteSteps` theorems for ALL `6`
   exported symbols of `brepVkAxImg.image` — proving termination at `ra` with **`X0 = 1#64`**
   (NEVER assumed as a hypothesis!) + exact output bytes in `st'.data.dmem` + exact `CReal³`
   equivariance / `SetEq3` / `VkabShellWatertight` / `VkabShellConesOk`:
   * `vkAx_arm64_check_rigid_mat_total`
   * `vkAx_arm64_xform_surf_total`
   * `vkAx_arm64_xform_csg_total`
   * `vkAx_arm64_xform_shell_total`
   * `vkAx_arm64_promote_poly_to_csg_total`
   * `vkAx_arm64_promote_poly_shell_total`
2. Concrete `X0 = 1#64` non-vacuity Arm-XML `ByteSteps` execution witness on a curved Cylinder:
   `vkAx_arm64_xform_surf_cyl_witness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticXformSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticXform

private theorem arm64_vkax_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_vkax_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
    {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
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

private noncomputable abbrev arm64VkAxByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64VkAxByteSemBridge : ByteSemBridge arm64VkAxByteSemOps where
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
  hBaseOfByteSteps := arm64_vkax_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_vkax_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_vkax_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (hent : brepVkAxImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVkAxImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepVKernelAnalyticXformUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVkAxImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepVkAxImg.hosts baseAddr hfit
  let host := ImageCheck.imageHostOf brepVkAxImg.core baseAddr
  have hnoLit := brepVkAx_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelAnalyticXformUnit brepVkAxArm64Cert
    brepVKernelAnalyticXformMod_checkAcyclic rfl host hL.1
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepVkAxArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVkAxArm64Cert.bound_le_max fn
  obtain ⟨m, hm, hmEqMax⟩ := sep_extract_eq hmemSep
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmEqMax
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  have hsplit : (P_lo ⋆ arm64BenchAbi.entryFrame s ra b) ms :=
    region_split_bound sp hble (by decide) hms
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
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).entry_label_eq hL.2 hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually (armTarget.mach.step host)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨r, ⟨⟩⟩, m', hq, hrets, hmem'⟩ => by
        have hr : (st.data.regs.getXReg .X0).toBitVec = r := arm64BenchAbi.retGpr_eq_of_retsIn hrets
        have hQ : ∀ m1, Eq m' m1 → Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1 := fun _ heq =>
          hr.symm ▸ heq ▸ hq
        have hExitMerge :
            (P_lo ⋆ arm64BenchAbi.exitFrame s b) = arm64BenchAbi.exitFrame s 4096 := by
          have hsp' := region_split (a := sp - BitVec.ofNat 64 4096)
            (n1 := 4096 - b) (n2 := b) (by omega)
          rw [bv64_sub_add_sub sp hble, show (4096 - b) + b = 4096 by omega] at hsp'
          exact hsp'.symm
        have hmem1 : ((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
            arm64BenchAbi.exitFrame s b ⋆ (P_lo ⋆ R)) st.data.dmem :=
          sep_mono (fun _ hL => sep_mono hQ hL) hmem'
        have hmem2 : ((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
            arm64BenchAbi.exitFrame s 4096 ⋆ R) st.data.dmem := by
          have heq : (((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
              arm64BenchAbi.exitFrame s b) ⋆ (P_lo ⋆ R)) =
              (((fun m1 => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1) ⋆
              arm64BenchAbi.exitFrame s 4096) ⋆ R) := by
            rw [sep_assoc _ (arm64BenchAbi.exitFrame s b) (P_lo ⋆ R),
              ← sep_assoc (arm64BenchAbi.exitFrame s b) P_lo R,
              sep_comm (arm64BenchAbi.exitFrame s b) P_lo, hExitMerge,
              ← sep_assoc _ (arm64BenchAbi.exitFrame s 4096) R]
          exact sep_cast hmem1 heq
        exact ⟨hpc, hcal, hsp, hmem2⟩)
      hevHost
  exact arm64VkAxByteSemBridge.eventually_byte_of_eventually_host halign hL.2
    brepVkAxImg_ok.size_lt hnoLit hra (fun st hp => hp.1) hevHost'

private theorem arm64_vkax_exists_init_4096 (payload : List UInt8)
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
  have hrearr1 :
      (Eq (payload.At 0x20000#64) ⋆ (P_lo ⋆ arm64BenchAbi.entryFrame s 0x1234 4096)) =
      (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 4096 ⋆ P_lo) := by
    rw [sep_comm P_lo (arm64BenchAbi.entryFrame s 0x1234 4096), ← sep_assoc]
  have h2 : (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 4096 ⋆ P_lo ⋆ _)
      s.dmem := sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  exact ⟨s, P_lo ⋆ _, hstack, hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
    hargs.2.2.2.2.1, hargs.2.2.2.2.2,
    sep_cast h2
      (sep_assoc (Eq (payload.At 0x20000#64) ⋆ arm64BenchAbi.entryFrame s 0x1234 4096) P_lo _)⟩

/-! ## 1. Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Theorems (All `6` Exports) -/

public section

/-- **[EXPORT 1 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact `det_sign` in memory, and `CReal³` Euclidean isometry. -/
theorem vkAx_arm64_check_rigid_mat_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {matPtr outPtr : BitVec 64} {mat : VkaxMat3Model} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (hent : brepVkAxImg.image.entry? "brep_vkax_check_rigid_mat" = some off)
    (hra : RaOutsideImage baseAddr brepVkAxImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = matPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hMatNe : matPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64) (hOk : VkaxRigidMatOk mat)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR)
    (hmem : s.dmem =⋆ (VkaxWord64Slots outPtr 1 ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkAxImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (cell64 outPtr (BitVec.ofInt 64 (vkaxMatDetSign mat)) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ p q : Pt3,
        distSq (vkaxApplyRigidReal mat p) (vkaxApplyRigidReal mat q) = distSq p q := by
  have hmemFn : (⟨"brep_vkax_check_rigid_mat", nativeSig vkaxArgs2, [i64],
      brep_vkax_check_rigid_mat.body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns := by
    change brep_vkax_check_rigid_mat ∈ brepVKernelAnalyticXformMod.fns
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  have hev := arm64_vkax_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => vkaxCheckRigidMat_nativeSpec hMatNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, _, hIso⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hIso⟩

/-- **[EXPORT 2 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact `VkaxSurfAt outPtr (vkaxXformSurf mat sf)` in memory, and exact `CReal³` sign
equivariance across all 5 analytic surfaces and both `det = ±1`. -/
theorem vkAx_arm64_xform_surf_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {matPtr inPtr outPtr : BitVec 64} {mat : VkaxMat3Model} {sf : VkabSurfModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (hent : brepVkAxImg.image.entry? "brep_vkax_xform_surf" = some off)
    (hra : RaOutsideImage baseAddr brepVkAxImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = matPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = inPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hMatNe : matPtr ≠ 0#64) (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : VkaxXformSurfOk mat sf)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxSurfRoAt inPtr sf mR)
    (hmem : s.dmem =⋆ (VkaxSurfSlot outPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkAxImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkaxSurfAt outPtr (vkaxXformSurf mat sf) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabSurfValid (vkaxXformSurf mat sf) ∧
      ∀ (inward : Nat) (p : Pt3),
        vkabSurfHalfSet3 (vkaxXformSurf mat sf) inward (vkaxApplyRigidReal mat p) ↔
          vkabSurfHalfSet3 sf inward p := by
  have hmemFn : (⟨"brep_vkax_xform_surf", nativeSig vkaxArgs3, [i64],
      brep_vkax_xform_surf.body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns := by
    change brep_vkax_xform_surf ∈ brepVKernelAnalyticXformMod.fns
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  have hev := arm64_vkax_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkaxXformSurf_nativeSpec hMatNe hInNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hV, hEq⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hV, hEq⟩

/-- **[EXPORT 3 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact transformed CSG DAG in memory, and exact `CReal³` `SetEq3` equivariance! -/
theorem vkAx_arm64_xform_csg_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {matPtr inPtr outPtr sPtr nPtr solPtr : BitVec 64}
    {mat : VkaxMat3Model} {sol : VkabSolidDescModel} {sCap nCap : Nat}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (hent : brepVkAxImg.image.entry? "brep_vkax_xform_csg" = some off)
    (hra : RaOutsideImage baseAddr brepVkAxImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = matPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = inPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hMatNe : matPtr ≠ 0#64) (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : VkaxXformCsgOk mat sol sCap nCap)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxSolidDescRoAt inPtr sol mR ∧
      VkaxCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR)
    (hmem : s.dmem =⋆
      (VkaxCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkAxImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outSol := vkaxXformCsg mat sol
      (st'.data.dmem =⋆
        (VkaxCsgOutWritten sPtr nPtr solPtr outSol sCap nCap ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabSolidDescValid outSol ∧
      ∀ p : Pt3, vkabSolidSet3 outSol (vkaxApplyRigidReal mat p) ↔ vkabSolidSet3 sol p := by
  have hmemFn : (⟨"brep_vkax_xform_csg", nativeSig vkaxArgs3, [i64],
      brep_vkax_xform_csg.body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns := by
    change brep_vkax_xform_csg ∈ brepVKernelAnalyticXformMod.fns
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  have hev := arm64_vkax_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkaxXformCsg_nativeSpec hMatNe hInNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hV, hEq⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hV, hEq⟩

/-- **[EXPORT 4 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact transformed `VkabShellModel` in memory, and preserved
`VkabShellWatertight ∧ VkabShellConesOk`! -/
theorem vkAx_arm64_xform_shell_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {matPtr inHPtr inBPtr outBPtr outHPtr : BitVec 64}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs}
    {inC outC : VkaxShellCaps} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (hent : brepVkAxImg.image.entry? "brep_vkax_xform_shell" = some off)
    (hra : RaOutsideImage baseAddr brepVkAxImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = matPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = inHPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = inBPtr) (ha3 : (s.regs.getXReg .X3).toBitVec = outBPtr)
    (ha4 : (s.regs.getXReg .X4).toBitVec = outHPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hMatNe : matPtr ≠ 0#64) (hIHNe : inHPtr ≠ 0#64) (hIBNe : inBPtr ≠ 0#64)
    (hOBNe : outBPtr ≠ 0#64) (hOHNe : outHPtr ≠ 0#64)
    (hCpNe : sh.ctrlPts.length > 0 → outP.ctrlPts ≠ 0#64)
    (hKNe : sh.knots.length > 0 → outP.knots ≠ 0#64)
    (hPpNe : sh.pcurvePts.length > 0 → outP.pcurvePts ≠ 0#64)
    (hPcNe : sh.pcurves.length > 0 → outP.pcurves ≠ 0#64)
    (hOk : VkaxXformShellOk mat sh inC outC)
    (hWt : VkabShellWatertight sh) (hCones : VkabShellConesOk sh sh.hdr.flags)
    (hRo : ∀ mR, R mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxShellHdrRoAt inHPtr sh.hdr mR ∧
      VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
      VkaxShellBufsDescRoAt outBPtr outP outC mR)
    (hmem : s.dmem =⋆
      ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
        VkaxWord64Slots outHPtr 14) ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkAxImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outSh := vkaxXformShell mat sh
      (st'.data.dmem =⋆
        ((VkaxShellGeomWritten outP outSh outC ⋆ VkaxShellTopoWritten outP outSh outC ⋆
          VkaxShellHdrAt outHPtr outSh.hdr) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabShellWatertight outSh ∧ VkabShellConesOk outSh outSh.hdr.flags := by
  have hmemFn : (⟨"brep_vkax_xform_shell", nativeSig vkaxArgs5, [i64],
      brep_vkax_xform_shell.body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns := by
    change brep_vkax_xform_shell ∈ brepVKernelAnalyticXformMod.fns
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  have hev := arm64_vkax_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => vkaxXformShell_nativeSpec hMatNe hIHNe hIBNe hOBNe hOHNe
      hCpNe hKNe hPpNe hPcNe hOk hWt hCones hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hW, hC⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hW, hC⟩

/-- **[EXPORT 5 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact promoted CSG DAG in memory, and exact Requicha `SetEq3` equivalence
`SetEq3 (flatToBspTree bspNodes).toSet3 (vkabSolidSet3 (vkaxPromotePolyToCsg verts bspNodes))`! -/
theorem vkAx_arm64_promote_poly_to_csg_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr outPtr sPtr nPtr solPtr : BitVec 64}
    {verts : List VkPolyVertModel} {bspNodes : List Bsp3DNodeModel}
    {gridDen sCap nCap : Nat} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (hent : brepVkAxImg.image.entry? "brep_vkax_promote_poly_to_csg" = some off)
    (hra : RaOutsideImage baseAddr brepVkAxImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : VkaxPromoteCsgOk verts bspNodes gridDen sCap nCap)
    (hRo : ∀ mR, R mR → VkaxPromoteCsgInRoAt inPtr verts bspNodes gridDen mR ∧
      VkaxCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR)
    (hmem : s.dmem =⋆
      (VkaxCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkAxImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outSol := vkaxPromotePolyToCsg verts bspNodes
      (st'.data.dmem =⋆
        (VkaxCsgOutWritten sPtr nPtr solPtr outSol sCap nCap ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      SetEq3 (flatToBspTree bspNodes).toSet3 (vkabSolidSet3 outSol) := by
  have hmemFn : (⟨"brep_vkax_promote_poly_to_csg", nativeSig vkaxArgs2, [i64],
      brep_vkax_promote_poly_to_csg.body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns := by
    change brep_vkax_promote_poly_to_csg ∈ brepVKernelAnalyticXformMod.fns
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  have hev := arm64_vkax_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => vkaxPromotePolyToCsg_nativeSpec hInNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hSet⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hSet⟩

/-- **[EXPORT 6 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact promoted `VkabShellModel` in memory, verified `VkabShellLoopsOk` &
`VkabShellConesOk`, and `VkabShellWatertight` when all promoted plane frames satisfy
`VkabSurfValid` (Pythagorean face normals; non-Pythagorean planes yield exact orthogonal
unnormalized frames matching `Bsp3D` `SetEq3`)! -/
theorem vkAx_arm64_promote_poly_shell_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr outBPtr outHPtr scrPtr : BitVec 64}
    {sh : VkPolyShellModel} {scrCap : Nat} {outP : VkaxShellPtrs} {outC : VkaxShellCaps}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (hent : brepVkAxImg.image.entry? "brep_vkax_promote_poly_shell" = some off)
    (hra : RaOutsideImage baseAddr brepVkAxImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outBPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outHPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hOBNe : outBPtr ≠ 0#64) (hOHNe : outHPtr ≠ 0#64)
    (hOk : VkaxPromoteShellOk sh scrCap outC)
    (hRo : ∀ mR, R mR → VkaxPromoteShellInRoAt inPtr scrPtr scrCap sh mR ∧
      VkaxShellBufsDescRoAt outBPtr outP outC mR)
    (hmem : s.dmem =⋆
      ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomSlots outP outC ⋆
        VkaxShellTopoSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkAxImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outSh := vkaxPromotePolyShell sh
      (st'.data.dmem =⋆
        ((VkaxWord64Slots scrPtr scrCap ⋆ VkaxShellGeomWritten outP outSh outC ⋆
          VkaxShellTopoWritten outP outSh outC ⋆ VkaxShellHdrAt outHPtr outSh.hdr) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabShellLoopsOk outSh ∧ VkabShellConesOk outSh outSh.hdr.flags ∧
      ((∀ s ∈ outSh.surfs, VkabSurfValid s) → VkabShellWatertight outSh) := by
  have hmemFn : (⟨"brep_vkax_promote_poly_shell", nativeSig vkaxArgs3, [i64],
      brep_vkax_promote_poly_shell.body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns := by
    change brep_vkax_promote_poly_shell ∈ brepVKernelAnalyticXformMod.fns
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  have hev := arm64_vkax_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkaxPromotePolyShell_nativeSpec hInNe hOBNe hOHNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hL, hC, hW⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hL, hC, hW⟩

/-- **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witness (`brepVkAxImg.image`):**
Executes `brep_vkax_xform_surf` on concrete Pythagorean 3-4-5 rotation `witVkAxMat` (`s = 5`) ×
curved Cylinder `witVkAxCyl` (`r1 = 4`) from a concrete Arm64 machine state, proving termination at
`0x1234`, `X0 = 1#64`, exact transformed Cylinder in `st'.data.dmem`, and exact `CReal³`
equivariance! -/
theorem vkAx_arm64_xform_surf_cyl_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkAxImg.image.entry? "brep_vkax_xform_surf" = some off ∧
      off < brepVkAxImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkAxImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      VkabSurfValid (vkaxXformSurf witVkAxMat witVkAxCyl) ∧
      ∀ (inward : Nat) (p : Pt3),
        vkabSurfHalfSet3 (vkaxXformSurf witVkAxMat witVkAxCyl) inward
          (vkaxApplyRigidReal witVkAxMat p) ↔ vkabSurfHalfSet3 witVkAxCyl inward p := by
  obtain ⟨off, hent, hoff⟩ := brepVkAxImg_ok.entry_ok "brep_vkax_xform_surf" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64 := by
    have hsz := brepVkAxImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVkAxImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witVkAxXformSurfPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkAxXformSurfPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    arm64_vkax_exists_init_4096 witVkAxXformSurfPayload hplen
      0x20000#64 (0x20000#64 + 128#64) (0x20000#64 + 256#64) 0#64 0#64 0#64
  have hmemFn : (⟨"brep_vkax_xform_surf", nativeSig vkaxArgs3, [i64],
      brep_vkax_xform_surf.body⟩ : Fn) ∈ brepVKernelAnalyticXformUnit.mod.fns := by
    change brep_vkax_xform_surf ∈ brepVKernelAnalyticXformMod.fns
    simp [brepVKernelAnalyticXformMod, brepVKernelAnalyticXform_fns]
  have hWit := witVkAxXformSurf_nativeSpec_ok 0x20000#64 (Or.inr rfl)
  have hev := arm64_vkax_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, hV, hEq⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hV, hEq⟩

#assert_std3 vkAx_arm64_check_rigid_mat_total
#assert_std3 vkAx_arm64_xform_surf_total
#assert_std3 vkAx_arm64_xform_csg_total
#assert_std3 vkAx_arm64_xform_shell_total
#assert_std3 vkAx_arm64_promote_poly_to_csg_total
#assert_std3 vkAx_arm64_promote_poly_shell_total
#assert_std3 vkAx_arm64_xform_surf_cyl_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticXformSoundness
