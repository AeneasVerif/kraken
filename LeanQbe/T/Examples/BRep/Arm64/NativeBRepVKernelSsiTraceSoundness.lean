/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCallSpecs
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceChainMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Soundness for `NativeBRepVKernelSsiTrace`
  (`Arm64/NativeBRepVKernelSsiTraceSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
Unconditional closed Arm-XML `ByteSteps` total correctness across ALL 6 exports + 2 witnesses:
1. `vkst_arm64_eval_surf_grad_q_total` (`brep_vkst_eval_surf_grad_q`)
2. `vkst_arm64_ssi_tangent_q_total` (`brep_vkst_ssi_tangent_q`)
3. `vkst_arm64_newton_project_step_total` (`brep_vkst_newton_project_step`)
4. `vkst_arm64_march_ssi_segment_total` (`brep_vkst_march_ssi_segment`)
5. `vkst_arm64_detect_branch_and_split_total` (`brep_vkst_detect_branch_and_split`)
6. `vkst_arm64_fit_hermite_bezier_seg_total` (`brep_vkst_fit_hermite_bezier_seg`)
7. `vkst_arm64_ellipse_tangent_witness`: concrete `X0 = 1#64` Plane∩Cyl ellipse witness
8. `vkst_arm64_steinmetz_march_witness`: concrete `X0 = 1#64` Steinmetz Cyl∩Cyl march witness
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSsiTraceSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSsiTrace

/-! ## 1. Closed Host-Free Arm-XML `stepB`/`ByteSteps` Lifter -/

private theorem arm64_vkst_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_vkst_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64VkStByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64VkStByteSemBridge : ByteSemBridge arm64VkStByteSemOps where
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
  hBaseOfByteSteps := arm64_vkst_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_vkst_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_vkst_fit0 {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem arm64_vkst_ra_outside (sz : Nat) : RaOutsideImage 0x400000 sz 0x1234 :=
  Or.inl (by decide)

private theorem arm64_vkst_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.image.text.size < 2 ^ 64)
    (hent : brepVkStImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m → brepVKernelSsiTraceUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVkStImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨hc, hload⟩ := brepVkStImg.hosts baseAddr hfit
  have hnoLit := brepVkSt_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelSsiTraceUnit brepVkStArm64Cert
    brepVKernelSsiTraceMod_checkAcyclic rfl (ImageCheck.imageHostOf brepVkStImg.core baseAddr) hc
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hload) hmem
  let b := brepVkStArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVkStArm64Cert.bound_le_max fn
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
  have hevHost := abi_of_returns arm64BenchAbi (ImageCheck.imageHostOf brepVkStImg.core baseAddr)
    hfnSpec (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : arm64BenchAbi.T.mach.labelAddr (ImageCheck.imageHostOf brepVkStImg.core baseAddr) fn =
      baseAddr + Int64.ofNat off :=
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).entry_label_eq hload hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually
      (armTarget.mach.step (ImageCheck.imageHostOf brepVkStImg.core baseAddr))
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨r, ⟨⟩⟩, m', hq, hrets, hmem'⟩ => by
        have hr : (st.data.regs.getXReg .X0).toBitVec = r :=
          arm64BenchAbi.retGpr_eq_of_retsIn hrets
        have hQ : ∀ m1, Eq m' m1 → Q ((st.data.regs.getXReg .X0).toBitVec, ()) m1 :=
          fun _ heq => hr.symm ▸ heq ▸ hq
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
  exact arm64VkStByteSemBridge.eventually_byte_of_eventually_host halign hload
    brepVkStImg_ok.size_lt hnoLit hra (fun _ h => h.1) hevHost'

private theorem arm64_vkst_exists_init_4096 (payload : List UInt8)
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

private theorem arm64_vkst_sep_replace {P1 P2 A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ A ⋆ B) m) (hImpl : ∀ mx, P1 mx → P2 mx) : (P2 ⋆ A ⋆ B) m := by
  obtain ⟨m12, mB, hu1, hd1, h12, hmB⟩ := sep_iff.mp h
  obtain ⟨m1, mA, hu2, hd2, hm1, hmA⟩ := sep_iff.mp h12
  exact sep_iff.mpr ⟨m12, mB, hu1, hd1, sep_iff.mpr ⟨m1, mA, hu2, hd2, hImpl m1 hm1, hmA⟩, hmB⟩

private theorem arm64_vkst_sep_extract {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B) m) : ∃ mx, P mx := by
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp h
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp h12
  exact ⟨m1, hm1⟩

private theorem arm64_vkst_nativeSpec_weaken {fn : Sym} {l : List NativeArg}
    {args : Tup Val (nativeSig l)} {m : Mem 64} {Q Q' : Post [i64]} {X : XPost}
    (h : brepVKernelSsiTraceUnit.nativeSpec fn l args m Q X)
    (himp : ∀ r m', Q r m' → Q' r m') :
    brepVKernelSsiTraceUnit.nativeSpec fn l args m Q' X := by
  obtain ⟨body, hmem, hwp⟩ := h
  exact ⟨body, hmem, wp_mono himp (fun _ _ _ _ hx => hx) _ _ hwp⟩

/-! ## 2. Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total Correctness (All 6 Exports) -/

public section

/-- 1. Closed Arm64 `ByteSteps` total correctness & exact `CReal³` value/gradient soundness
for `brep_vkst_eval_surf_grad_q` across ALL 5 analytic surfaces! -/
theorem vkst_arm64_eval_surf_grad_q_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSurf pPt pOut : BitVec 64} {surf : VkabSurfModel} {pt : VkstRatPt3Model}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.image.text.size < 2 ^ 64)
    (hent : brepVkStImg.image.entry? "brep_vkst_eval_surf_grad_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pSurf)
    (ha1 : (s.regs.getXReg .X1).toBitVec = pPt)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pOut) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pSurf ≠ 0#64 ∧ pPt ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R_ro mR) (hSRo : VkstSurfRoAt pSurf surf mR) (hPtRo : VkstRatPt3RoAt pPt pt mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 12 ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let out := vkstEvalSurfGradOut surf pt
    let pR := vkstRatPt3Real pt
    ∃ st', ByteSteps brepVkStImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (VkstSurfEvalQValid surf pt →
        (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
        (st'.data.dmem =⋆
          (VkstSurfGradOutAt pOut out ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        CReal.ofRat (vkabI128Val out.val : Rat) =
          CReal.ofRat ((out.qScale : Int) : Rat) * vkabSurfEvalReal surf pR ∧
        CReal.ofRat (vkabI128Val out.gx : Rat) =
          CReal.ofRat ((out.gScale : Int) : Rat) * (vkstSurfGradReal surf pR).1 ∧
        CReal.ofRat (vkabI128Val out.gy : Rat) =
          CReal.ofRat ((out.gScale : Int) : Rat) * (vkstSurfGradReal surf pR).2.1 ∧
        CReal.ofRat (vkabI128Val out.gz : Rat) =
          CReal.ofRat ((out.gScale : Int) : Rat) * (vkstSurfGradReal surf pR).2.2) ∧
      (¬ VkstSurfEvalQValid surf pt →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 12 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_eval_surf_grad_q", nativeSig vkstEvalSurfGradQNativeArgs, [i64],
      brep_vkst_eval_surf_grad_q.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_eval_surf_grad_q ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (Q := fun rets m' =>
      (VkstSurfEvalQValid surf pt →
        rets.1 = 1#64 ∧ (VkstSurfGradOutAt pOut (vkstEvalSurfGradOut surf pt) ⋆ R_ro) m') ∧
      (¬ VkstSurfEvalQValid surf pt →
        rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ (VkstWord64Slots pOut 12 ⋆ Eq mR) m'))
    (fun _ hm => arm64_vkst_nativeSpec_weaken
      (vkstEvalSurfGradQ_nativeSpec hNe hRmR hSRo hPtRo hm)
      (fun _ _ h => ⟨h.1, fun hN => ⟨(h.2 hN).1, (h.2 hN).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · have hM := vkst_eval_surf_grad_q_exact hV
    exact ⟨(hQ.1 hV).1, arm64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2),
      hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1⟩
  · exact ⟨(hQ.2 hN).1, arm64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

private theorem arm64_vkst_argsIn_4 {s : _root_.MachineData} {a0 a1 a2 a3 : BitVec 64}
    (h0 : (s.regs.getXReg .X0).toBitVec = a0) (h1 : (s.regs.getXReg .X1).toBitVec = a1)
    (h2 : (s.regs.getXReg .X2).toBitVec = a2) (h3 : (s.regs.getXReg .X3).toBitVec = a3) :
    armTarget.ArgsIn (as := [i64, i64, i64, i64]) (a0, a1, a2, a3, ()) s :=
  ⟨_, rfl, .cons ⟨by decide, by dsimp only [get_reg]; exact h0⟩
    (.cons ⟨by decide, by dsimp only [get_reg]; exact h1⟩
      (.cons ⟨by decide, by dsimp only [get_reg]; exact h2⟩
        (.cons ⟨by decide, by dsimp only [get_reg]; exact h3⟩ .nil)))⟩

/-- 2. Closed Arm64 `ByteSteps` total correctness & exact `CReal³` orthogonality/singularity
soundness for `brep_vkst_ssi_tangent_q`! -/
theorem vkst_arm64_ssi_tangent_q_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pPt pOut : BitVec 64} {sa sb : VkabSurfModel} {pt : VkstRatPt3Model}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.image.text.size < 2 ^ 64)
    (hent : brepVkStImg.image.entry? "brep_vkst_ssi_tangent_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pSa) (ha1 : (s.regs.getXReg .X1).toBitVec = pSb)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pPt) (ha3 : (s.regs.getXReg .X3).toBitVec = pOut)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pPt ≠ 0#64 ∧ pOut ≠ 0#64)
    (hOutNw : pOut.toNat + 304 < 2 ^ 64)
    (hRmR : R_ro mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hPtRo : VkstRatPt3RoAt pPt pt mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 38 ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, res) := vkstSsiTangentEval sa sb pt
    let pR := vkstRatPt3Real pt
    let gAR := vkstSurfGradReal sa pR
    let gBR := vkstSurfGradReal sb pR
    let tR : Pt3 := (CReal.ofRat (res.tx : Rat), CReal.ofRat (res.ty : Rat),
      CReal.ofRat (res.tz : Rat))
    ∃ st', ByteSteps brepVkStImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc ∧
        (rc = vkstOk →
          (st'.data.dmem =⋆
            (VkstTangentOutAt pOut res ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
          (res.status = vkstTanTransverse →
            tR ≠ (0, 0, 0) ∧ vkstDot3Real tR gAR = 0 ∧ vkstDot3Real tR gBR = 0 ∧
            0 < vkstNormSq3Real gAR * vkstNormSq3Real gBR -
                vkstDot3Real gAR gBR * vkstDot3Real gAR gBR) ∧
          (res.status = vkstTanSingular → vkstCross3Real gAR gBR = (0, 0, 0))) ∧
        (rc ≠ vkstOk →
          (st'.data.dmem =⋆
            (VkstWord64Slots pOut 38 ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c))) ∧
      (¬ (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt) →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 38 ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_ssi_tangent_q", nativeSig vkstSsiTangentQNativeArgs, [i64],
      brep_vkst_ssi_tangent_q.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_ssi_tangent_q ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64_vkst_argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => vkstSsiTangentQ_nativeSpec hNe hOutNw hRmR hSaRo hSbRo hPtRo hm)
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · refine ⟨(hQ.1 hV).1, fun hOk => ?_, fun hNeOk =>
      arm64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.2 hNeOk)⟩
    have hM := vkst_ssi_tangent_ortho_and_sing hV.1 hV.2
      (out := (vkstSsiTangentEval sa sb pt).2) (Prod.ext hOk rfl)
    exact ⟨arm64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.1 hOk),
      fun hTr => let t := hM.2.2.2.1 hTr; ⟨t.1, hM.2.1, hM.2.2.1, t.2⟩,
      fun hSg => hM.2.2.2.2 hSg⟩
  · exact ⟨(hQ.2 hN).1, arm64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

/-- 3. Closed Arm64 `ByteSteps` total correctness & certified `CReal³` residual soundness
for `brep_vkst_newton_project_step`! -/
theorem vkst_arm64_newton_project_step_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pP0 pCfg pOut : BitVec 64} {sa sb : VkabSurfModel}
    {p0 : VkstRatPt3Model} {cfg : VkstNewtonCfgModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.image.text.size < 2 ^ 64)
    (hent : brepVkStImg.image.entry? "brep_vkst_newton_project_step" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pSa) (ha1 : (s.regs.getXReg .X1).toBitVec = pSb)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pP0) (ha3 : (s.regs.getXReg .X3).toBitVec = pCfg)
    (ha4 : (s.regs.getXReg .X4).toBitVec = pOut) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pP0 ≠ 0#64 ∧ pCfg ≠ 0#64 ∧ pOut ≠ 0#64)
    (hOutNw : pOut.toNat + 368 < 2 ^ 64)
    (hRmR : R_ro mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hP0Ro : VkstRatPt3RoAt pP0 p0 mR) (hCfgRo : VkstNewtonCfgRoAt pCfg cfg mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 46 ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
    ∃ st', ByteSteps brepVkStImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (VkstNewtonCfgValid sa sb cfg →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc ∧
        (rc = vkstOk →
          (st'.data.dmem =⋆
            (VkstNewtonOutAt pOut res ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
          res.certified = 1 ∧ res.pOut.q = cfg.qOut ∧
          let tolA : CReal := CReal.ofRat (cfg.tolANum : Rat) / CReal.ofRat (cfg.tolADen : Rat)
          let tolB : CReal := CReal.ofRat (cfg.tolBNum : Rat) / CReal.ofRat (cfg.tolBDen : Rat)
          (-tolA ≤ vkabSurfEvalReal sa (vkstRatPt3Real res.pOut) ∧
            vkabSurfEvalReal sa (vkstRatPt3Real res.pOut) ≤ tolA) ∧
          (-tolB ≤ vkabSurfEvalReal sb (vkstRatPt3Real res.pOut) ∧
            vkabSurfEvalReal sb (vkstRatPt3Real res.pOut) ≤ tolB)) ∧
        (rc ≠ vkstOk →
          (st'.data.dmem =⋆
            (VkstWord64Slots pOut 46 ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c))) ∧
      (¬ VkstNewtonCfgValid sa sb cfg →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 46 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_newton_project_step", nativeSig vkstNewtonProjectStepNativeArgs,
      [i64], brep_vkst_newton_project_step.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_newton_project_step ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      (VkstNewtonCfgValid sa sb cfg →
        let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
        rets.1 = BitVec.ofNat 64 rc ∧
        (rc = vkstOk → (VkstNewtonOutAt pOut res ⋆ R_ro) m') ∧
        (rc ≠ vkstOk → (VkstWord64Slots pOut 46 ⋆ R_ro) m')) ∧
      (¬ VkstNewtonCfgValid sa sb cfg →
        rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ (VkstWord64Slots pOut 46 ⋆ Eq mR) m'))
    (fun _ hm => arm64_vkst_nativeSpec_weaken
      (vkstNewtonProjectStep_nativeSpec hNe hOutNw hRmR hSaRo hSbRo hP0Ro hCfgRo hm)
      (fun _ _ h => ⟨h.1, fun hN => ⟨(h.2 hN).1, (h.2 hN).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · refine ⟨(hQ.1 hV).1, fun hOk => ?_, fun hNeOk =>
      arm64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.2 hNeOk)⟩
    have hM := vkst_newton_project_certified hV (p0 := p0)
      (out := (vkstNewtonProjectEval sa sb p0 cfg).2) (Prod.ext hOk rfl)
    exact ⟨arm64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.1 hOk),
      hM.1, hM.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2⟩
  · exact ⟨(hQ.2 hN).1, arm64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

/-- 4. Closed Arm64 `ByteSteps` total correctness & certified `CReal³` SSI chain soundness
for `brep_vkst_march_ssi_segment`! -/
theorem vkst_arm64_march_ssi_segment_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pCfg pPts pInfo : BitVec 64} {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.image.text.size < 2 ^ 64)
    (hent : brepVkStImg.image.entry? "brep_vkst_march_ssi_segment" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pSa) (ha1 : (s.regs.getXReg .X1).toBitVec = pSb)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pCfg) (ha3 : (s.regs.getXReg .X3).toBitVec = pPts)
    (ha4 : (s.regs.getXReg .X4).toBitVec = pInfo) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pCfg ≠ 0#64 ∧ pPts ≠ 0#64 ∧ pInfo ≠ 0#64)
    (hInfoNw : pInfo.toNat + 816 < 2 ^ 64)
    (hPtsNw : pPts.toNat + 32 * cfg.outCap < 2 ^ 64)
    (hCfgNw : pCfg.toNat + 176 < 2 ^ 64)
    (hCapPos : cfg.outCap ≠ 0) (hCfgV : VkstMarchCfgValid sa sb cfg)
    (hStartOk : VkstMarchStartOk sa sb cfg)
    (hRmR : R_ro mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hCfgRo : VkstMarchCfgRoAt pCfg cfg mR)
    (hmem : s.dmem =⋆
      (VkstRatPt3Slots pPts cfg.outCap ⋆ VkstWord64Slots pInfo 102 ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
    ∃ st', ByteSteps brepVkStImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc ∧
      (st'.data.dmem =⋆
        (VkstRatPt3ArrayAt pPts pts ⋆
         VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
         VkstMarchOutAt pInfo info ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
      info.nPts = pts.length ∧ VkstMarchChainProp sa sb cfg pts := by
  have hmemFn : (⟨"brep_vkst_march_ssi_segment", nativeSig vkstMarchSsiSegmentNativeArgs, [i64],
      brep_vkst_march_ssi_segment.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_march_ssi_segment ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
      rets.1 = BitVec.ofNat 64 rc ∧
      (VkstRatPt3ArrayAt pPts pts ⋆
       VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
       VkstMarchOutAt pInfo info ⋆ R_ro) m')
    (fun _ hm => arm64_vkst_nativeSpec_weaken
      (vkstMarchSsiSegment_nativeSpec hNe hInfoNw hPtsNw hCfgNw hRmR hSaRo hSbRo hCfgRo hm)
      (fun _ _ h => h.2.2.2 hCapPos hCfgV hStartOk))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  have hM := vkst_march_ssi_chain_certified hCfgV hStartOk rfl
  exact ⟨st', hsteps, hpc, hcal, hsp, hQ.1,
    arm64_vkst_sep_replace hMem' (fun _ h => h.2), hM.1, hM.2.1⟩

/-- 5. Closed Arm64 `ByteSteps` total correctness & strict-ascending split soundness
for `brep_vkst_detect_branch_and_split`! -/
theorem vkst_arm64_detect_branch_and_split_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pInp pSplits pInfo ptsPtr plPtr : BitVec 64}
    {sa sb : VkabSurfModel} {nPts nPlanes outCap pad : Nat}
    {pts : List VkstRatPt3Model} {planes : List VkstPlaneModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.image.text.size < 2 ^ 64)
    (hent : brepVkStImg.image.entry? "brep_vkst_detect_branch_and_split" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pSa) (ha1 : (s.regs.getXReg .X1).toBitVec = pSb)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pInp) (ha3 : (s.regs.getXReg .X3).toBitVec = pSplits)
    (ha4 : (s.regs.getXReg .X4).toBitVec = pInfo) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pInp ≠ 0#64 ∧ pSplits ≠ 0#64 ∧ pInfo ≠ 0#64)
    (hInfoNw : pInfo.toNat + 320 < 2 ^ 64)
    (hValid : ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain ∧ nPlanes ≤ vkstMaxPlanes ∧
      (0 < nPlanes → plPtr ≠ 0#64) ∧ VkabSurfValid sa ∧ VkabSurfValid sb ∧
      (∀ pl ∈ planes, VkstPlaneValid pl) ∧
      (∀ pt ∈ pts, VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt))
    (hRmR : R_ro mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hInpRo : VkstSplitInRoAt pInp ptsPtr nPts plPtr nPlanes outCap pad mR)
    (hPtsArr : ptsPtr ≠ 0#64 ∧ 2 ≤ nPts ∧ nPts ≤ vkstMaxChain →
      ptsPtr.toNat + 32 * nPts < 2 ^ 64 ∧ pts.length = nPts ∧ VkstRatPt3RoArrayAt ptsPtr pts mR)
    (hPlArr : 0 < nPlanes ∧ nPlanes ≤ vkstMaxPlanes ∧ plPtr ≠ 0#64 →
      planes.length = nPlanes ∧ VkstPlaneRoArrayAt plPtr planes mR)
    (hPlZero : nPlanes = 0 → planes = [])
    (hmem : s.dmem =⋆
      (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
    ∃ st', ByteSteps brepVkStImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc ∧
      (rc = vkstOk →
        (st'.data.dmem =⋆
          (VkstSplitEvtArrayAt pSplits evts ⋆
           VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length)) (outCap - evts.length) ⋆
           VkstSplitOutAt pInfo evts.length ⋆ R_ro) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        (∀ i j, (hi : i < evts.length) → (hj : j < evts.length) → i < j →
          evts[i].sampleIdx < evts[j].sampleIdx)) ∧
      (rc ≠ vkstOk →
        (st'.data.dmem =⋆
          (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R_ro) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_detect_branch_and_split",
      nativeSig vkstDetectBranchAndSplitNativeArgs, [i64],
      brep_vkst_detect_branch_and_split.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_detect_branch_and_split ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
      rets.1 = BitVec.ofNat 64 rc ∧
      (rc = vkstOk →
        (VkstSplitEvtArrayAt pSplits evts ⋆
         VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length)) (outCap - evts.length) ⋆
         VkstSplitOutAt pInfo evts.length ⋆ R_ro) m') ∧
      (rc ≠ vkstOk → (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R_ro) m'))
    (fun _ hm => arm64_vkst_nativeSpec_weaken
      (vkstDetectBranchAndSplit_nativeSpec hNe hInfoNw hRmR hSaRo hSbRo hInpRo hPtsArr hPlArr
        hPlZero hm)
      (fun _ _ h => h.2 hValid))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  have hM := vkst_detect_split_strict_asc (sa := sa) (sb := sb) (pts := pts)
    (planes := planes) (outCap := outCap) hValid.2.2.2.2.2.2.2.2 rfl
  exact ⟨st', hsteps, hpc, hcal, hsp, hQ.1,
    fun hOk => ⟨arm64_vkst_sep_replace hMem' (fun _ h => h.2.1 hOk), hM.1⟩,
    fun hNeOk => arm64_vkst_sep_replace hMem' (fun _ h => h.2.2 hNeOk)⟩

/-- 6. Closed Arm64 `ByteSteps` total correctness & exact `CReal³` Hermite-to-Bezier soundness
for `brep_vkst_fit_hermite_bezier_seg`! -/
theorem vkst_arm64_fit_hermite_bezier_seg_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pInp pOut : BitVec 64} {inp : VkstHermiteInModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.image.text.size < 2 ^ 64)
    (hent : brepVkStImg.image.entry? "brep_vkst_fit_hermite_bezier_seg" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pInp) (ha1 : (s.regs.getXReg .X1).toBitVec = pOut)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pInp ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R_ro mR) (hInpRo : VkstHermiteInRoAt pInp inp mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 20 ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let b := vkstFitHermiteBezier inp
    let cR : CReal := CReal.ofRat (inp.cNum : Rat) / CReal.ofRat (inp.cDen : Rat)
    ∃ st', ByteSteps brepVkStImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (VkstHermiteInValid inp →
        (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
        (st'.data.dmem =⋆
          (VkstBezierOutAt pOut b ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        vkstCubicBezierReal b 0 = vkstRatPt3Real inp.p0 ∧
        vkstCubicBezierReal b 1 = vkstRatPt3Real inp.p1 ∧
        vkstCubicBezierDerivReal b 0 =
          (cR * CReal.ofRat (inp.t0x : Rat), cR * CReal.ofRat (inp.t0y : Rat),
           cR * CReal.ofRat (inp.t0z : Rat)) ∧
        vkstCubicBezierDerivReal b 1 =
          (cR * CReal.ofRat (inp.t1x : Rat), cR * CReal.ofRat (inp.t1y : Rat),
           cR * CReal.ofRat (inp.t1z : Rat)) ∧
        (∀ t : CReal, (0 : CReal) ≤ t → t ≤ 1 →
          vkstPtInAabbReal b.minX b.minY b.minZ b.maxX b.maxY b.maxZ
            (vkstCubicBezierReal b t))) ∧
      (¬ VkstHermiteInValid inp →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 20 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_fit_hermite_bezier_seg",
      nativeSig vkstFitHermiteBezierSegNativeArgs, [i64],
      brep_vkst_fit_hermite_bezier_seg.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_fit_hermite_bezier_seg ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (Q := fun rets m' =>
      (VkstHermiteInValid inp →
        rets.1 = 1#64 ∧ (VkstBezierOutAt pOut (vkstFitHermiteBezier inp) ⋆ R_ro) m') ∧
      (¬ VkstHermiteInValid inp →
        rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ (VkstWord64Slots pOut 20 ⋆ Eq mR) m'))
    (fun _ hm => arm64_vkst_nativeSpec_weaken
      (vkstFitHermiteBezierSeg_nativeSpec hNe hRmR hInpRo hm)
      (fun _ _ h => ⟨h.1, fun hN => ⟨(h.2 hN).1, (h.2 hN).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · have hM := vkst_hermite_bezier_endpoints_and_tangents hV
    exact ⟨(hQ.1 hV).1, arm64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2),
      hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  · exact ⟨(hQ.2 hN).1, arm64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

/-! ## 3. Concrete `X0 = 1#64` Non-Vacuity Arm64 `ByteSteps` Witnesses -/

/-- 7. Concrete `X0 = 1#64` Plane∩Cylinder ellipse tangent witness on Arm64 `brepVkStImg.image`. -/
theorem vkst_arm64_ellipse_tangent_witness :
    let res := (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).2
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState) (R_w : Mem 64 → Prop),
      brepVkStImg.image.entry? "brep_vkst_ssi_tangent_q" = some off ∧
      off < brepVkStImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkStImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkstTangentOutAt (0x20000#64 + 288#64) res ⋆ fun _ => True) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_w) ∧
      res.status = vkstTanTransverse ∧
      res.tx = 0 ∧ res.ty = 40 ∧ res.tz = -30 ∧ vkabI128Val res.normSq = 2500 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkStImg_ok.entry_ok "brep_vkst_ssi_tangent_q" (by decide)
  have hfit := arm64_vkst_fit0 brepVkStImg_ok.size_lt
  have hra := arm64_vkst_ra_outside brepVkStImg.image.text.size
  have hplen : witVkstEllipseTangentPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkstEllipseTangentPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, _, _, hm4096⟩ :=
    arm64_vkst_exists_init_4096 witVkstEllipseTangentPayload hplen
      0x20000#64 (0x20000#64 + 128#64) (0x20000#64 + 256#64) (0x20000#64 + 288#64) 0#64 0#64
  have hmemFn : (⟨"brep_vkst_ssi_tangent_q", nativeSig vkstSsiTangentQNativeArgs, [i64],
      brep_vkst_ssi_tangent_q.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_ssi_tangent_q ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64_vkst_argsIn_4 ha0 ha1 ha2 ha3) hstack hm4096
    (fun _ hm => hm ▸ witVkstEllipseTangent_nativeSpec_ok 0x20000#64 (by decide) (by decide))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  exact ⟨off, s, st', R', hent, hoff, hstack, hsteps, hpc, hQ.1,
    arm64_vkst_sep_replace hMem' (fun _ h => h.2.1),
    hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2⟩

/-- 8. Concrete `X0 = 1#64` Steinmetz `CylX10 ∩ CylZ10` 4-step SSI march witness on Arm64. -/
theorem vkst_arm64_steinmetz_march_witness :
    let (_, pts, info) := vkstMarchSsiEval witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState) (R_w : Mem 64 → Prop),
      brepVkStImg.image.entry? "brep_vkst_march_ssi_segment" = some off ∧
      off < brepVkStImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkStImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkstRatPt3ArrayAt (0x20000#64 + 432#64) pts ⋆
         VkstRatPt3Slots (0x20000#64 + 432#64 + BitVec.ofNat 64 (32 * pts.length))
           (8 - pts.length) ⋆
         VkstMarchOutAt (0x20000#64 + 688#64) info ⋆ fun _ => True) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_w) ∧
      pts.length = 5 ∧ info.nPts = 5 ∧ info.stopReason = vkstStopMaxSteps := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkStImg_ok.entry_ok "brep_vkst_march_ssi_segment" (by decide)
  have hfit := arm64_vkst_fit0 brepVkStImg_ok.size_lt
  have hra := arm64_vkst_ra_outside brepVkStImg.image.text.size
  have hplen : witVkstSteinmetzMarchPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkstSteinmetzMarchPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, ha4, _, hm4096⟩ :=
    arm64_vkst_exists_init_4096 witVkstSteinmetzMarchPayload hplen
      0x20000#64 (0x20000#64 + 128#64) (0x20000#64 + 256#64)
      (0x20000#64 + 432#64) (0x20000#64 + 688#64) 0#64
  have hmemFn : (⟨"brep_vkst_march_ssi_segment", nativeSig vkstMarchSsiSegmentNativeArgs, [i64],
      brep_vkst_march_ssi_segment.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_march_ssi_segment ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := arm64_vkst_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hm4096
    (fun _ hm => hm ▸ witVkstSteinmetzMarch_nativeSpec_ok 0x20000#64 (by decide) (by decide))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkst_sep_extract hMem'
  exact ⟨off, s, st', R', hent, hoff, hstack, hsteps, hpc, hQ.1,
    arm64_vkst_sep_replace hMem' (fun _ h => h.2.1),
    hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2⟩

#assert_std3 vkst_arm64_eval_surf_grad_q_total
#assert_std3 vkst_arm64_ssi_tangent_q_total
#assert_std3 vkst_arm64_newton_project_step_total
#assert_std3 vkst_arm64_march_ssi_segment_total
#assert_std3 vkst_arm64_detect_branch_and_split_total
#assert_std3 vkst_arm64_fit_hermite_bezier_seg_total
#assert_std3 vkst_arm64_ellipse_tangent_witness
#assert_std3 vkst_arm64_steinmetz_march_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSsiTraceSoundness
