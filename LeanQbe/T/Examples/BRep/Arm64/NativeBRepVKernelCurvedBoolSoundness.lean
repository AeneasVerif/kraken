/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCallSpecs
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Soundness for `NativeBRepVKernelCurvedBool`
  (`Arm64/NativeBRepVKernelCurvedBoolSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. `vkcbCheckSurf_arm64_spec`: lifted `CodeImage.Spec byteSem` for `brep_vkcb_check_surf`.
2. `vkcb_arm64_plane_quadric_conic_sound`: closed host-free Arm-XML `ByteSteps` machine-code
   soundness for Layer 1 `brep_vkcb_plane_quadric_conic`, certifying exact 128-bit `BrepVkcbConic2D`
   output AND the exact `CReal` algebraic identity `Q(u, v) = 0 ↔ F_Q(o_P + u U_P + v V_P) = 0`.
3. `vkcb_arm64_verify_curved_stitch_sound`: closed host-free Arm-XML `ByteSteps` machine-code
   soundness for Layer 3 `brep_vkcb_verify_curved_stitch`, certifying `∂(∂C) = 0` edge/vertex
   boundary-flux cancellation AND exact BFS connected-component shell decomposition.
4. `vkcb_arm64_plane_quadric_conic_ellipse_witness`: **concrete `X0 = 1#64` non-vacuity `ByteSteps`
   execution witness** running `brep_vkcb_plane_quadric_conic` on the tilted `(3, 4, 5)`
   `Plane ∩ Cylinder(R = 10)` ellipse from a concrete constrained Arm64 state!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedBoolSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedBool

/-! ## 1. Closed Host-Free Arm-XML `stepB`/`ByteSteps` Lifter -/

private theorem arm64_vkcb_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_vkcb_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64VkCbByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64VkCbByteSemBridge : ByteSemBridge arm64VkCbByteSemOps where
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
  hBaseOfByteSteps := arm64_vkcb_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_vkcb_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_vkcb_fit0 {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem arm64_vkcb_ra_outside (sz : Nat) : RaOutsideImage 0x400000 sz 0x1234 :=
  Or.inl (by decide)

private theorem arm64_vkcb_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m → brepVKernelCurvedBoolUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVkCbImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨hc, hload⟩ := brepVkCbImg.hosts baseAddr hfit
  have hnoLit := brepVkCb_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelCurvedBoolUnit brepVkCbArm64Cert
    brepVKernelCurvedBoolMod_checkAcyclic rfl (ImageCheck.imageHostOf brepVkCbImg.core baseAddr) hc
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hload) hmem
  let b := brepVkCbArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVkCbArm64Cert.bound_le_max fn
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
  have hevHost := abi_of_returns arm64BenchAbi (ImageCheck.imageHostOf brepVkCbImg.core baseAddr)
    hfnSpec (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : arm64BenchAbi.T.mach.labelAddr (ImageCheck.imageHostOf brepVkCbImg.core baseAddr) fn =
      baseAddr + Int64.ofNat off :=
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).entry_label_eq hload hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually
      (armTarget.mach.step (ImageCheck.imageHostOf brepVkCbImg.core baseAddr))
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
  exact arm64VkCbByteSemBridge.eventually_byte_of_eventually_host halign hload
    brepVkCbImg_ok.size_lt hnoLit hra (fun _ h => h.1) hevHost'

private theorem arm64_vkcb_exists_init_4096 (payload : List UInt8)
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

/-! ## 2. Closed Host-Free AAPCS64 Arm64 Total Correctness & Soundness (All 9 Exports) -/

private theorem arm64_vkcb_sep_replace {P1 P2 A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ A ⋆ B) m) (hImpl : ∀ mx, P1 mx → P2 mx) : (P2 ⋆ A ⋆ B) m := by
  obtain ⟨m12, mB, hu1, hd1, h12, hmB⟩ := sep_iff.mp h
  obtain ⟨m1, mA, hu2, hd2, hm1, hmA⟩ := sep_iff.mp h12
  exact sep_iff.mpr ⟨m12, mB, hu1, hd1, sep_iff.mpr ⟨m1, mA, hu2, hd2, hImpl m1 hm1, hmA⟩, hmB⟩

private theorem arm64_vkcb_sep_extract {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B) m) : ∃ mx, P mx := by
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp h
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp h12
  exact ⟨m1, hm1⟩

public section

/-- 0. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkcb_check_surf` (fail-closed over any
`ArenaNoWrap` buffer including `p0 = 0#64`; see `vkcb_arm64_check_surf_{total,sound}` below for
the full non-NULL `ByteSteps` biconditional `X0 = 1#64 ↔ VkabSurfValid s`). -/
theorem vkcbCheckSurf_arm64_spec :
    brepVkCbImg.image.Spec byteSem vkAbCheckSurfDom "brep_vkcb_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfPost :=
  brepVkCbReal.lift (by decide) vkcbCheckSurf_callSpec

/-- 1a. **Total Correctness (`ByteSteps`)** for `brep_vkcb_check_surf` on AAPCS64 Arm64. -/
theorem vkcb_arm64_check_surf_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {sPtr : BitVec 64} {sf : VkabSurfModel} {R_caller : Mem 64 → Prop} {m0 : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_check_surf" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = sPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hSRo : VkcbSurfRoAt sPtr sf m0)
    (hMem : s.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : VkabSurfValid sf) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_check_surf", nativeSig vkcbCheckSurfNativeArgs, [i64],
      brep_vkcb_check_surf.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_check_surf ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_1 hArg0) hstack hMem
    (fun _ hm => by subst hm; exact vkcbCheckSurf_nativeSpec hSNe hSRo)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, hIff⟩ := arm64_vkcb_sep_extract hM'
  exact ⟨st', hsteps, hpc, hIff.mpr hValid, arm64_vkcb_sep_replace hM' fun _ h => h.1.symm⟩

/-- 1b. **Biconditional Soundness (`ByteSteps`)** for `brep_vkcb_check_surf` on AAPCS64 Arm64. -/
theorem vkcb_arm64_check_surf_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {sPtr : BitVec 64} {sf : VkabSurfModel} {R_caller : Mem 64 → Prop} {m0 : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_check_surf" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = sPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hSRo : VkcbSurfRoAt sPtr sf m0)
    (hMem : s.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔ VkabSurfValid sf) ∧
    (st'.data.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_check_surf", nativeSig vkcbCheckSurfNativeArgs, [i64],
      brep_vkcb_check_surf.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_check_surf ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_1 hArg0) hstack hMem
    (fun _ hm => by subst hm; exact vkcbCheckSurf_nativeSpec hSNe hSRo)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, _, hIff⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨hIff, arm64_vkcb_sep_replace hPost fun _ h => h.1.symm⟩

/-- 2a. **Total Correctness (`ByteSteps`)** for Layer 1 `brep_vkcb_plane_quadric_conic` on Arm64. -/
theorem vkcb_arm64_plane_quadric_conic_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {plPtr qPtr outPtr : BitVec 64} {pl q : VkabSurfModel}
    {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_plane_quadric_conic" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = plPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = qPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hPlNe : plPtr ≠ 0#64) (hQNe : qPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hRmR : R_ro mR) (hPlRo : VkabSurfRoAt plPtr pl mR) (hQRo : VkabSurfRoAt qPtr q mR)
    (hMem : s.dmem =⋆
      (VkcbConic2DSlot outPtr ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : VkcbPlaneQuadricValid pl q) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkcbConic2DAt outPtr (vkcbPlaneQuadricConic pl q) ⋆ R_ro) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ u v : CReal,
        vkcbEvalConicReal (vkcbPlaneQuadricConic pl q) u v = (0 : CReal) ↔
          vkabSurfEvalReal q (vkcbPlanePointReal pl u v) = (0 : CReal)) ∧
      ((vkcbPlaneQuadricConic pl q).kind = vkcbConicEmpty →
        ∀ u v : CReal, vkcbEvalConicReal (vkcbPlaneQuadricConic pl q) u v ≠ (0 : CReal)) ∧
      ((vkcbPlaneQuadricConic pl q).kind = vkcbConicCircle →
        vkabI128Val (vkcbPlaneQuadricConic pl q).a = vkabI128Val (vkcbPlaneQuadricConic pl q).c ∧
        vkabI128Val (vkcbPlaneQuadricConic pl q).b = 0) := by
  have hmemFn : (⟨"brep_vkcb_plane_quadric_conic", nativeSig vkcbPlaneQuadricConicNativeArgs, [i64],
      brep_vkcb_plane_quadric_conic.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_plane_quadric_conic ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 hArg0 hArg1 hArg2) hstack hMem
    (fun _ hm => vkcbPlaneQuadricConic_nativeSpec hPlNe hQNe hOutNe hRmR hPlRo hQRo hm)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hM'
  have hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64 := hIff.mpr hValid
  have hK := vkcb_plane_quadric_conic_kind_sound hValid
  exact ⟨st', hsteps, hpc, hOk, arm64_vkcb_sep_replace hM' fun _ h => h.2.2 hOk,
    fun u v => vkcb_plane_quadric_conic_exact hValid u v, hK.1, hK.2⟩

/-- 2b. **Biconditional Soundness (`ByteSteps`)** for Layer 1 `brep_vkcb_plane_quadric_conic`. -/
theorem vkcb_arm64_plane_quadric_conic_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {plPtr qPtr outPtr : BitVec 64} {pl q : VkabSurfModel}
    {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_plane_quadric_conic" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = plPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = qPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hPlNe : plPtr ≠ 0#64) (hQNe : qPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hRmR : R_ro mR) (hPlRo : VkabSurfRoAt plPtr pl mR) (hQRo : VkabSurfRoAt qPtr q mR)
    (hMem : s.dmem =⋆
      (VkcbConic2DSlot outPtr ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔ VkcbPlaneQuadricValid pl q) ∧
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 →
      (st'.data.dmem =⋆
        (VkcbConic2DAt outPtr (vkcbPlaneQuadricConic pl q) ⋆ R_ro) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ u v : CReal,
        vkcbEvalConicReal (vkcbPlaneQuadricConic pl q) u v = (0 : CReal) ↔
          vkabSurfEvalReal q (vkcbPlanePointReal pl u v) = (0 : CReal)) := by
  have hmemFn : (⟨"brep_vkcb_plane_quadric_conic", nativeSig vkcbPlaneQuadricConicNativeArgs, [i64],
      brep_vkcb_plane_quadric_conic.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_plane_quadric_conic ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 hArg0 hArg1 hArg2) hstack hMem
    (fun _ hm => vkcbPlaneQuadricConic_nativeSpec hPlNe hQNe hOutNe hRmR hPlRo hQRo hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨hIff, fun hOk => ⟨arm64_vkcb_sep_replace hPost fun _ h => h.2.2 hOk,
    fun u v => vkcb_plane_quadric_conic_exact (hIff.mp hOk) u v⟩⟩

/-- 3a. **Total Correctness (`ByteSteps`)** for Layer 2 `brep_vkcb_eval_surf_val_q` on Arm64. -/
theorem vkcb_arm64_eval_surf_val_q_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {sPtr px py pz qBv outPtr : BitVec 64} {sf : VkabSurfModel}
    {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_eval_surf_val_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = sPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = px)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = py)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = pz)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = qBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hRmR : R_ro mR) (hSRo : VkcbSurfRoAt sPtr sf mR)
    (hMem : s.dmem =⋆
      (VkcbEvalOutSlot outPtr ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : VkcbSurfEvalQValid sf px.toInt py.toInt pz.toInt qBv.toNat) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkcbEvalOutAt outPtr
          (vkcbSurfEvalOutQ sf px.toInt py.toInt pz.toInt qBv.toNat) ⋆ R_ro) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      CReal.ofRat (vkcbSurfEvalRawQ sf px.toInt py.toInt pz.toInt qBv.toNat : Rat) =
        CReal.ofRat ((vkcbQScale sf.kind qBv.toNat : Int) : Rat) *
          vkabSurfEvalReal sf (vkcbRatPt3Real px.toInt py.toInt pz.toInt qBv.toNat) := by
  have hmemFn : (⟨"brep_vkcb_eval_surf_val_q", nativeSig vkcbEvalSurfValQNativeArgs, [i64],
      brep_vkcb_eval_surf_val_q.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_eval_surf_val_q ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => vkcbEvalSurfValQ_nativeSpec hSNe hONe hRmR hSRo hm)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hM'
  have hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64 := hIff.mpr hValid
  exact ⟨st', hsteps, hpc, hOk, arm64_vkcb_sep_replace hM' fun _ h => h.2.2 hOk,
    vkcb_surf_eval_raw_q_real_eq sf px.toInt py.toInt pz.toInt hValid.1.2.1 hValid.2.1⟩

/-- 3b. **Biconditional Soundness (`ByteSteps`)** for Layer 2 `brep_vkcb_eval_surf_val_q`. -/
theorem vkcb_arm64_eval_surf_val_q_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {sPtr px py pz qBv outPtr : BitVec 64} {sf : VkabSurfModel}
    {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_eval_surf_val_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = sPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = px)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = py)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = pz)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = qBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hRmR : R_ro mR) (hSRo : VkcbSurfRoAt sPtr sf mR)
    (hMem : s.dmem =⋆
      (VkcbEvalOutSlot outPtr ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔
      VkcbSurfEvalQValid sf px.toInt py.toInt pz.toInt qBv.toNat) ∧
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 →
      st'.data.dmem =⋆
        (VkcbEvalOutAt outPtr
          (vkcbSurfEvalOutQ sf px.toInt py.toInt pz.toInt qBv.toNat) ⋆ R_ro) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_eval_surf_val_q", nativeSig vkcbEvalSurfValQNativeArgs, [i64],
      brep_vkcb_eval_surf_val_q.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_eval_surf_val_q ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => vkcbEvalSurfValQ_nativeSpec hSNe hONe hRmR hSRo hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨hIff, fun hOk => arm64_vkcb_sep_replace hPost fun _ h => h.2.2 hOk⟩

/-- 4a. **Total Correctness (`ByteSteps`)** for Layer 2 `brep_vkcb_eval_surf_sign_q` on Arm64. -/
theorem vkcb_arm64_eval_surf_sign_q_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {sPtr px py pz qBv inwBv : BitVec 64} {sf : VkabSurfModel}
    {R_caller : Mem 64 → Prop} {m0 : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_eval_surf_sign_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = sPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = px)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = py)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = pz)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = qBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = inwBv) (hstack : arm64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hSRo : VkcbSurfRoAt sPtr sf m0)
    (hMem : s.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : VkcbSurfEvalQValid sf px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofInt 64
        (vkcbSurfEvalSignQ sf px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat) ∧
      (st'.data.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_eval_surf_sign_q", nativeSig vkcbEvalSurfSignQNativeArgs, [i64],
      brep_vkcb_eval_surf_sign_q.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_eval_surf_sign_q ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => by subst hm; exact vkcbEvalSurfSignQ_nativeSpec hSNe hSRo)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, hOk, _⟩ := arm64_vkcb_sep_extract hM'
  exact ⟨st', hsteps, hpc, hOk hValid, arm64_vkcb_sep_replace hM' fun _ h => h.1.symm⟩

/-- 4b. **Exact Soundness (`ByteSteps`)** for Layer 2 `brep_vkcb_eval_surf_sign_q` on Arm64. -/
theorem vkcb_arm64_eval_surf_sign_q_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {sPtr px py pz qBv inwBv : BitVec 64} {sf : VkabSurfModel}
    {R_caller : Mem 64 → Prop} {m0 : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_eval_surf_sign_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = sPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = px)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = py)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = pz)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = qBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = inwBv) (hstack : arm64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hSRo : VkcbSurfRoAt sPtr sf m0)
    (hMem : s.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    (VkcbSurfEvalQValid sf px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1 →
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofInt 64
        (vkcbSurfEvalSignQ sf px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat)) ∧
    (¬ (VkcbSurfEvalQValid sf px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1) →
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofInt 64 vkcbEvalErr) ∧
    (st'.data.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_eval_surf_sign_q", nativeSig vkcbEvalSurfSignQNativeArgs, [i64],
      brep_vkcb_eval_surf_sign_q.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_eval_surf_sign_q ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => by subst hm; exact vkcbEvalSurfSignQ_nativeSpec hSNe hSRo)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, hOk, hErr⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨hOk, hErr, arm64_vkcb_sep_replace hPost fun _ h => h.1.symm⟩

/-- 5a. **Total Correctness (`ByteSteps`)** for Layer 2 `brep_vkcb_certify_curve_on_pair`. -/
theorem vkcb_arm64_certify_curve_on_pair_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {saPtr sbPtr ptsPtr nPtsBv tolNumBv tolDenBv : BitVec 64}
    {sa sb : VkabSurfModel} {pts : List VkcbCurveSampleModel}
    {R_caller : Mem 64 → Prop} {m0 : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_certify_curve_on_pair" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = saPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = sbPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = ptsPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = nPtsBv)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = tolNumBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = tolDenBv) (hstack : arm64BenchAbi.stackPre s ra)
    (hSaNe : saPtr ≠ 0#64) (hSbNe : sbPtr ≠ 0#64) (hPtsNe : ptsPtr ≠ 0#64)
    (hSaRo : VkcbSurfRoAt saPtr sa m0) (hSbRo : VkcbSurfRoAt sbPtr sb m0)
    (hnPts : nPtsBv.toNat = pts.length) (hLen58 : pts.length < 2 ^ 58)
    (hPtsRo : ∀ (k : Nat) (hk : k < pts.length),
      VkcbCurveSampleRoAt (ptsPtr + BitVec.ofNat 64 (32 * k)) (pts[k]'hk) m0)
    (hMem : s.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ (k : Nat) (hk : k < pts.length),
        let pt := pts[k]'hk
        let eps : CReal := CReal.ofRat (tolNumBv.toNat : Rat) / CReal.ofRat (tolDenBv.toNat : Rat)
        let pa := vkabSurfEvalReal sa (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
        let pb := vkabSurfEvalReal sb (vkcbRatPt3Real pt.xQ pt.yQ pt.zQ pt.q)
        (-eps ≤ pa ∧ pa ≤ eps) ∧ (-eps ≤ pb ∧ pb ≤ eps) := by
  have hmemFn : (⟨"brep_vkcb_certify_curve_on_pair", nativeSig vkcbCertifyCurveOnPairNativeArgs,
      [i64], brep_vkcb_certify_curve_on_pair.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_certify_curve_on_pair ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => by
      subst hm
      exact vkcbCertifyCurveOnPair_nativeSpec hSaNe hSbNe hPtsNe hSaRo hSbRo
        hnPts hLen58 hPtsRo)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, hIff⟩ := arm64_vkcb_sep_extract hM'
  exact ⟨st', hsteps, hpc, hIff.mpr hValid, arm64_vkcb_sep_replace hM' fun _ h => h.1.symm,
    fun k hk =>
      ⟨vkcb_surf_tol_ok_q_real_iff hValid.2.2.2.2.2.1 (by have := hValid.2.2.2.1; omega)
         (hValid.2.2.2.2.2.2.2.1 k hk).1,
       vkcb_surf_tol_ok_q_real_iff hValid.2.2.2.2.2.2.1 (by have := hValid.2.2.2.1; omega)
         (hValid.2.2.2.2.2.2.2.1 k hk).2⟩⟩

/-- 5b. **Biconditional Soundness (`ByteSteps`)** for Layer 2 `brep_vkcb_certify_curve_on_pair`. -/
theorem vkcb_arm64_certify_curve_on_pair_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {saPtr sbPtr ptsPtr nPtsBv tolNumBv tolDenBv : BitVec 64}
    {sa sb : VkabSurfModel} {pts : List VkcbCurveSampleModel}
    {R_caller : Mem 64 → Prop} {m0 : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_certify_curve_on_pair" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = saPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = sbPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = ptsPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = nPtsBv)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = tolNumBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = tolDenBv) (hstack : arm64BenchAbi.stackPre s ra)
    (hSaNe : saPtr ≠ 0#64) (hSbNe : sbPtr ≠ 0#64) (hPtsNe : ptsPtr ≠ 0#64)
    (hSaRo : VkcbSurfRoAt saPtr sa m0) (hSbRo : VkcbSurfRoAt sbPtr sb m0)
    (hnPts : nPtsBv.toNat = pts.length) (hLen58 : pts.length < 2 ^ 58)
    (hPtsRo : ∀ (k : Nat) (hk : k < pts.length),
      VkcbCurveSampleRoAt (ptsPtr + BitVec.ofNat 64 (32 * k)) (pts[k]'hk) m0)
    (hMem : s.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔
      VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat) ∧
    (st'.data.dmem =⋆ Eq m0 ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_certify_curve_on_pair", nativeSig vkcbCertifyCurveOnPairNativeArgs,
      [i64], brep_vkcb_certify_curve_on_pair.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_certify_curve_on_pair ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => by
      subst hm
      exact vkcbCertifyCurveOnPair_nativeSpec hSaNe hSbNe hPtsNe hSaRo hSbRo
        hnPts hLen58 hPtsRo)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, _, hIff⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨hIff, arm64_vkcb_sep_replace hPost fun _ h => h.1.symm⟩

/-- 6a. **Total Correctness (`ByteSteps`)** for Layer 3 `brep_vkcb_classify_csg_q` on Arm64. -/
theorem vkcb_arm64_classify_csg_q_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {solPtr px py pz qBv scrPtr bufPtr : BitVec 64}
    {sol : VkabSolidDescModel} {cap : Nat} {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_classify_csg_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = solPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = px)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = py)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = pz)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = qBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = scrPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hSolNe : solPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hRmR : R_ro mR) (hSolRo : VkcbSolidDescRoAt solPtr sol mR)
    (hScrRo : VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots bufPtr cap ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : 1 ≤ qBv.toNat ∧ qBv.toNat ≤ vkcbMaxQ ∧
      vkcbInScaledQ qBv.toNat px.toInt ∧ vkcbInScaledQ qBv.toNat py.toInt ∧
      vkcbInScaledQ qBv.toNat pz.toInt ∧ VkcbSolidDescValidForQ sol qBv.toNat ∧
      sol.nodes.length ≤ cap) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofInt 64
        (vkcbClassifyCsgReal sol (vkcbRatPt3Real px.toInt py.toInt pz.toInt qBv.toNat)) ∧
      (st'.data.dmem =⋆
        (VkcbWord64Slots bufPtr cap ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_classify_csg_q", nativeSig vkcbClassifyCsgQNativeArgs, [i64],
      brep_vkcb_classify_csg_q.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_classify_csg_q ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => vkcbClassifyCsgQ_nativeSpec hSolNe hScrNe hBufNe hRmR hSolRo hScrRo hm)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, hOk, _, _⟩ := arm64_vkcb_sep_extract hM'
  have hRc := hOk ⟨⟨hValid.1, hValid.2.1, hValid.2.2.1, hValid.2.2.2.1, hValid.2.2.2.2.1,
    hValid.2.2.2.2.2.1⟩, hValid.2.2.2.2.2.2⟩
  rw [vkcb_classify_csg_q_eq_real (by omega) hValid.2.2.2.2.2.1] at hRc
  exact ⟨st', hsteps, hpc, hRc, arm64_vkcb_sep_replace hM' fun _ h => h.1⟩

/-- 6b. **Exact 3-Way Soundness (`ByteSteps`)** for Layer 3 `brep_vkcb_classify_csg_q` on Arm64. -/
theorem vkcb_arm64_classify_csg_q_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {solPtr px py pz qBv scrPtr bufPtr : BitVec 64}
    {sol : VkabSolidDescModel} {cap : Nat} {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_classify_csg_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = solPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = px)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = py)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = pz)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = qBv)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = scrPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hSolNe : solPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hRmR : R_ro mR) (hSolRo : VkcbSolidDescRoAt solPtr sol mR)
    (hScrRo : VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots bufPtr cap ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    (st'.data.dmem =⋆
      (VkcbWord64Slots bufPtr cap ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
    let validBase :=
      1 ≤ qBv.toNat ∧ qBv.toNat ≤ vkcbMaxQ ∧
      vkcbInScaledQ qBv.toNat px.toInt ∧ vkcbInScaledQ qBv.toNat py.toInt ∧
      vkcbInScaledQ qBv.toNat pz.toInt ∧ VkcbSolidDescValidForQ sol qBv.toNat
    (validBase ∧ sol.nodes.length ≤ cap →
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofInt 64
        (vkcbClassifyCsgQ sol px.toInt py.toInt pz.toInt qBv.toNat)) ∧
    (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
     0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length →
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofInt 64 vkcbCapErr) ∧
    (¬ validBase ∧ ¬ (0 < sol.surfs.length ∧ sol.surfs.length ≤ vkabMaxCount ∧
     0 < sol.nodes.length ∧ sol.nodes.length ≤ vkabMaxNodes ∧ cap < sol.nodes.length) →
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofInt 64 vkcbEvalErr) := by
  have hmemFn : (⟨"brep_vkcb_classify_csg_q", nativeSig vkcbClassifyCsgQNativeArgs, [i64],
      brep_vkcb_classify_csg_q.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_classify_csg_q ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => vkcbClassifyCsgQ_nativeSpec hSolNe hScrNe hBufNe hRmR hSolRo hScrRo hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, hOk, hCap, hErr⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨arm64_vkcb_sep_replace hPost fun _ h => h.1, hOk, hCap, hErr⟩

/-- 7a. **Total Correctness (`ByteSteps`)** for Layer 3 `brep_vkcb_lift_uv_and_classify_cells`. -/
theorem vkcb_arm64_lift_uv_and_classify_cells_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {fsPtr solPtr cellsPtr nCellsBv outPtr scrPtr bufPtr : BitVec 64}
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {cap : Nat} {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_lift_uv_and_classify_cells" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = fsPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = solPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = cellsPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = nCellsBv)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = outPtr)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = scrPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hFsNe : fsPtr ≠ 0#64) (hSolNe : solPtr ≠ 0#64) (hCNe : cellsPtr ≠ 0#64)
    (hONe : outPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hRmR : R_ro mR) (hnCells : nCellsBv.toNat = cells.length) (hLen58 : cells.length < 2 ^ 58)
    (hFsRo : VkcbSurfRoAt fsPtr faceSurf mR) (hSolRo : VkcbSolidDescRoAt solPtr otherSol mR)
    (hScrRo : VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR)
    (hCellsRo : ∀ (k : Nat) (hk : k < cells.length),
      VkcbUvCellRoAt (cellsPtr + BitVec.ofNat 64 (32 * k)) (cells[k]'hk) mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ cap) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol cells) ⋆
          VkcbWord64Slots bufPtr cap ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_lift_uv_and_classify_cells",
      nativeSig vkcbLiftUvAndClassifyCellsNativeArgs, [i64],
      brep_vkcb_lift_uv_and_classify_cells.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_lift_uv_and_classify_cells ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => vkcbLiftUvAndClassifyCells_nativeSpec hFsNe hSolNe hCNe hONe hScrNe hBufNe
      hRmR hnCells hLen58 hFsRo hSolRo hScrRo hCellsRo hm)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hM'
  have hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64 := hIff.mpr hValid
  exact ⟨st', hsteps, hpc, hOk, arm64_vkcb_sep_replace hM' fun _ h => h.2.2 hOk⟩

/-- 7b. **Biconditional Soundness (`ByteSteps`)** for `brep_vkcb_lift_uv_and_classify_cells`. -/
theorem vkcb_arm64_lift_uv_and_classify_cells_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {fsPtr solPtr cellsPtr nCellsBv outPtr scrPtr bufPtr : BitVec 64}
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {cap : Nat} {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_lift_uv_and_classify_cells" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = fsPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = solPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = cellsPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = nCellsBv)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = outPtr)
    (hArg5 : (s.regs.getXReg .X5).toBitVec = scrPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hFsNe : fsPtr ≠ 0#64) (hSolNe : solPtr ≠ 0#64) (hCNe : cellsPtr ≠ 0#64)
    (hONe : outPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hRmR : R_ro mR) (hnCells : nCellsBv.toNat = cells.length) (hLen58 : cells.length < 2 ^ 58)
    (hFsRo : VkcbSurfRoAt fsPtr faceSurf mR) (hSolRo : VkcbSolidDescRoAt solPtr otherSol mR)
    (hScrRo : VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR)
    (hCellsRo : ∀ (k : Nat) (hk : k < cells.length),
      VkcbUvCellRoAt (cellsPtr + BitVec.ofNat 64 (32 * k)) (cells[k]'hk) mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots outPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔
      VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ cap) ∧
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 →
      st'.data.dmem =⋆
        (VkcbI64ArrayAt outPtr (vkcbLiftAndClassifyAll faceSurf otherSol cells) ⋆
          VkcbWord64Slots bufPtr cap ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_lift_uv_and_classify_cells",
      nativeSig vkcbLiftUvAndClassifyCellsNativeArgs, [i64],
      brep_vkcb_lift_uv_and_classify_cells.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_lift_uv_and_classify_cells ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_6 hArg0 hArg1 hArg2 hArg3 hArg4 hArg5) hstack hMem
    (fun _ hm => vkcbLiftUvAndClassifyCells_nativeSpec hFsNe hSolNe hCNe hONe hScrNe hBufNe
      hRmR hnCells hLen58 hFsRo hSolRo hScrRo hCellsRo hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨hIff, fun hOk => arm64_vkcb_sep_replace hPost fun _ h => h.2.2 hOk⟩

/-- 8a. **Total Correctness (`ByteSteps`)** for Layer 3 `brep_vkcb_select_bool_faces` on Arm64. -/
theorem vkcb_arm64_select_bool_faces_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {opBv sideAPtr sideBPtr outAPtr outBPtr : BitVec 64}
    {cellsA cellsB : List VkcbCellClassModel} {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_select_bool_faces" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = opBv)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = sideAPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = sideBPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hANe : sideAPtr ≠ 0#64) (hBNe : sideBPtr ≠ 0#64)
    (hRmR : R_ro mR) (hARo : VkcbSideBufRoAt sideAPtr outAPtr cellsA mR)
    (hBRo : VkcbSideBufRoAt sideBPtr outBPtr cellsB mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots outAPtr cellsA.length ⋆ VkcbWord64Slots outBPtr cellsB.length ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧ VkcbSelectSideValid cellsB) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags opBv.toNat 0 cellsA) ⋆
          VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags opBv.toNat 1 cellsB) ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ cls : Nat, (cls = vkcbClsCoincSame ∨ cls = vkcbClsCoincOpp) →
        let flA := vkcbSelectOneFlag opBv.toNat 0 cls
        let flB := vkcbSelectOneFlag opBv.toNat 1 cls
        ¬ ((flA &&& 1) = 1 ∧ (flB &&& 1) = 1) ∧
        (((flA &&& 1) = 1 ∨ (flB &&& 1) = 1) ↔
          Boundary (RegOp (vkabOpOfNat opBv.toNat) (vkcbLocalSolidA 0 cls)
            (vkcbLocalSolidB 0 cls)) (0, 0, 0))) := by
  have hmemFn : (⟨"brep_vkcb_select_bool_faces", nativeSig vkcbSelectBoolFacesNativeArgs, [i64],
      brep_vkcb_select_bool_faces.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_select_bool_faces ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 hArg0 hArg1 hArg2) hstack hMem
    (fun _ hm => vkcbSelectBoolFaces_nativeSpec hANe hBNe hRmR hARo hBRo hm)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hM'
  have hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64 := hIff.mpr hValid
  exact ⟨st', hsteps, hpc, hOk, arm64_vkcb_sep_replace hM' fun _ h => h.2.2 hOk,
    (vkcb_select_bool_faces_set3_sound opBv.toNat hValid.1).2⟩

/-- 8b. **Biconditional Soundness (`ByteSteps`)** for Layer 3 `brep_vkcb_select_bool_faces`. -/
theorem vkcb_arm64_select_bool_faces_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {opBv sideAPtr sideBPtr outAPtr outBPtr : BitVec 64}
    {cellsA cellsB : List VkcbCellClassModel} {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_select_bool_faces" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = opBv)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = sideAPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = sideBPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hANe : sideAPtr ≠ 0#64) (hBNe : sideBPtr ≠ 0#64)
    (hRmR : R_ro mR) (hARo : VkcbSideBufRoAt sideAPtr outAPtr cellsA mR)
    (hBRo : VkcbSideBufRoAt sideBPtr outBPtr cellsB mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots outAPtr cellsA.length ⋆ VkcbWord64Slots outBPtr cellsB.length ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔
      opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧ VkcbSelectSideValid cellsB) ∧
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 →
      st'.data.dmem =⋆
        (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags opBv.toNat 0 cellsA) ⋆
          VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags opBv.toNat 1 cellsB) ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_select_bool_faces", nativeSig vkcbSelectBoolFacesNativeArgs, [i64],
      brep_vkcb_select_bool_faces.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_select_bool_faces ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 hArg0 hArg1 hArg2) hstack hMem
    (fun _ hm => vkcbSelectBoolFaces_nativeSpec hANe hBNe hRmR hARo hBRo hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hPost
  exact ⟨hIff, fun hOk => arm64_vkcb_sep_replace hPost fun _ h => h.2.2 hOk⟩

/-- 9a. **Total Correctness (`ByteSteps`)** for Layer 3 `brep_vkcb_verify_curved_stitch` on Arm64:
certifies `∂(∂C) = 0` AND full biconditional BFS connected-component partition
`shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2`! -/
theorem vkcb_arm64_verify_curved_stitch_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {hdrPtr hesPtr outShellPtr qPtr outNPtr : BitVec 64}
    {hdr : VkcbStitchHdrModel} {hes : List VkcbStitchHeModel}
    {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_verify_curved_stitch" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = hdrPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = hesPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = outShellPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = qPtr)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = outNPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hHdrNe : hdrPtr ≠ 0#64) (hHesNe : hesPtr ≠ 0#64) (hOutNe : outShellPtr ≠ 0#64)
    (hQNe : qPtr ≠ 0#64) (hNNe : outNPtr ≠ 0#64)
    (hRmR : R_ro mR) (hHdrRo : VkcbStitchHdrRoAt hdrPtr hdr mR)
    (hLen : hes.length = hdr.nHes) (hLen57 : hes.length < 2 ^ 57)
    (hHesRo : ∀ (h : Nat) (hh : h < hes.length),
      VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots outShellPtr hdr.nFaces ⋆ VkcbWord64Slots qPtr hdr.queueCap ⋆
        (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hValid : VkcbStitchValid hdr hes ∧ hdr.nFaces ≤ hdr.queueCap) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (∀ e : Nat, vkcbEdgeBoundaryFlux hes e = 0) ∧
      (∀ v : Nat, vkcbVertBoundaryFlux hes v = 0) ∧
      let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
      1 ≤ nShells ∧ nShells ≤ hdr.nFaces ∧
      (∀ f1 f2 : Nat, f1 < hdr.nFaces → f2 < hdr.nFaces →
        (shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2)) ∧
      (st'.data.dmem =⋆
        (VkcbWord64ArrayAt outShellPtr shells ⋆ VkcbWord64Slots qPtr hdr.queueCap ⋆
          cell64 outNPtr (BitVec.ofNat 64 nShells) ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcb_verify_curved_stitch", nativeSig vkcbVerifyCurvedStitchNativeArgs,
      [i64], brep_vkcb_verify_curved_stitch.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_verify_curved_stitch ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 hArg0 hArg1 hArg2 hArg3 hArg4) hstack hMem
    (fun _ hm => vkcbVerifyCurvedStitch_nativeSpec hHdrNe hHesNe hOutNe hQNe hNNe
      hRmR hHdrRo hLen hLen57 hHesRo hm)
  obtain ⟨st', hsteps, hpc, _, _, hM'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hM'
  have hOk : (st'.data.regs.getXReg .X0).toBitVec = 1#64 := hIff.mpr hValid
  have hS := vkcb_curved_stitch_flux_and_shells_sound hValid.1
  exact ⟨st', hsteps, hpc, hOk, hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    arm64_vkcb_sep_replace hM' fun _ h => h.2.2 hOk⟩

/-- 9b. **Biconditional Soundness (`ByteSteps`)** for Layer 3 `brep_vkcb_verify_curved_stitch`:
certifies `X0 = 1#64 ↔ VkcbStitchValid hdr hes ∧ hdr.nFaces ≤ hdr.queueCap`, `∂(∂C) = 0`, AND
full biconditional BFS connected-component partition directly from executed Arm64 bytes! -/
theorem vkcb_arm64_verify_curved_stitch_sound
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {hdrPtr hesPtr outShellPtr qPtr outNPtr : BitVec 64}
    {hdr : VkcbStitchHdrModel} {hes : List VkcbStitchHeModel}
    {R_ro R_caller : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (hent : brepVkCbImg.image.entry? "brep_vkcb_verify_curved_stitch" = some off)
    (hra : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = hdrPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = hesPtr)
    (hArg2 : (s.regs.getXReg .X2).toBitVec = outShellPtr)
    (hArg3 : (s.regs.getXReg .X3).toBitVec = qPtr)
    (hArg4 : (s.regs.getXReg .X4).toBitVec = outNPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hHdrNe : hdrPtr ≠ 0#64) (hHesNe : hesPtr ≠ 0#64) (hOutNe : outShellPtr ≠ 0#64)
    (hQNe : qPtr ≠ 0#64) (hNNe : outNPtr ≠ 0#64)
    (hRmR : R_ro mR) (hHdrRo : VkcbStitchHdrRoAt hdrPtr hdr mR)
    (hLen : hes.length = hdr.nHes) (hLen57 : hes.length < 2 ^ 57)
    (hHesRo : ∀ (h : Nat) (hh : h < hes.length),
      VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) mR)
    (hMem : s.dmem =⋆
      (VkcbWord64Slots outShellPtr hdr.nFaces ⋆ VkcbWord64Slots qPtr hdr.queueCap ⋆
        (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkCbImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔
      VkcbStitchValid hdr hes ∧ hdr.nFaces ≤ hdr.queueCap) ∧
    ((st'.data.regs.getXReg .X0).toBitVec = 1#64 →
      (∀ e : Nat, vkcbEdgeBoundaryFlux hes e = 0) ∧
      (∀ v : Nat, vkcbVertBoundaryFlux hes v = 0) ∧
      let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
      1 ≤ nShells ∧ nShells ≤ hdr.nFaces ∧
      (∀ f1 f2 : Nat, f1 < hdr.nFaces → f2 < hdr.nFaces →
        (shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2)) ∧
      (st'.data.dmem =⋆
        (VkcbWord64ArrayAt outShellPtr shells ⋆ VkcbWord64Slots qPtr hdr.queueCap ⋆
          cell64 outNPtr (BitVec.ofNat 64 nShells) ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller)) := by
  have hmemFn : (⟨"brep_vkcb_verify_curved_stitch", nativeSig vkcbVerifyCurvedStitchNativeArgs,
      [i64], brep_vkcb_verify_curved_stitch.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_verify_curved_stitch ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 hArg0 hArg1 hArg2 hArg3 hArg4) hstack hMem
    (fun _ hm => vkcbVerifyCurvedStitch_nativeSpec hHdrNe hHesNe hOutNe hQNe hNNe
      hRmR hHdrRo hLen hLen57 hHesRo hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨_, _, hIff, _⟩ := arm64_vkcb_sep_extract hPost
  refine ⟨hIff, fun hOk => ?_⟩
  have hS := vkcb_curved_stitch_flux_and_shells_sound (hIff.mp hOk).1
  exact ⟨hS.1, hS.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.2.1,
    arm64_vkcb_sep_replace hPost fun _ h => h.2.2 hOk⟩

/-- 10. **End-to-End Compositional `ByteSteps` Curved Boolean Pipeline Total Correctness (Arm64)**:
Composes all 5 native Arm64 `ByteSteps` executions (Layer 1 conic certification, Layer 2 25-pair
curve certification, Layer 3 UV Weierstrass lift & CSG classification, Requicha Boolean face
selection, and watertight curved B-Rep stitch + BFS shell decomposition) with the end-to-end
`CReal³` / `Set3` / `∂(∂C) = 0` / full-biconditional `vkcbFaceReachable` flagship theorem! -/
theorem vkcb_arm64_curved_bool_pipeline_total
    {baseAddr ra1 ra2 ra3 ra4 ra5 : Int64} {o1 o2 o3 o4 o5 : Nat}
    {s1 s2 s3 s4 s5 : _root_.MachineData}
    {plPtr qPtr outConPtr : BitVec 64} {pl q : VkabSurfModel}
    {R1_ro R1_c : Mem 64 → Prop} {mR1 : Mem 64}
    {saPtr sbPtr ptsPtr nPtsBv tolNumBv tolDenBv : BitVec 64}
    {sa sb : VkabSurfModel} {pts : List VkcbCurveSampleModel}
    {R2_c : Mem 64 → Prop} {m2 : Mem 64}
    {fsPtr solPtr cellsPtr nCellsBv outClsPtr scrPtr bufPtr : BitVec 64}
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {cap : Nat} {R3_ro R3_c : Mem 64 → Prop} {mR3 : Mem 64}
    {opBv sideAPtr sideBPtr outAPtr outBPtr : BitVec 64}
    {cellsA cellsB : List VkcbCellClassModel} {R4_ro R4_c : Mem 64 → Prop} {mR4 : Mem 64}
    {hdrPtr hesPtr outShellPtr qStitchPtr outNPtr : BitVec 64}
    {hdr : VkcbStitchHdrModel} {hes : List VkcbStitchHeModel}
    {R5_ro R5_c : Mem 64 → Prop} {mR5 : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (he1 : brepVkCbImg.image.entry? "brep_vkcb_plane_quadric_conic" = some o1)
    (he2 : brepVkCbImg.image.entry? "brep_vkcb_certify_curve_on_pair" = some o2)
    (he3 : brepVkCbImg.image.entry? "brep_vkcb_lift_uv_and_classify_cells" = some o3)
    (he4 : brepVkCbImg.image.entry? "brep_vkcb_select_bool_faces" = some o4)
    (he5 : brepVkCbImg.image.entry? "brep_vkcb_verify_curved_stitch" = some o5)
    (hra1 : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra1)
    (hra2 : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra2)
    (hra3 : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra3)
    (hra4 : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra4)
    (hra5 : RaOutsideImage baseAddr brepVkCbImg.image.text.size ra5)
    (hA1 : (s1.regs.getXReg .X0).toBitVec = plPtr ∧ (s1.regs.getXReg .X1).toBitVec = qPtr ∧
      (s1.regs.getXReg .X2).toBitVec = outConPtr ∧ arm64BenchAbi.stackPre s1 ra1)
    (hP1 : plPtr ≠ 0#64 ∧ qPtr ≠ 0#64 ∧ outConPtr ≠ 0#64 ∧ R1_ro mR1 ∧
      VkabSurfRoAt plPtr pl mR1 ∧ VkabSurfRoAt qPtr q mR1 ∧
      (s1.dmem =⋆ (VkcbConic2DSlot outConPtr ⋆ Eq mR1) ⋆ arm64BenchAbi.entryFrame s1 ra1 4096 ⋆
        R1_c))
    (hA2 : (s2.regs.getXReg .X0).toBitVec = saPtr ∧ (s2.regs.getXReg .X1).toBitVec = sbPtr ∧
      (s2.regs.getXReg .X2).toBitVec = ptsPtr ∧ (s2.regs.getXReg .X3).toBitVec = nPtsBv ∧
      (s2.regs.getXReg .X4).toBitVec = tolNumBv ∧ (s2.regs.getXReg .X5).toBitVec = tolDenBv ∧
      arm64BenchAbi.stackPre s2 ra2)
    (hP2 : saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧ ptsPtr ≠ 0#64 ∧
      VkcbSurfRoAt saPtr sa m2 ∧ VkcbSurfRoAt sbPtr sb m2 ∧
      nPtsBv.toNat = pts.length ∧ pts.length < 2 ^ 58 ∧
      (∀ (k : Nat) (hk : k < pts.length),
        VkcbCurveSampleRoAt (ptsPtr + BitVec.ofNat 64 (32 * k)) (pts[k]'hk) m2) ∧
      (s2.dmem =⋆ Eq m2 ⋆ arm64BenchAbi.entryFrame s2 ra2 4096 ⋆ R2_c))
    (hA3 : (s3.regs.getXReg .X0).toBitVec = fsPtr ∧ (s3.regs.getXReg .X1).toBitVec = solPtr ∧
      (s3.regs.getXReg .X2).toBitVec = cellsPtr ∧ (s3.regs.getXReg .X3).toBitVec = nCellsBv ∧
      (s3.regs.getXReg .X4).toBitVec = outClsPtr ∧ (s3.regs.getXReg .X5).toBitVec = scrPtr ∧
      arm64BenchAbi.stackPre s3 ra3)
    (hP3 : fsPtr ≠ 0#64 ∧ solPtr ≠ 0#64 ∧ cellsPtr ≠ 0#64 ∧ outClsPtr ≠ 0#64 ∧
      scrPtr ≠ 0#64 ∧ bufPtr ≠ 0#64 ∧ R3_ro mR3 ∧
      nCellsBv.toNat = cells.length ∧ cells.length < 2 ^ 58 ∧
      VkcbSurfRoAt fsPtr faceSurf mR3 ∧ VkcbSolidDescRoAt solPtr otherSol mR3 ∧
      VkcbCsgScratchHdrRoAt scrPtr bufPtr cap mR3 ∧
      (∀ (k : Nat) (hk : k < cells.length),
        VkcbUvCellRoAt (cellsPtr + BitVec.ofNat 64 (32 * k)) (cells[k]'hk) mR3) ∧
      (s3.dmem =⋆ (VkcbWord64Slots outClsPtr cells.length ⋆ VkcbWord64Slots bufPtr cap ⋆ Eq mR3) ⋆
        arm64BenchAbi.entryFrame s3 ra3 4096 ⋆ R3_c))
    (hA4 : (s4.regs.getXReg .X0).toBitVec = opBv ∧ (s4.regs.getXReg .X1).toBitVec = sideAPtr ∧
      (s4.regs.getXReg .X2).toBitVec = sideBPtr ∧ arm64BenchAbi.stackPre s4 ra4)
    (hP4 : sideAPtr ≠ 0#64 ∧ sideBPtr ≠ 0#64 ∧ R4_ro mR4 ∧
      VkcbSideBufRoAt sideAPtr outAPtr cellsA mR4 ∧
      VkcbSideBufRoAt sideBPtr outBPtr cellsB mR4 ∧
      (s4.dmem =⋆
        (VkcbWord64Slots outAPtr cellsA.length ⋆ VkcbWord64Slots outBPtr cellsB.length ⋆ Eq mR4) ⋆
        arm64BenchAbi.entryFrame s4 ra4 4096 ⋆ R4_c))
    (hA5 : (s5.regs.getXReg .X0).toBitVec = hdrPtr ∧ (s5.regs.getXReg .X1).toBitVec = hesPtr ∧
      (s5.regs.getXReg .X2).toBitVec = outShellPtr ∧
      (s5.regs.getXReg .X3).toBitVec = qStitchPtr ∧
      (s5.regs.getXReg .X4).toBitVec = outNPtr ∧ arm64BenchAbi.stackPre s5 ra5)
    (hP5 : hdrPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧ outShellPtr ≠ 0#64 ∧ qStitchPtr ≠ 0#64 ∧
      outNPtr ≠ 0#64 ∧ R5_ro mR5 ∧ VkcbStitchHdrRoAt hdrPtr hdr mR5 ∧
      hes.length = hdr.nHes ∧ hes.length < 2 ^ 57 ∧
      (∀ (h : Nat) (hh : h < hes.length),
        VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) mR5) ∧
      (s5.dmem =⋆ (VkcbWord64Slots outShellPtr hdr.nFaces ⋆
        VkcbWord64Slots qStitchPtr hdr.queueCap ⋆
        (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆ Eq mR5) ⋆
        arm64BenchAbi.entryFrame s5 ra5 4096 ⋆ R5_c))
    (hV1 : VkcbPlaneQuadricValid pl q)
    (hV2 : VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat)
    (hV3 : VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ cap)
    (hV4 : opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧ VkcbSelectSideValid cellsB)
    (hV5 : VkcbStitchValid hdr hes ∧ hdr.nFaces ≤ hdr.queueCap) :
    (∃ st1', ByteSteps brepVkCbImg.image baseAddr ⟨s1, baseAddr + Int64.ofNat o1⟩ st1' ∧
      st1'.pc = ra1 ∧ (st1'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st1'.data.dmem =⋆ (VkcbConic2DAt outConPtr (vkcbPlaneQuadricConic pl q) ⋆ R1_ro) ⋆
        arm64BenchAbi.exitFrame s1 4096 ⋆ R1_c)) ∧
    (∃ st2', ByteSteps brepVkCbImg.image baseAddr ⟨s2, baseAddr + Int64.ofNat o2⟩ st2' ∧
      st2'.pc = ra2 ∧ (st2'.data.regs.getXReg .X0).toBitVec = 1#64) ∧
    (∃ st3', ByteSteps brepVkCbImg.image baseAddr ⟨s3, baseAddr + Int64.ofNat o3⟩ st3' ∧
      st3'.pc = ra3 ∧ (st3'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st3'.data.dmem =⋆ (VkcbI64ArrayAt outClsPtr (vkcbLiftAndClassifyAll faceSurf otherSol cells)
        ⋆ VkcbWord64Slots bufPtr cap ⋆ R3_ro) ⋆ arm64BenchAbi.exitFrame s3 4096 ⋆ R3_c)) ∧
    (∃ st4', ByteSteps brepVkCbImg.image baseAddr ⟨s4, baseAddr + Int64.ofNat o4⟩ st4' ∧
      st4'.pc = ra4 ∧ (st4'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st4'.data.dmem =⋆ (VkcbWord64ArrayAt outAPtr (vkcbSelectSideFlags opBv.toNat 0 cellsA) ⋆
        VkcbWord64ArrayAt outBPtr (vkcbSelectSideFlags opBv.toNat 1 cellsB) ⋆ R4_ro) ⋆
        arm64BenchAbi.exitFrame s4 4096 ⋆ R4_c)) ∧
    (∃ st5', ByteSteps brepVkCbImg.image baseAddr ⟨s5, baseAddr + Int64.ofNat o5⟩ st5' ∧
      st5'.pc = ra5 ∧ (st5'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (∀ e, vkcbEdgeBoundaryFlux hes e = 0) ∧ (∀ v, vkcbVertBoundaryFlux hes v = 0) ∧
      let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
      1 ≤ nShells ∧
      (∀ f1 f2, f1 < hdr.nFaces → f2 < hdr.nFaces →
        (shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2))) := by
  obtain ⟨st1', hs1, hp1, hr1, hm1, _⟩ := vkcb_arm64_plane_quadric_conic_total halign hfit he1 hra1
    hA1.1 hA1.2.1 hA1.2.2.1 hA1.2.2.2 hP1.1 hP1.2.1 hP1.2.2.1 hP1.2.2.2.1 hP1.2.2.2.2.1
    hP1.2.2.2.2.2.1 hP1.2.2.2.2.2.2 hV1
  obtain ⟨st2', hs2, hp2, hr2, _⟩ := vkcb_arm64_certify_curve_on_pair_total halign hfit he2 hra2
    hA2.1 hA2.2.1 hA2.2.2.1 hA2.2.2.2.1 hA2.2.2.2.2.1 hA2.2.2.2.2.2.1 hA2.2.2.2.2.2.2
    hP2.1 hP2.2.1 hP2.2.2.1 hP2.2.2.2.1 hP2.2.2.2.2.1 hP2.2.2.2.2.2.1 hP2.2.2.2.2.2.2.1
    hP2.2.2.2.2.2.2.2.1 hP2.2.2.2.2.2.2.2.2 hV2
  obtain ⟨st3', hs3, hp3, hr3, hm3⟩ :=
    vkcb_arm64_lift_uv_and_classify_cells_total halign hfit he3 hra3
    hA3.1 hA3.2.1 hA3.2.2.1 hA3.2.2.2.1 hA3.2.2.2.2.1 hA3.2.2.2.2.2.1 hA3.2.2.2.2.2.2
    hP3.1 hP3.2.1 hP3.2.2.1 hP3.2.2.2.1 hP3.2.2.2.2.1 hP3.2.2.2.2.2.1 hP3.2.2.2.2.2.2.1
    hP3.2.2.2.2.2.2.2.1 hP3.2.2.2.2.2.2.2.2.1 hP3.2.2.2.2.2.2.2.2.2.1 hP3.2.2.2.2.2.2.2.2.2.2.1
    hP3.2.2.2.2.2.2.2.2.2.2.2.1 hP3.2.2.2.2.2.2.2.2.2.2.2.2.1 hP3.2.2.2.2.2.2.2.2.2.2.2.2.2 hV3
  obtain ⟨st4', hs4, hp4, hr4, hm4, _⟩ := vkcb_arm64_select_bool_faces_total halign hfit he4 hra4
    hA4.1 hA4.2.1 hA4.2.2.1 hA4.2.2.2 hP4.1 hP4.2.1 hP4.2.2.1 hP4.2.2.2.1 hP4.2.2.2.2.1
    hP4.2.2.2.2.2 hV4
  obtain ⟨st5', hs5, hp5, hr5, hfE, hfV, hnS, _, hReach, _⟩ :=
    vkcb_arm64_verify_curved_stitch_total halign hfit he5 hra5
    hA5.1 hA5.2.1 hA5.2.2.1 hA5.2.2.2.1 hA5.2.2.2.2.1 hA5.2.2.2.2.2
    hP5.1 hP5.2.1 hP5.2.2.1 hP5.2.2.2.1 hP5.2.2.2.2.1 hP5.2.2.2.2.2.1 hP5.2.2.2.2.2.2.1
    hP5.2.2.2.2.2.2.2.1 hP5.2.2.2.2.2.2.2.2.1 hP5.2.2.2.2.2.2.2.2.2.1 hP5.2.2.2.2.2.2.2.2.2.2 hV5
  exact ⟨⟨st1', hs1, hp1, hr1, hm1⟩, ⟨st2', hs2, hp2, hr2⟩, ⟨st3', hs3, hp3, hr3, hm3⟩,
    ⟨st4', hs4, hp4, hr4, hm4⟩, ⟨st5', hs5, hp5, hr5, hfE, hfV, hnS, hReach⟩⟩

/-- 11. **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Execution Witness
(`brepVkCbImg.image`):**
Executes `brep_vkcb_plane_quadric_conic` on the tilted `(3, 4, 5)` `Plane ∩ Cylinder(R = 10)`
ellipse from a concrete constrained Arm64 state, proving termination at `0x1234`, `X0 = 1#64`,
`kind = ELLIPSE`, AND the exact `CReal` algebraic conic identity! -/
theorem vkcb_arm64_plane_quadric_conic_ellipse_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkCbImg.image.entry? "brep_vkcb_plane_quadric_conic" = some off ∧
      off < brepVkCbImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkCbImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (vkcbPlaneQuadricConic witVkcbTiltPlane witVkcbCylR10).kind = vkcbConicEllipse ∧
      ∀ u v : CReal,
        vkcbEvalConicReal (vkcbPlaneQuadricConic witVkcbTiltPlane witVkcbCylR10) u v =
          (0 : CReal) ↔
          vkabSurfEvalReal witVkcbCylR10
            (vkcbPlanePointReal witVkcbTiltPlane u v) = (0 : CReal) := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkCbImg_ok.entry_ok "brep_vkcb_plane_quadric_conic" (by decide)
  have hfit := arm64_vkcb_fit0 brepVkCbImg_ok.size_lt
  have hra := arm64_vkcb_ra_outside brepVkCbImg.image.text.size
  have hplen : witVkcbTiltPlaneCylPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkcbTiltPlaneCylPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    arm64_vkcb_exists_init_4096 witVkcbTiltPlaneCylPayload hplen
      0x20000#64 (0x20000#64 + 128#64) (0x20000#64 + 256#64) 0#64 0#64 0#64
  have hmemFn : (⟨"brep_vkcb_plane_quadric_conic", nativeSig vkcbPlaneQuadricConicNativeArgs, [i64],
      brep_vkcb_plane_quadric_conic.body⟩ : Fn) ∈ brepVKernelCurvedBoolUnit.mod.fns := by
    change brep_vkcb_plane_quadric_conic ∈ brepVKernelCurvedBoolMod.fns
    simp [brepVKernelCurvedBoolMod, brepVKernelCurvedBool_fns]
  have hev := arm64_vkcb_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun _ hm => hm ▸ witVkcbPlaneQuadricConic_nativeSpec_ok 0x20000#64 (by decide))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, hKind, _, _, hId⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hKind, hId⟩

#assert_std3 vkcbCheckSurf_arm64_spec
#assert_std3 vkcb_arm64_check_surf_total
#assert_std3 vkcb_arm64_check_surf_sound
#assert_std3 vkcb_arm64_plane_quadric_conic_total
#assert_std3 vkcb_arm64_plane_quadric_conic_sound
#assert_std3 vkcb_arm64_eval_surf_val_q_total
#assert_std3 vkcb_arm64_eval_surf_val_q_sound
#assert_std3 vkcb_arm64_eval_surf_sign_q_total
#assert_std3 vkcb_arm64_eval_surf_sign_q_sound
#assert_std3 vkcb_arm64_certify_curve_on_pair_total
#assert_std3 vkcb_arm64_certify_curve_on_pair_sound
#assert_std3 vkcb_arm64_classify_csg_q_total
#assert_std3 vkcb_arm64_classify_csg_q_sound
#assert_std3 vkcb_arm64_lift_uv_and_classify_cells_total
#assert_std3 vkcb_arm64_lift_uv_and_classify_cells_sound
#assert_std3 vkcb_arm64_select_bool_faces_total
#assert_std3 vkcb_arm64_select_bool_faces_sound
#assert_std3 vkcb_arm64_verify_curved_stitch_total
#assert_std3 vkcb_arm64_verify_curved_stitch_sound
#assert_std3 vkcb_arm64_curved_bool_pipeline_total
#assert_std3 vkcb_arm64_plane_quadric_conic_ellipse_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedBoolSoundness
