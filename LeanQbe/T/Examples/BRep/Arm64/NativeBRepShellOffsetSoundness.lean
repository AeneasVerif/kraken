/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepShellOffset
public import LeanQbe.T.Examples.BRep.Proofs.ShellOffsetCallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Soundness for Track G
  (`Arm64/NativeBRepShellOffsetSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Arm-XML `ByteSteps` theorems for ALL `6`
   exported symbols of `brepShOffImg.image` — proving termination at `ra` with **`X0 = 1#64`**
   (NEVER assumed as a hypothesis!) + exact output bytes in `st'.data.dmem` + exact
   `CReal³`/`CReal²` mathematical theorems directly from valid inputs & sufficient caller buffers:
   * `shoff_arm64_offset_analytic_surf_total`
   * `shoff_arm64_offset_csg_solid_total`
   * `shoff_arm64_offset_2d_wire_miter_total`
   * `shoff_arm64_shell_box_wall_cavities_total`
   * `shoff_arm64_draft_plane_face_total`
   * `shoff_arm64_draft_cyl_to_cone_total`
2. Two concrete `X0 = 1#64` non-vacuity Arm-XML `ByteSteps` execution witnesses:
   * `shoff_arm64_offset_surf_cyl_witness` (curved Cylinder offset)
   * `shoff_arm64_draft_cyl_to_cone_witness` (drafted Cylinder→Cone boss)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepShellOffsetSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.ShellOffset
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepShellOffset

private theorem arm64_shoff_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_shoff_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64ShOffByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64ShOffByteSemBridge : ByteSemBridge arm64ShOffByteSemOps where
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
  hBaseOfByteSteps := arm64_shoff_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_shoff_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_shoff_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64)
    (hent : brepShOffImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepShOffImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepShellOffsetUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepShOffImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepShOffImg.hosts baseAddr hfit
  let host := ImageCheck.imageHostOf brepShOffImg.core baseAddr
  have hnoLit := brepShOff_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepShellOffsetUnit brepShOffArm64Cert
    brepShellOffsetMod_checkAcyclic rfl host hL.1
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepShOffArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepShOffArm64Cert.bound_le_max fn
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
  exact arm64ShOffByteSemBridge.eventually_byte_of_eventually_host halign hL.2
    brepShOffImg_ok.size_lt hnoLit hra (fun st hp => hp.1) hevHost'

private theorem arm64_shoff_exists_init_4096 (payload : List UInt8)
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
`X0 = 1#64`, exact `ShoffSurfAt outPtr (shoffOffsetSurf sf tNum tDen)` in memory, preserved
`VkabSurfValid`, and exact `CReal³` normal-offset zero-set theorem across all 5 surfaces! -/
theorem shoff_arm64_offset_analytic_surf_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr tNum tDen outPtr : BitVec 64} {sf : VkabSurfModel} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64)
    (hent : brepShOffImg.image.entry? "brep_shoff_offset_analytic_surf" = some off)
    (hra : RaOutsideImage baseAddr brepShOffImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = tNum)
    (ha2 : (s.regs.getXReg .X2).toBitVec = tDen) (ha3 : (s.regs.getXReg .X3).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : ShoffOffsetSurfOk sf tNum.toInt tDen.toNat)
    (hRo : ∀ mR, R mR → ShoffSurfRoAt inPtr sf mR)
    (hmem : s.dmem =⋆ (ShoffSurfSlot outPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepShOffImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outS := shoffOffsetSurf sf tNum.toInt tDen.toNat
      (st'.data.dmem =⋆
        (ShoffSurfAt outPtr outS ⋆ R) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabSurfValid outS ∧
      ∀ (p n : Pt3),
        vkabSurfEvalReal sf p = (0 : CReal) → ShoffUnitNormal sf p n →
        let t := shoffOfInt tNum.toInt * (shoffOfNat tDen.toNat)⁻¹
        vkabSurfEvalReal outS (shoffAddScaled3 p t n) = (0 : CReal) := by
  have hmemFn : (⟨"brep_shoff_offset_analytic_surf", nativeSig shoffArgs4, [i64],
      brep_shoff_offset_analytic_surf.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_offset_analytic_surf ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64Machine.argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => shoffOffsetSurf_nativeSpec hInNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hV, hDist⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hV, hDist⟩

/-- **[EXPORT 2 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact offset CSG DAG in memory, preserved `VkabSolidDescValid`, and exact leaf
surface normal-offset theorem! -/
theorem shoff_arm64_offset_csg_solid_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr tNum tDen outPtr sPtr nPtr solPtr : BitVec 64}
    {sol : VkabSolidDescModel} {sCap nCap : Nat} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64)
    (hent : brepShOffImg.image.entry? "brep_shoff_offset_csg_solid" = some off)
    (hra : RaOutsideImage baseAddr brepShOffImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = tNum)
    (ha2 : (s.regs.getXReg .X2).toBitVec = tDen) (ha3 : (s.regs.getXReg .X3).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : ShoffOffsetCsgOk sol tNum.toInt tDen.toNat sCap nCap)
    (hRo : ∀ mR, R mR → ShoffSolidDescRoAt inPtr sol mR ∧
      ShoffCsgOutHdrRoAt outPtr sPtr nPtr solPtr sCap nCap mR)
    (hmem : s.dmem =⋆
      (ShoffCsgOutSlots sPtr nPtr solPtr sCap nCap ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepShOffImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outSol := shoffOffsetCsg sol tNum.toInt tDen.toNat
      (st'.data.dmem =⋆
        (ShoffCsgOutWritten sPtr nPtr solPtr outSol sCap nCap ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabSolidDescValid outSol ∧
      ∀ (i : Nat) (hi : i < sol.surfs.length) (p n : Pt3),
        let sf := sol.surfs[i]'hi
        vkabSurfEvalReal sf p = 0 → ShoffUnitNormal sf p n →
        vkabSurfEvalReal (outSol.surfs.getD i default)
          (shoffAddScaled3 p (shoffOfInt tNum.toInt * (shoffOfNat tDen.toNat)⁻¹) n) = 0 := by
  have hmemFn : (⟨"brep_shoff_offset_csg_solid", nativeSig shoffArgs4, [i64],
      brep_shoff_offset_csg_solid.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_offset_csg_solid ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64Machine.argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => shoffOffsetCsg_nativeSpec hInNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hV, hDist⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hV, hDist⟩

/-- **[EXPORT 3 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact 2D miter offset contour in memory, strict positive 128-bit area, exact `CReal²`
signed perpendicular distance `t` to BOTH incident edges, and strict edge non-inversion! -/
theorem shoff_arm64_offset_2d_wire_miter_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {segsPtr nSegs tNum tDen outPtr ptsPtr : BitVec 64}
    {segs : List ShoffWireSeg2DModel} {ptsCap : Nat} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64)
    (hent : brepShOffImg.image.entry? "brep_shoff_offset_2d_wire_miter" = some off)
    (hra : RaOutsideImage baseAddr brepShOffImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = segsPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = nSegs)
    (ha2 : (s.regs.getXReg .X2).toBitVec = tNum) (ha3 : (s.regs.getXReg .X3).toBitVec = tDen)
    (ha4 : (s.regs.getXReg .X4).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hSNe : segsPtr ≠ 0#64) (hONe : outPtr ≠ 0#64) (hnEq : nSegs.toNat = segs.length)
    (hOk : ShoffWireOffsetOk segs tNum.toInt tDen.toNat ptsCap)
    (hRo : ∀ mR, R mR → ShoffWireSegsRoAt segsPtr segs mR ∧
      ShoffWireOutHdrRoAt outPtr ptsPtr ptsCap mR)
    (hmem : s.dmem =⋆
      (ShoffWireOutSlots outPtr ptsPtr ptsCap ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepShOffImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let res := shoffOffsetWire2D segs tNum.toInt tDen.toNat
      (st'.data.dmem =⋆
        (ShoffWireOutWritten outPtr ptsPtr ptsCap res ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (0 : Int) < vkabI128Val res.area2 ∧
      ∀ (i : Nat) (hi : i < segs.length),
        let prev := if i = 0 then segs.length - 1 else i - 1
        let nxt := if i + 1 < segs.length then i + 1 else 0
        let qi := shoffWirePtReal (res.pts.getD i default)
        let qj := shoffWirePtReal (res.pts.getD nxt default)
        let t := shoffOfInt tNum.toInt * (shoffOfNat tDen.toNat)⁻¹
        shoffEdgeSignedDistReal (segs.getD prev default) qi = t ∧
        shoffEdgeSignedDistReal (segs[i]'hi) qi = t ∧
        (0 : CReal) <
          (qj.1 - qi.1) * shoffOfInt ((segs.getD nxt default).vx - (segs[i]'hi).vx) +
          (qj.2 - qi.2) * shoffOfInt ((segs.getD nxt default).vy - (segs[i]'hi).vy) := by
  have hmemFn : (⟨"brep_shoff_offset_2d_wire_miter", nativeSig shoffArgs5Wire, [i64],
      brep_shoff_offset_2d_wire_miter.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_offset_2d_wire_miter ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => shoffOffsetWire2D_nativeSpec hSNe hONe hnEq hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hArea, hMiter⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hArea, hMiter⟩

/-- **[EXPORT 4 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact `ShoffBoxShellOutAt outPtr (shoffShellBox inp)` in memory, exact volume
`V_shell = V_outer - V_inner > 0`, and strictly positive wall clearance! -/
theorem shoff_arm64_shell_box_wall_cavities_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr outPtr : BitVec 64} {inp : ShoffBoxShellInModel} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64)
    (hent : brepShOffImg.image.entry? "brep_shoff_shell_box_wall_cavities" = some off)
    (hra : RaOutsideImage baseAddr brepShOffImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64) (hOk : ShoffBoxShellOk inp)
    (hRo : ∀ mR, R mR → ShoffBoxShellInRoAt inPtr inp mR)
    (hmem : s.dmem =⋆ (ShoffWord64Slots outPtr 16 ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepShOffImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let o := shoffShellBox inp
      (st'.data.dmem =⋆
        (ShoffBoxShellOutAt outPtr o ⋆ R) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      o.volShell = o.volOuter - o.volInner ∧ 0 < o.volShell ∧ 0 < o.minWallClr := by
  have hmemFn : (⟨"brep_shoff_shell_box_wall_cavities", nativeSig shoffArgs2, [i64],
      brep_shoff_shell_box_wall_cavities.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_shell_box_wall_cavities ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => shoffShellBox_nativeSpec hInNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hVol, hPos, hClr⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hVol, hPos, hClr⟩

/-- **[EXPORT 5 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact drafted plane `ShoffSurfAt outPtr (shoffDraftPlane sf dr)`, exact `CReal³`
hinge-line incidence, and exact rational draft tangent `tan(α) = dNum / dDen`! -/
theorem shoff_arm64_draft_plane_face_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr drPtr outPtr : BitVec 64} {sf : VkabSurfModel} {dr : ShoffDraftSpecModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64)
    (hent : brepShOffImg.image.entry? "brep_shoff_draft_plane_face" = some off)
    (hra : RaOutsideImage baseAddr brepShOffImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = drPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hDrNe : drPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : ShoffDraftPlaneOk sf dr)
    (hRo : ∀ mR, R mR → ShoffSurfRoAt inPtr sf mR ∧ ShoffDraftSpecRoAt drPtr dr mR)
    (hmem : s.dmem =⋆ (ShoffSurfSlot outPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepShOffImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outS := shoffDraftPlane sf dr
      let h := shoffIsqrt (dr.dNum.natAbs * dr.dNum.natAbs + dr.dDen.natAbs * dr.dDen.natAbs)
      let invScOut := (shoffOfNat outS.frameScale)⁻¹
      let invPs := (shoffOfNat dr.pullS)⁻¹
      let nDraft : Pt3 :=
        (invScOut * shoffOfInt outS.wx, invScOut * shoffOfInt outS.wy,
         invScOut * shoffOfInt outS.wz)
      let dPull : Pt3 :=
        (invPs * shoffOfInt dr.pullX, invPs * shoffOfInt dr.pullY, invPs * shoffOfInt dr.pullZ)
      (st'.data.dmem =⋆
        (ShoffSurfAt outPtr outS ⋆ R) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabSurfValid outS ∧
      (∀ p : Pt3,
        vkabSurfEvalReal sf p = (0 : CReal) →
        shoffDot3 (p.1 - shoffOfInt dr.partX, p.2.1 - shoffOfInt dr.partY,
                   p.2.2 - shoffOfInt dr.partZ) dPull = (0 : CReal) →
        vkabSurfEvalReal outS p = (0 : CReal)) ∧
      shoffDot3 nDraft dPull * (shoffOfInt dr.dDen * (shoffOfNat h)⁻¹)⁻¹ =
        shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹ := by
  have hmemFn : (⟨"brep_shoff_draft_plane_face", nativeSig shoffArgs3, [i64],
      brep_shoff_draft_plane_face.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_draft_plane_face ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => shoffDraftPlane_nativeSpec hInNe hDrNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hV, hHinge, hSlope⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hV, hHinge, hSlope⟩

/-- **[EXPORT 6 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact drafted conical boss/hole `ShoffDraftConeOutAt` in memory, exact parting-plane
base circle incidence, and strictly positive linear frustum radius across `[hBot, hTop]`! -/
theorem shoff_arm64_draft_cyl_to_cone_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr drPtr hBot hTop outPtr : BitVec 64} {sf : VkabSurfModel} {dr : ShoffDraftSpecModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64)
    (hent : brepShOffImg.image.entry? "brep_shoff_draft_cyl_to_cone" = some off)
    (hra : RaOutsideImage baseAddr brepShOffImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = drPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = hBot) (ha3 : (s.regs.getXReg .X3).toBitVec = hTop)
    (ha4 : (s.regs.getXReg .X4).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hDrNe : drPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hOk : ShoffDraftCylToConeOk sf dr hBot.toInt hTop.toInt)
    (hRo : ∀ mR, R mR → ShoffSurfRoAt inPtr sf mR ∧ ShoffDraftSpecRoAt drPtr dr mR)
    (hmem : s.dmem =⋆ (ShoffDraftConeOutSlot outPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepShOffImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let out := shoffDraftCylToCone sf dr hBot.toInt hTop.toInt
      let invSc := (shoffOfNat sf.frameScale)⁻¹
      let u : Pt3 := (invSc * shoffOfInt sf.ux, invSc * shoffOfInt sf.uy, invSc * shoffOfInt sf.uz)
      let v : Pt3 := (invSc * shoffOfInt sf.vx, invSc * shoffOfInt sf.vy, invSc * shoffOfInt sf.vz)
      let w : Pt3 := (invSc * shoffOfInt sf.wx, invSc * shoffOfInt sf.wy, invSc * shoffOfInt sf.wz)
      let cPart : Pt3 := (shoffOfInt out.cPartX, shoffOfInt out.cPartY, shoffOfInt out.cPartZ)
      (st'.data.dmem =⋆
        (ShoffDraftConeOutAt outPtr out ⋆ R) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      VkabSurfValid out.cone ∧ (0 : Int) < out.rBotNum ∧ (0 : Int) < out.rTopNum ∧
      (∀ p : Pt3,
        let d : Pt3 := (p.1 - cPart.1, p.2.1 - cPart.2.1, p.2.2 - cPart.2.2)
        let x := shoffDot3 d u
        let y := shoffDot3 d v
        let h := shoffDot3 d w
        (h = 0 → x * x + y * y = shoffOfInt sf.r1 * shoffOfInt sf.r1 →
          vkabSurfEvalReal out.cone p = 0) ∧
        (vkabSurfEvalReal out.cone p = 0 ↔
          x * x + y * y =
            (shoffOfInt sf.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)) *
            (shoffOfInt sf.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)))) ∧
      (∀ h : CReal, shoffOfInt hBot.toInt ≤ h → h ≤ shoffOfInt hTop.toInt →
        (0 : CReal) < shoffOfInt sf.r1 - h * (shoffOfInt dr.dNum * (shoffOfInt dr.dDen)⁻¹)) := by
  have hmemFn : (⟨"brep_shoff_draft_cyl_to_cone", nativeSig shoffArgs5Draft, [i64],
      brep_shoff_draft_cyl_to_cone.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_draft_cyl_to_cone ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => shoffDraftCylToCone_nativeSpec hInNe hDrNe hOutNe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hV, hRb, hRt, hCirc, hPos⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hV, hRb, hRt, hCirc, hPos⟩

/-! ## 2. Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Execution Witnesses -/

/-- **Concrete Witness 1 (Curved Surface Offset, Arm64):** executes
`brep_shoff_offset_analytic_surf` on curved Cylinder `witShoffCyl` (`r1 = 6`, offset `+2/1`) from
a concrete Arm64 machine state, proving termination at `0x1234`, `X0 = 1#64`, valid offset
Cylinder (`r1' = 8`), and exact `CReal³` normal-offset zero-set identity! -/
theorem shoff_arm64_offset_surf_cyl_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepShOffImg.image.entry? "brep_shoff_offset_analytic_surf" = some off ∧
      off < brepShOffImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepShOffImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      VkabSurfValid (shoffOffsetSurf witShoffCyl 2 1) ∧
      ∀ (p n : Pt3),
        vkabSurfEvalReal witShoffCyl p = (0 : CReal) → ShoffUnitNormal witShoffCyl p n →
        let t := shoffOfInt 2 * (shoffOfNat 1)⁻¹
        vkabSurfEvalReal (shoffOffsetSurf witShoffCyl 2 1)
          (shoffAddScaled3 p t n) = (0 : CReal) := by
  obtain ⟨off, hent, hoff⟩ := brepShOffImg_ok.entry_ok "brep_shoff_offset_analytic_surf" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64 := by
    have hsz := brepShOffImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepShOffImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witShoffOffsetSurfPayload.length ≤ maxNativeArenaBytes := by
    rw [witShoffOffsetSurfPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, _, hstack, ha0, ha1, ha2, ha3, _, _, hm4096⟩ :=
    arm64_shoff_exists_init_4096 witShoffOffsetSurfPayload hplen
      0x20000#64 2#64 1#64 (0x20000#64 + 128#64) 0#64 0#64
  have hmemFn : (⟨"brep_shoff_offset_analytic_surf", nativeSig shoffArgs4, [i64],
      brep_shoff_offset_analytic_surf.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_offset_analytic_surf ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hWit := witShoffOffsetSurf_nativeSpec_ok 0x20000#64 (Or.inr rfl)
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64Machine.argsIn_4 ha0 ha1 ha2 ha3) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, hV, hDist⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hV, hDist⟩

/-- **Concrete Witness 2 (Drafted Cylinder→Cone Boss, Arm64):** executes
`brep_shoff_draft_cyl_to_cone` on cylindrical boss `witShoffDraftCyl` (`r1 = 10`, `tan α = 1/5`,
`h ∈ [0, 20]`) from a concrete Arm64 machine state, proving termination at `0x1234`, `X0 = 1#64`,
valid Cone, and strictly positive frustum radii `rBotNum > 0 ∧ rTopNum > 0`! -/
theorem shoff_arm64_draft_cyl_to_cone_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepShOffImg.image.entry? "brep_shoff_draft_cyl_to_cone" = some off ∧
      off < brepShOffImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepShOffImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let out := shoffDraftCylToCone witShoffDraftCyl witShoffDraftSpec 0 20
      VkabSurfValid out.cone ∧ (0 : Int) < out.rBotNum ∧ (0 : Int) < out.rTopNum := by
  obtain ⟨off, hent, hoff⟩ := brepShOffImg_ok.entry_ok "brep_shoff_draft_cyl_to_cone" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepShOffImg.image.text.size < 2 ^ 64 := by
    have hsz := brepShOffImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepShOffImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witShoffDraftCylPayload.length ≤ maxNativeArenaBytes := by
    rw [witShoffDraftCylPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, _, hstack, ha0, ha1, ha2, ha3, ha4, _, hm4096⟩ :=
    arm64_shoff_exists_init_4096 witShoffDraftCylPayload hplen
      0x20000#64 (0x20000#64 + 128#64) 0#64 20#64 (0x20000#64 + 208#64) 0#64
  have hmemFn : (⟨"brep_shoff_draft_cyl_to_cone", nativeSig shoffArgs5Draft, [i64],
      brep_shoff_draft_cyl_to_cone.body⟩ : Fn) ∈ brepShellOffsetUnit.mod.fns := by
    change brep_shoff_draft_cyl_to_cone ∈ brepShellOffsetMod.fns
    simp [brepShellOffsetMod, brepShellOffset_fns]
  have hWit := witShoffDraftCyl_nativeSpec_ok 0x20000#64 (Or.inr rfl)
  have hev := arm64_shoff_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, hV, hRb, hRt, _, _⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hV, hRb, hRt⟩

#assert_std3 shoff_arm64_offset_analytic_surf_total
#assert_std3 shoff_arm64_offset_csg_solid_total
#assert_std3 shoff_arm64_offset_2d_wire_miter_total
#assert_std3 shoff_arm64_shell_box_wall_cavities_total
#assert_std3 shoff_arm64_draft_plane_face_total
#assert_std3 shoff_arm64_draft_cyl_to_cone_total
#assert_std3 shoff_arm64_offset_surf_cyl_witness
#assert_std3 shoff_arm64_draft_cyl_to_cone_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepShellOffsetSoundness
