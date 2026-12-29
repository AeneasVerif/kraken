/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportCallSpecs
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Soundness (`NativeBRepStepImport`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Arm-XML `ByteSteps` theorems for ALL `7`
   exported symbols of `brepStepImportImg.image` — proving termination at `ra` with **`X0 = 1#64`**
   (NEVER assumed as a hypothesis!) + exact parsed output bytes in `st'.data.dmem` + exact
   mathematical soundness (`StepImpIndexValid`, `StepImpSceneValid`):
   * `stepImp_arm64_parse_fixed_s6_total`
   * `stepImp_arm64_index_entities_total`
   * `stepImp_arm64_parse_point3_total`
   * `stepImp_arm64_parse_ax2_total`
   * `stepImp_arm64_parse_surface_total`
   * `stepImp_arm64_parse_edge_curve_total`
   * `stepImp_arm64_extract_scene_total`
2. Concrete `X0 = 1#64` non-vacuity Arm-XML `ByteSteps` execution witnesses:
   * `stepImp_arm64_parse_fixed_witness`: parses `"-1.250000e1"` → `-12500000` (`-12.5` mm in `S6`)
   * `stepImp_arm64_index_canonical_witness`: indexes the 103-byte 1-entity `CARTESIAN_POINT`
     ISO 10303-21 STEP file (`witStepImpCanonBytes`) → `out_count = 1`, `StepImpIndexValid`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepImportSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepImport

private theorem arm64_si_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_si_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64SiByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64SiByteSemBridge : ByteSemBridge arm64SiByteSemOps where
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
  hBaseOfByteSteps := arm64_si_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_si_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_si_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepStepImportUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepStepImportUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepStepImportImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepStepImportImg.hosts baseAddr hfit
  let host := ImageCheck.imageHostOf brepStepImportImg.core baseAddr
  have hnoLit := brepStepImport_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepStepImportUnit brepStepImportArm64Cert
    brepStepImportMod_checkAcyclic rfl host hL.1
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepStepImportArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepStepImportArm64Cert.bound_le_max fn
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
  exact arm64SiByteSemBridge.eventually_byte_of_eventually_host halign hL.2
    brepStepImportImg_ok.size_lt hnoLit hra (fun st hp => hp.1) hevHost'

private theorem arm64_si_exists_init_4096 (payload : List UInt8)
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

/-! ## 1. Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Theorems (All `7` Exports) -/

public section

/-- **[EXPORT 1 Arm64 Total Correctness]** `brep_stepimp_parse_fixed_s6`: exact pure-GPR ISO
10303-21 real literal parsing into signed `S6` (`10^-6` mm) with `X0 = 1#64`. -/
theorem stepImp_arm64_parse_fixed_s6_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {bufPtr lenBv posBv outValPtr outEndPtr : BitVec 64}
    {raw : List UInt8} {v : Int} {en : Nat} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? "brep_stepimp_parse_fixed_s6" = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = bufPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = lenBv)
    (ha2 : (s.regs.getXReg .X2).toBitVec = posBv)
    (ha3 : (s.regs.getXReg .X3).toBitVec = outValPtr)
    (ha4 : (s.regs.getXReg .X4).toBitVec = outEndPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hBufNe : bufPtr ≠ 0#64) (hValNe : outValPtr ≠ 0#64) (hEndNe : outEndPtr ≠ 0#64)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hPosLt : posBv.toNat < raw.length)
    (hOk : stepImpParseFixedS6Core raw posBv.toNat = some (v, en))
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hmem : s.dmem =⋆ (stepImpSlot64 outValPtr ⋆ stepImpSlot64 outEndPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepStepImportImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (cell64 outValPtr (BitVec.ofInt 64 v) ⋆
         cell64 outEndPtr (BitVec.ofNat 64 en) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_stepimp_parse_fixed_s6", nativeSig siArgs5, [i64],
      brep_stepimp_parse_fixed_s6.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_parse_fixed_s6 ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => stepImpParseFixedS6_nativeSpec hBufNe hValNe hEndNe hLen hMax hPosLt hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩⟩

/-- **[EXPORT 2 Arm64 Total Correctness]** `brep_stepimp_index_entities`: linear ISO 10303-21
framing validation & sorted entity indexing with `X0 = 1#64` and `StepImpIndexValid`. -/
theorem stepImp_arm64_index_entities_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {bufPtr lenBv entsPtr capBv outCntPtr : BitVec 64}
    {raw : List UInt8} {ws : List (BitVec 32)} {ents : List StepImpEntModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? "brep_stepimp_index_entities" = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = bufPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = lenBv)
    (ha2 : (s.regs.getXReg .X2).toBitVec = entsPtr)
    (ha3 : (s.regs.getXReg .X3).toBitVec = capBv)
    (ha4 : (s.regs.getXReg .X4).toBitVec = outCntPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hBufNe : bufPtr ≠ 0#64) (hOutNe : outCntPtr ≠ 0#64)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hCapMax : capBv.toNat ≤ stepImpMaxEnts) (hEntsNe : capBv.toNat > 0 → entsPtr ≠ 0#64)
    (hWsLen : ws.length = 4 * capBv.toNat)
    (hOk : stepImpIndexEntitiesPure raw capBv.toNat = .ok ents)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hmem : s.dmem =⋆ (stepImpSlot64 outCntPtr ⋆ array (t := i32) entsPtr ws ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepStepImportImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (∃ ws', ws'.length = 4 * capBv.toNat ∧ stepImpEntsOfWords ws' ents.length = ents ∧
        (st'.data.dmem =⋆
          (cell64 outCntPtr (BitVec.ofNat 64 ents.length) ⋆
           array (t := i32) entsPtr ws' ⋆ R) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_caller)) ∧
      StepImpIndexValid raw ents ∧ ents.length ≤ capBv.toNat ∧
      (∀ id i, stepImpFindEntity ents id = some i ↔
        i < ents.length ∧ (ents.getD i default).entityId = id) := by
  have hmemFn : (⟨"brep_stepimp_index_entities", nativeSig siArgs5, [i64],
      brep_stepimp_index_entities.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_index_entities ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => stepImpIndexEntities_nativeSpec hBufNe hOutNe hLen hMax hCapMax hEntsNe
      hWsLen hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, ⟨ws', hWL, hEW, hOut⟩, hIV, hLe, hLk⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    ⟨ws', hWL, hEW,
      sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩⟩,
    hIV, hLe, hLk⟩

/-- **[EXPORT 3 Arm64 Total Correctness]** `brep_stepimp_parse_point3`: parses
`CARTESIAN_POINT`/`DIRECTION` into exact 24-byte `S6` triple with `X0 = 1#64`. -/
theorem stepImp_arm64_parse_point3_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {bufPtr lenBv offBv outPtr : BitVec 64}
    {raw : List UInt8} {v : StepImpVec3Model} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? "brep_stepimp_parse_point3" = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = bufPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = lenBv)
    (ha2 : (s.regs.getXReg .X2).toBitVec = offBv) (ha3 : (s.regs.getXReg .X3).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hBufNe : bufPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hLen : lenBv.toNat = raw.length) (hMax : raw.length ≤ stepImpMaxLen)
    (hOffLt : offBv.toNat < raw.length)
    (hOk : stepImpParsePoint3Pure raw offBv.toNat = some v)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hmem : s.dmem =⋆ (region outPtr 24 ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepStepImportImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆ (StepImpVec3At outPtr v ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_stepimp_parse_point3", nativeSig siArgs4, [i64],
      brep_stepimp_parse_point3.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_parse_point3 ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hArgs4 : armTarget.ArgsIn (as := [i64, i64, i64, i64])
      (bufPtr, lenBv, offBv, outPtr, ()) s :=
    ⟨_, rfl, .cons ⟨by decide, by dsimp only [get_reg]; exact ha0⟩
      (.cons ⟨by decide, by dsimp only [get_reg]; exact ha1⟩
        (.cons ⟨by decide, by dsimp only [get_reg]; exact ha2⟩
          (.cons ⟨by decide, by dsimp only [get_reg]; exact ha3⟩ .nil)))⟩
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    hArgs4 hstack hmem
    (fun _ hm => stepImpParsePoint3_nativeSpec hBufNe hOutNe hLen hMax hOffLt hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩⟩

/-- **[EXPORT 4 Arm64 Total Correctness]** `brep_stepimp_parse_ax2`: resolves
`AXIS2_PLACEMENT_3D` into exact 72-byte `StepImpAx2At` with `X0 = 1#64`. -/
theorem stepImp_arm64_parse_ax2_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {ax : StepImpAx2Model}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? "brep_stepimp_parse_ax2" = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = idxPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = eidBv)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hOutNe : outPtr ≠ 0#64) (hWrap : outPtr.toNat + 72 < 2 ^ 64)
    (hOk : stepImpParseAx2Pure raw ents eidBv.toNat = some ax)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hmem : s.dmem =⋆ (region outPtr 72 ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepStepImportImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆ (StepImpAx2At outPtr ax ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_stepimp_parse_ax2", nativeSig siArgs3, [i64],
      brep_stepimp_parse_ax2.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_parse_ax2 ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => stepImpParseAx2_nativeSpec hOutNe hWrap hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩⟩

/-- **[EXPORT 5 Arm64 Total Correctness]** `brep_stepimp_parse_surface`: resolves all 6 surface
kinds into exact 104-byte `StepImpSurfAt` with `X0 = 1#64`. -/
theorem stepImp_arm64_parse_surface_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {surf : StepImpSurfModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? "brep_stepimp_parse_surface" = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = idxPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = eidBv)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hOutNe : outPtr ≠ 0#64) (hWrap : outPtr.toNat + 104 < 2 ^ 64)
    (hOk : stepImpParseSurfPure raw ents eidBv.toNat = some surf)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hmem : s.dmem =⋆ (region outPtr 104 ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepStepImportImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆ (StepImpSurfAt outPtr surf ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_stepimp_parse_surface", nativeSig siArgs3, [i64],
      brep_stepimp_parse_surface.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_parse_surface ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => stepImpParseSurface_nativeSpec hOutNe hWrap hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩⟩

/-- **[EXPORT 6 Arm64 Total Correctness]** `brep_stepimp_parse_edge_curve`: resolves `EDGE_CURVE`
(including `SURFACE_CURVE` unwrapping) into exact 160-byte `StepImpEdgeAt` with `X0 = 1#64`. -/
theorem stepImp_arm64_parse_edge_curve_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {idxPtr eidBv outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {ed : StepImpEdgeModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? "brep_stepimp_parse_edge_curve" = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = idxPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = eidBv)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hOutNe : outPtr ≠ 0#64) (hWrap : outPtr.toNat + 160 < 2 ^ 64)
    (hOk : stepImpParseEdgeCurvePure raw ents eidBv.toNat = some ed)
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hmem : s.dmem =⋆ (region outPtr 160 ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepStepImportImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆ (StepImpEdgeAt outPtr ed ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_stepimp_parse_edge_curve", nativeSig siArgs3, [i64],
      brep_stepimp_parse_edge_curve.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_parse_edge_curve ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => stepImpParseEdgeCurve_nativeSpec hOutNe hWrap hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩⟩

/-- **[EXPORT 7 Arm64 Total Correctness]** `brep_stepimp_extract_scene`: top-level scene
extraction with `X0 = 1#64`, exact populated `StepImpSceneOutAt`, and `StepImpSceneValid`. -/
theorem stepImp_arm64_extract_scene_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {idxPtr outPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    {ptrs : StepImpScenePtrs} {caps : StepImpSceneCaps} {st' : StepImpSceneOutModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64)
    (hent : brepStepImportImg.image.entry? "brep_stepimp_extract_scene" = some off)
    (hra : RaOutsideImage baseAddr brepStepImportImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = idxPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hIdx : StepImpIndexValid raw ents)
    (hOk : stepImpExtractScenePure raw ents caps = .ok st')
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR)
    (hmem : s.dmem =⋆ (StepImpSceneOutRaw outPtr ptrs caps ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ stEnd : _root_.MachineState,
      ByteSteps brepStepImportImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ stEnd ∧
      stEnd.pc = ra ∧ (stEnd.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (stEnd.data.dmem =⋆ (StepImpSceneOutAt outPtr ptrs caps st' ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      StepImpSceneValid raw ents st' := by
  have hmemFn : (⟨"brep_stepimp_extract_scene", nativeSig siArgs2, [i64],
      brep_stepimp_extract_scene.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_extract_scene ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => stepImpExtractScene_nativeSpec hIdx hOk hm hRo)
  obtain ⟨stEnd, hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hV⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨stEnd, hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hV⟩

/-! ## 2. Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witnesses -/

/-- Concrete Arm-XML `ByteSteps` witness executing `brep_stepimp_parse_fixed_s6` on
`"-1.250000e1"` → `X0 = 1#64`, `out_val = -12500000`, `out_end = 11`. -/
theorem stepImp_arm64_parse_fixed_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepStepImportImg.image.entry? "brep_stepimp_parse_fixed_s6" = some off ∧
      off < brepStepImportImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepStepImportImg.image 0x400000
        ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      loadVal st'.data.dmem i64 (0x20000#64 + 16#64) = some (BitVec.ofInt 64 (-12500000)) ∧
      loadVal st'.data.dmem i64 (0x20000#64 + 24#64) = some 11#64 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepStepImportImg_ok.entry_ok "brep_stepimp_parse_fixed_s6" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64 := by
    have hsz := brepStepImportImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepStepImportImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witStepImpParseFixedPayload.length ≤ maxNativeArenaBytes := by
    rw [witStepImpParseFixedPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, ha4, _, hm4096⟩ :=
    arm64_si_exists_init_4096 witStepImpParseFixedPayload hplen
      0x20000#64 11#64 0#64 (0x20000#64 + 16#64) (0x20000#64 + 24#64) 0#64
  have hmemFn : (⟨"brep_stepimp_parse_fixed_s6", nativeSig siArgs5, [i64],
      brep_stepimp_parse_fixed_s6.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_parse_fixed_s6 ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  have hWit := witStepImpParseFixed_nativeSpec_ok 0x20000#64 (Or.inr rfl)
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hCells⟩, hmE⟩ := sep_iff.mp h12
  have hCellsR := sep_cast hCells (sep_assoc _ _ _)
  have hL1 : loadVal m1 i64 (0x20000#64 + 16#64) = some (BitVec.ofInt 64 (-12500000)) :=
    loadVal_cell64 hCellsR
  have hL2 : loadVal m1 i64 (0x20000#64 + 24#64) = some 11#64 := by
    obtain ⟨ma, mb, hu, hd, _, hmb⟩ := sep_iff.mp hCellsR
    have hEq : (Eq mb ⋆ Eq ma) m1 :=
      sep_cast (sep_iff.mpr ⟨ma, mb, hu, hd, rfl, rfl⟩) (sep_comm _ _)
    exact loadVal_frame hEq (loadVal_cell64 hmb)
  have hF1 : (Eq m1 ⋆ Eq mE) m12 := sep_iff.mpr ⟨m1, mE, huE, hdjE, rfl, rfl⟩
  have hF2 : (Eq m12 ⋆ Eq mR) st'.data.dmem := sep_iff.mpr ⟨m12, mR, huR, hdjR, rfl, rfl⟩
  have hD1 : loadVal st'.data.dmem i64 (0x20000#64 + 16#64) =
      some (BitVec.ofInt 64 (-12500000)) := loadVal_frame hF2 (loadVal_frame hF1 hL1)
  have hD2 : loadVal st'.data.dmem i64 (0x20000#64 + 24#64) = some 11#64 :=
    loadVal_frame hF2 (loadVal_frame hF1 hL2)
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hD1, hD2⟩

/-- Concrete Arm-XML `ByteSteps` witness executing `brep_stepimp_index_entities` on
`witStepImpCanonBytes` → `X0 = 1#64`, `out_count = 1`, and `StepImpIndexValid`. -/
theorem stepImp_arm64_index_canonical_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState)
      (ents : List StepImpEntModel),
      brepStepImportImg.image.entry? "brep_stepimp_index_entities" = some off ∧
      off < brepStepImportImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepStepImportImg.image 0x400000
        ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ents.length = 1 ∧
      StepImpIndexValid witStepImpCanonBytes ents ∧
      loadVal st'.data.dmem i64 (0x20000#64 + 120#64) = some 1#64 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepStepImportImg_ok.entry_ok "brep_stepimp_index_entities" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepStepImportImg.image.text.size < 2 ^ 64 := by
    have hsz := brepStepImportImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepStepImportImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witStepImpIndexCanonPayload.length ≤ maxNativeArenaBytes := by
    rw [witStepImpIndexCanonPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, ha4, _, hm4096⟩ :=
    arm64_si_exists_init_4096 witStepImpIndexCanonPayload hplen
      0x20000#64 103#64 (0x20000#64 + 128#64) 4#64 (0x20000#64 + 120#64) 0#64
  have hmemFn : (⟨"brep_stepimp_index_entities", nativeSig siArgs5, [i64],
      brep_stepimp_index_entities.body⟩ : Fn) ∈ brepStepImportUnit.mod.fns := by
    change brep_stepimp_index_entities ∈ brepStepImportMod.fns
    simp [brepStepImportMod, brepStepImport_fns]
  obtain ⟨ents, hLen1, hIV, hWit⟩ := witStepImpIndexCanon_nativeSpec_ok 0x20000#64 (Or.inr rfl)
  have hev := arm64_si_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, ⟨_, _, _, hCells⟩, _, _, _⟩, hmE⟩ := sep_iff.mp h12
  have hL1 : loadVal m1 i64 (0x20000#64 + 120#64) = some 1#64 :=
    loadVal_cell64 (sep_cast hCells (sep_assoc _ _ _))
  have hF1 : (Eq m1 ⋆ Eq mE) m12 := sep_iff.mpr ⟨m1, mE, huE, hdjE, rfl, rfl⟩
  have hF2 : (Eq m12 ⋆ Eq mR) st'.data.dmem := sep_iff.mpr ⟨m12, mR, huR, hdjR, rfl, rfl⟩
  have hD1 : loadVal st'.data.dmem i64 (0x20000#64 + 120#64) = some 1#64 :=
    loadVal_frame hF2 (loadVal_frame hF1 hL1)
  exact ⟨off, s, st', ents, hent, hoff, hstack, hsteps, hpc, hRc1, hLen1, hIV, hD1⟩

#assert_std3 stepImp_arm64_parse_fixed_s6_total
#assert_std3 stepImp_arm64_index_entities_total
#assert_std3 stepImp_arm64_parse_point3_total
#assert_std3 stepImp_arm64_parse_ax2_total
#assert_std3 stepImp_arm64_parse_surface_total
#assert_std3 stepImp_arm64_parse_edge_curve_total
#assert_std3 stepImp_arm64_extract_scene_total
#assert_std3 stepImp_arm64_parse_fixed_witness
#assert_std3 stepImp_arm64_index_canonical_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepImportSoundness
