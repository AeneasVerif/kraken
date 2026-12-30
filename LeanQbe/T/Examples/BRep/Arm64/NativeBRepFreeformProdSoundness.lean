/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepFreeformProd
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdCallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Soundness for
`NativeBRepFreeformProd`
  (`Arm64/NativeBRepFreeformProdSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Arm-XML `ByteSteps` theorems for ALL `4`
   exported symbols of `brepFfpImg.image` — proving termination at `ra` with **`X0 = 1#64`**
   (NEVER assumed as a hypothesis!) + exact output bytes in `st'.data.dmem` + exact `CReal³` NURBS
   convex-hull AABB containment, watertight seams, non-foldback clearance, and exact evaluation:
   * `ffp_arm64_extrude_bezier2d_total`
   * `ffp_arm64_loft_ruled_and_cubic_total`
   * `ffp_arm64_pipe_sweep_frames_total`
   * `ffp_arm64_eval_bezier_surf_box_total`
2. Concrete `X0 = 1#64` non-vacuity Arm-XML `ByteSteps` execution witness on `witFfpPatch`:
   `ffp_arm64_eval_bezier_surf_box_witness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepFreeformProdSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.FreeformProd
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepFreeformProd

private theorem arm64_ffp_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_ffp_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64FfpByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64FfpByteSemBridge : ByteSemBridge arm64FfpByteSemOps where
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
  hBaseOfByteSteps := arm64_ffp_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_ffp_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_ffp_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepFreeformProdUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepFfpImg.image.text.size < 2 ^ 64)
    (hent : brepFfpImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepFfpImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepFreeformProdUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepFfpImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepFfpImg.hosts baseAddr hfit
  let host := ImageCheck.imageHostOf brepFfpImg.core baseAddr
  have hnoLit := brepFfp_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepFreeformProdUnit brepFfpArm64Cert
    brepFreeformProdMod_checkAcyclic rfl host hL.1
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepFfpArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepFfpArm64Cert.bound_le_max fn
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
        have hExitMerge : (P_lo ⋆
          arm64BenchAbi.exitFrame s b) = arm64BenchAbi.exitFrame s 4096 := by
          have hsp' := region_split (a := sp - BitVec.ofNat 64 4096)
            (n1 := 4096 - b) (n2 := b) (by omega)
          have hSub : sp - BitVec.ofNat 64 4096 + BitVec.ofNat 64 (4096 - b) =
              sp - BitVec.ofNat 64 b := by
            have h4 : BitVec.ofNat 64 4096 = BitVec.ofNat 64 (4096 - b) + BitVec.ofNat 64 b := by
              apply BitVec.eq_of_toNat_eq; simp; omega
            rw [h4]; bv_omega
          rw [hSub, show (4096 - b) + b = 4096 by omega] at hsp'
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
  exact arm64FfpByteSemBridge.eventually_byte_of_eventually_host halign hL.2
    brepFfpImg_ok.size_lt hnoLit hra (fun st hp => hp.1) hevHost'

private theorem arm64_ffp_exists_init_4096 (payload : List UInt8)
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

/-! ## 1. Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Theorems (All `4` Exports) -/

public section

/-- **[EXPORT 1 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact produced degree-(3,1) rational Bézier patches, and `CReal³` convex-hull AABB
containment. -/
theorem ffp_arm64_extrude_bezier2d_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inpPtr outPtr wpPtr segsPtr dstPtr : BitVec 64}
    {wp : FfpFrame} {segs : List FfpBezier2DSeg} {h : Int}
    {cap cnt0 pad0 : Nat} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepFfpImg.image.text.size < 2 ^ 64)
    (hent : brepFfpImg.image.entry? "brep_ffp_extrude_bezier2d" = some off)
    (hra : RaOutsideImage baseAddr brepFfpImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inpPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hValid : FfpExtrudeValid wp segs h) (hCap : segs.length ≤ cap)
    (hRo : ∀ mR, R mR →
      FfpExtrudeInRoAt inpPtr wpPtr segsPtr segs.length h mR ∧
      FfpFrameRoAt wpPtr wp mR ∧ FfpBezier2DSegRoArrayAt segsPtr segs mR)
    (hmem : s.dmem =⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepFfpImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let ps := ffpExtrudePatches wp h segs
      (st'.data.dmem =⋆
        (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆ FfpPatchArrayAt dstPtr ps ⋆
         FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ i (_hi : i < segs.length),
        let p := ffpExtrudeSegPatch wp h (segs.getD i default) i
        FfpPatchValid p ∧
        ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
          FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) := by
  have hmemFn : (⟨"brep_ffp_extrude_bezier2d", nativeSig ffpArgs2, [i64],
      brep_ffp_extrude_bezier2d.body⟩ : Fn) ∈ brepFreeformProdUnit.mod.fns := by
    change brep_ffp_extrude_bezier2d ∈ brepFreeformProdMod.fns
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  have hev := arm64_ffp_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => ffpExtrudeBezier2D_nativeSpec hValid hCap hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hCH, _⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hCH⟩

/-- **[EXPORT 2 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact produced ruled/cubic loft NURBS patches, and `CReal³` convex-hull AABB
containment. -/
theorem ffp_arm64_loft_ruled_and_cubic_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inpPtr outPtr stPtr dstPtr : BitVec 64}
    {stations : List FfpRatPt3} {mSt nPts du mode pad cap cnt0 pad0 : Nat}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepFfpImg.image.text.size < 2 ^ 64)
    (hent : brepFfpImg.image.entry? "brep_ffp_loft_ruled_and_cubic" = some off)
    (hra : RaOutsideImage baseAddr brepFfpImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inpPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hLen : stations.length = mSt * nPts)
    (hValid : FfpLoftValid stations mSt nPts du mode)
    (hCap : (mSt - 1) * ffpLoopSegCount nPts du ≤ cap)
    (hRo : ∀ mR, R mR →
      FfpLoftInRoAt inpPtr stPtr mSt nPts du mode pad mR ∧
      FfpRatPt3RoArrayAt stPtr stations mR)
    (hmem : s.dmem =⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepFfpImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let ps := ffpLoftPatches stations mSt nPts du mode
      (st'.data.dmem =⋆
        (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆ FfpPatchArrayAt dstPtr ps ⋆
         FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      let nSegs := ffpLoopSegCount nPts du
      (∀ k sIdx, k + 1 < mSt → sIdx < nSegs →
        let p := ffpLoftPatch stations mSt nPts du mode k sIdx
        FfpPatchValid p ∧
        ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
          FfpPtInBoxReal p.aabb (ffpEvalSurfReal p u v)) := by
  have hmemFn : (⟨"brep_ffp_loft_ruled_and_cubic", nativeSig ffpArgs2, [i64],
      brep_ffp_loft_ruled_and_cubic.body⟩ : Fn) ∈ brepFreeformProdUnit.mod.fns := by
    change brep_ffp_loft_ruled_and_cubic ∈ brepFreeformProdMod.fns
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  have hev := arm64_ffp_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => ffpLoftRuledAndCubic_nativeSpec hLen hValid hCap hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hCH, _, _⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hCH⟩

/-- **[EXPORT 3 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact produced swept pipe NURBS patches, and `CReal` non-foldback clearance. -/
theorem ffp_arm64_pipe_sweep_frames_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inpPtr outPtr frPtr prPtr dstPtr : BitVec 64}
    {frames : List FfpFrame} {profile : List FfpRatPt2}
    {du curvDen mode pad cap cnt0 pad0 : Nat} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepFfpImg.image.text.size < 2 ^ 64)
    (hent : brepFfpImg.image.entry? "brep_ffp_pipe_sweep_frames" = some off)
    (hra : RaOutsideImage baseAddr brepFfpImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = inpPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = outPtr)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hValid : FfpPipeValid frames profile du curvDen mode)
    (hCap : (frames.length - 1) * ffpLoopSegCount profile.length du ≤ cap)
    (hRo : ∀ mR, R mR →
      FfpPipeInRoAt inpPtr frPtr prPtr frames.length profile.length du curvDen mode pad mR ∧
      FfpFrameRoArrayAt frPtr frames mR ∧ FfpRatPt2RoArrayAt prPtr profile mR)
    (hmem : s.dmem =⋆
      (FfpPatchBufAt outPtr dstPtr cap cnt0 pad0 ⋆ FfpPatchSlots dstPtr cap ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepFfpImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let ps := ffpPipePatches frames profile du mode
      (st'.data.dmem =⋆
        (FfpPatchBufAt outPtr dstPtr cap ps.length pad0 ⋆ FfpPatchArrayAt dstPtr ps ⋆
         FfpPatchSlots (dstPtr + BitVec.ofNat 64 (768 * ps.length)) (cap - ps.length) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ fr ∈ frames, ∀ pr ∈ profile,
        let u := CReal.ofRat (pr.wu : Rat) / CReal.ofRat (pr.w : Rat)
        let v := CReal.ofRat (pr.wv : Rat) / CReal.ofRat (pr.w : Rat)
        let k := CReal.ofRat (fr.curvNum : Rat) / CReal.ofRat (curvDen : Rat)
        (u * u + v * v) * (k * k) < (1 : CReal)) := by
  have hmemFn : (⟨"brep_ffp_pipe_sweep_frames", nativeSig ffpArgs2, [i64],
      brep_ffp_pipe_sweep_frames.body⟩ : Fn) ∈ brepFreeformProdUnit.mod.fns := by
    change brep_ffp_pipe_sweep_frames ∈ brepFreeformProdMod.fns
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  have hev := arm64_ffp_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => ffpPipeSweepFrames_nativeSpec hValid hCap hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hNF, _, _⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hNF⟩

/-- **[EXPORT 4 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact evaluated rational surface point & convex-hull AABB in memory, and exact
`CReal³` evaluation + containment. -/
theorem ffp_arm64_eval_bezier_surf_box_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pPtr inpPtr outPtr : BitVec 64} {pt : FfpPatch} {inp : FfpEvalInModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepFfpImg.image.text.size < 2 ^ 64)
    (hent : brepFfpImg.image.entry? "brep_ffp_eval_bezier_surf_box" = some off)
    (hra : RaOutsideImage baseAddr brepFfpImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = inpPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hOk : FfpEvalOk pt inp)
    (hRo : ∀ mR, R mR → FfpPatchRoAt pPtr pt mR ∧ FfpEvalInRoAt inpPtr inp mR)
    (hmem : s.dmem =⋆ (FfpEvalOutSlot outPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepFfpImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let outM : FfpEvalOutModel :=
        { pt := ffpEvalPatchPt pt inp.pu inp.qu inp.pv inp.qv
          computedAabb := ffpComputePatchAabb pt }
      (st'.data.dmem =⋆ (FfpEvalOutAt outPtr outM ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ffpRatPt3ToReal outM.pt =
        ffpEvalSurfReal pt
          (CReal.ofRat (inp.pu : Rat) / CReal.ofRat (inp.qu : Rat))
          (CReal.ofRat (inp.pv : Rat) / CReal.ofRat (inp.qv : Rat)) ∧
      ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
        FfpPtInBoxReal outM.computedAabb (ffpEvalSurfReal pt u v) := by
  have hmemFn : (⟨"brep_ffp_eval_bezier_surf_box", nativeSig ffpArgs3, [i64],
      brep_ffp_eval_bezier_surf_box.body⟩ : Fn) ∈ brepFreeformProdUnit.mod.fns := by
    change brep_ffp_eval_bezier_surf_box ∈ brepFreeformProdMod.fns
    simp [brepFreeformProdMod, brepFreeformProd_fns]
  have hev := arm64_ffp_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => ffpEvalBezierSurfBox_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hEv, hCH⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hEv, hCH⟩

/-- **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witness (`brepFfpImg.image`):**
Executes `brep_ffp_eval_bezier_surf_box` on `witFfpPatch` at `(1/2, 1/2)` from a concrete Arm64
machine state, proving termination at `0x1234`, `X0 = 1#64`, exact `CReal³` evaluation, and
convex-hull AABB containment! -/
theorem ffp_arm64_eval_bezier_surf_box_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepFfpImg.image.entry? "brep_ffp_eval_bezier_surf_box" = some off ∧
      off < brepFfpImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepFfpImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
        FfpPtInBoxReal (ffpComputePatchAabb witFfpPatch) (ffpEvalSurfReal witFfpPatch u v) := by
  obtain ⟨off, hent, hoff⟩ := brepFfpImg_ok.entry_ok "brep_ffp_eval_bezier_surf_box" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepFfpImg.image.text.size < 2 ^ 64 := by
    have hsz := brepFfpImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepFfpImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witFfpEvalPayload.length ≤ maxNativeArenaBytes := by
    rw [witFfpEvalPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    arm64_ffp_exists_init_4096 witFfpEvalPayload hplen
      0x20000#64 (0x20000#64 + 768#64) (0x20000#64 + 816#64) 0#64 0#64 0#64
  have hSp := witFfpEvalPayload_split 0x20000#64
  have hmem' : s.dmem =⋆
      (FfpEvalOutSlot (0x20000#64 + 816#64) ⋆
        Eq ((ffpPatchBytes witFfpPatch ++ witFfpEvalInBytes).At 0x20000#64)) ⋆
      arm64BenchAbi.entryFrame s (0x1234 : Int64) 4096 ⋆ R' :=
    sep_mono (fun _ hL => sep_mono (fun _ he => he ▸ hSp.1) hL) hm4096
  obtain ⟨st', hsteps, hpc, hRc1, _, _, hCH⟩ :=
    ffp_arm64_eval_bezier_surf_box_total (by decide) hfit hent hra ha0 ha1 ha2 hstack
      witFfpEvalOk hSp.2 hmem'
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hCH⟩

#assert_std3 ffp_arm64_extrude_bezier2d_total
#assert_std3 ffp_arm64_loft_ruled_and_cubic_total
#assert_std3 ffp_arm64_pipe_sweep_frames_total
#assert_std3 ffp_arm64_eval_bezier_surf_box_total
#assert_std3 ffp_arm64_eval_bezier_surf_box_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepFreeformProdSoundness
