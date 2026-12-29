/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2CallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Soundness for `VKernelHlr` v2
  (`Arm64/NativeBRepVKernelHlrV2Soundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Arm-XML `ByteSteps` theorems for BOTH
   new curved-HLR v2 exports of `brepVKernelHlrImg.image` — proving termination at `ra` with
   **`X0 = 1#64`** (NEVER assumed!) + exact output bytes in `st'.data.dmem` + exact `CReal³`
   silhouette orthogonality & ray-quadric root soundness/completeness:
   * `vkHlrV2_arm64_curved_silhouette_total`
   * `vkHlrV2_arm64_ray_quadric_occlude_total`
2. Concrete `X0 = 1#64` non-vacuity Arm-XML `ByteSteps` execution witnesses on a curved Cylinder:
   * `vkHlrV2_arm64_curved_silhouette_cyl_witness`
   * `vkHlrV2_arm64_ray_quadric_occlude_cyl_witness`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelHlrV2Soundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelHlr

private theorem arm64_vkhlr2_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_vkhlr2_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64VkHlr2ByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64VkHlr2ByteSemBridge : ByteSemBridge arm64VkHlr2ByteSemOps where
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
  hBaseOfByteSteps := arm64_vkhlr2_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_vkhlr2_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_vkhlr2_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelHlrUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVKernelHlrImg.image.text.size < 2 ^ 64)
    (hent : brepVKernelHlrImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVKernelHlrImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepVKernelHlrUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVKernelHlrImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepVKernelHlrImg.hosts baseAddr hfit
  let host := ImageCheck.imageHostOf brepVKernelHlrImg.core baseAddr
  have hnoLit := brepVKernelHlr_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelHlrUnit brepVKernelHlrArm64Cert
    brepVKernelHlrMod_checkAcyclic rfl host hL.1
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepVKernelHlrArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVKernelHlrArm64Cert.bound_le_max fn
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
  exact arm64VkHlr2ByteSemBridge.eventually_byte_of_eventually_host halign hL.2
    brepVKernelHlrImg_ok.size_lt hnoLit hra (fun st hp => hp.1) hevHost'

private theorem arm64_vkhlr2_exists_init_4096 (payload : List UInt8)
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

/-! ## 1. Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Theorems (Both V2 Exports) -/

public section

/-- **[V2 EXPORT 18 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact `VkHlrCurvedSilhOutAt` in memory, and `CReal³` silhouette orthogonality. -/
theorem vkHlrV2_arm64_curved_silhouette_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {dPtr sPtr outPtr : BitVec 64} {d : VkHlrPt3Model} {sf : VkHlrSurfModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVKernelHlrImg.image.text.size < 2 ^ 64)
    (hent : brepVKernelHlrImg.image.entry? "brep_vkhlr_curved_silhouette" = some off)
    (hra : RaOutsideImage baseAddr brepVKernelHlrImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = dPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = sPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hOk : VkHlrCurvedSilhOk d sf)
    (hRo : ∀ mR, R mR → VkHlrPt3RoAt dPtr d mR ∧ VkHlrSurfRoAt sPtr sf mR)
    (hmem : s.dmem =⋆ (VkHlrCurvedSilhOutSlot outPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVKernelHlrImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let out := vkHlrComputeCurvedSilh d sf
      (st'.data.dmem =⋆ (VkHlrCurvedSilhOutAt outPtr out ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (out.gx * d.x + out.gy * d.y + out.gz * d.z = 0 ∧
       out.gx * sf.wx + out.gy * sf.wy + out.gz * sf.wz = 0) := by
  have hmemFn : (⟨"brep_vkhlr_curved_silhouette", nativeSig vkHlrV2Args3, [i64],
      brep_vkhlr_curved_silhouette.body⟩ : Fn) ∈ brepVKernelHlrUnit.mod.fns := by
    change brep_vkhlr_curved_silhouette ∈ brepVKernelHlrMod.fns
    simp [brepVKernelHlrMod, brepVKernelHlr_fns]
  have hev := arm64_vkhlr2_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkHlrCurvedSilhouette_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hOrtho, _, _, _⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hOrtho⟩

/-- **[V2 EXPORT 19 Arm64 Total Correctness]** Unconditional Arm-XML `ByteSteps` termination with
`X0 = 1#64`, exact `VkHlrRayOccOutAt` in memory, and exact `CReal` ray-quadric root soundness &
completeness. -/
theorem vkHlrV2_arm64_ray_quadric_occlude_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {rPtr sPtr outPtr : BitVec 64} {r : VkHlrRayOccInModel} {sf : VkHlrSurfModel}
    {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVKernelHlrImg.image.text.size < 2 ^ 64)
    (hent : brepVKernelHlrImg.image.entry? "brep_vkhlr_ray_quadric_occlude" = some off)
    (hra : RaOutsideImage baseAddr brepVKernelHlrImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = rPtr) (ha1 : (s.regs.getXReg .X1).toBitVec = sPtr)
    (ha2 : (s.regs.getXReg .X2).toBitVec = outPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hOk : VkHlrRayOccOk r sf)
    (hRo : ∀ mR, R mR → VkHlrRayOccInRoAt rPtr r mR ∧ VkHlrSurfRoAt sPtr sf mR)
    (hmem : s.dmem =⋆ (VkHlrRayOccOutSlot outPtr ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVKernelHlrImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      let out := vkHlrComputeRayOcc r sf
      (st'.data.dmem =⋆ (VkHlrRayOccOutAt outPtr out ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (sf.kind ≤ vkHlrSurfSphere →
        (out.occluded = 1 ↔
          ∃ t : CReal, VkHlrRayParamInAdmissible r sf t ∧
            vkHlrSurfEvalReal sf (vkHlrRayAtReal r t) = 0)) := by
  have hmemFn : (⟨"brep_vkhlr_ray_quadric_occlude", nativeSig vkHlrV2Args3, [i64],
      brep_vkhlr_ray_quadric_occlude.body⟩ : Fn) ∈ brepVKernelHlrUnit.mod.fns := by
    change brep_vkhlr_ray_quadric_occlude ∈ brepVKernelHlrMod.fns
    simp [brepVKernelHlrMod, brepVKernelHlr_fns]
  have hev := arm64_vkhlr2_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkHlrRayQuadricOcclude_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hEx⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hEx⟩

/-- **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witness (`curved_silhouette`):** -/
theorem vkHlrV2_arm64_curved_silhouette_cyl_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVKernelHlrImg.image.entry? "brep_vkhlr_curved_silhouette" = some off ∧
      off < brepVKernelHlrImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVKernelHlrImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVKernelHlrImg_ok.entry_ok "brep_vkhlr_curved_silhouette" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVKernelHlrImg.image.text.size < 2 ^ 64 := by
    have hsz := brepVKernelHlrImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVKernelHlrImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witVk2SilhPayload.length ≤ maxNativeArenaBytes := by
    rw [witVk2SilhPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    arm64_vkhlr2_exists_init_4096 witVk2SilhPayload hplen
      0x20000#64 (0x20000#64 + 32#64) (0x20000#64 + 160#64) 0#64 0#64 0#64
  have hSp := witVk2SilhPayload_split 0x20000#64
  have hmem' : s.dmem =⋆
      (VkHlrCurvedSilhOutSlot (0x20000#64 + 160#64) ⋆
        Eq ((witVk2ViewBytes ++ witVk2CylBytes).At 0x20000#64)) ⋆
      arm64BenchAbi.entryFrame s (0x1234 : Int64) 4096 ⋆ R' :=
    sep_mono (fun _ hL => sep_mono (fun _ he => he ▸ hSp.1) hL) hm4096
  obtain ⟨st', hsteps, hpc, hRc1, _, _⟩ :=
    vkHlrV2_arm64_curved_silhouette_total (by decide) hfit hent hra ha0 ha1 ha2 hstack
      witVk2SilhOk hSp.2 hmem'
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1⟩

/-- **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witness (`ray_quadric_occlude`):**
-/
theorem vkHlrV2_arm64_ray_quadric_occlude_cyl_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVKernelHlrImg.image.entry? "brep_vkhlr_ray_quadric_occlude" = some off ∧
      off < brepVKernelHlrImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVKernelHlrImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∃ t : CReal, VkHlrRayParamInAdmissible witVk2Ray witVk2Cyl t ∧
        vkHlrSurfEvalReal witVk2Cyl (vkHlrRayAtReal witVk2Ray t) = 0 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVKernelHlrImg_ok.entry_ok "brep_vkhlr_ray_quadric_occlude" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVKernelHlrImg.image.text.size < 2 ^ 64 := by
    have hsz := brepVKernelHlrImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVKernelHlrImg.image.text.size 0x1234 := Or.inl (by decide)
  have hplen : witVk2RayPayload.length ≤ maxNativeArenaBytes := by
    rw [witVk2RayPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    arm64_vkhlr2_exists_init_4096 witVk2RayPayload hplen
      0x20000#64 (0x20000#64 + 96#64) (0x20000#64 + 224#64) 0#64 0#64 0#64
  have hSp := witVk2RayPayload_split 0x20000#64
  have hmem' : s.dmem =⋆
      (VkHlrRayOccOutSlot (0x20000#64 + 224#64) ⋆
        Eq ((witVk2RayBytes ++ witVk2CylBytes).At 0x20000#64)) ⋆
      arm64BenchAbi.entryFrame s (0x1234 : Int64) 4096 ⋆ R' :=
    sep_mono (fun _ hL => sep_mono (fun _ he => he ▸ hSp.1) hL) hm4096
  obtain ⟨st', hsteps, hpc, hRc1, _, hEx⟩ :=
    vkHlrV2_arm64_ray_quadric_occlude_total (by decide) hfit hent hra ha0 ha1 ha2 hstack
      witVk2RayOk hSp.2 hmem'
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, (hEx (by decide)).mp witVk2Ray_hits⟩

#assert_std3 vkHlrV2_arm64_curved_silhouette_total
#assert_std3 vkHlrV2_arm64_ray_quadric_occlude_total
#assert_std3 vkHlrV2_arm64_curved_silhouette_cyl_witness
#assert_std3 vkHlrV2_arm64_ray_quadric_occlude_cyl_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelHlrV2Soundness
