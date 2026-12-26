/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSoundness
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticXformSoundness
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedBoolSoundness
public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3DAutonomousSoundness
public import LeanQbe.T.Examples.BRep.Proofs.VKernelGrandV2CallSpecs
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFlintBridge
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCylMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Unified 8-Binary AAPCS64 Arm64 Grand V2 Total-Correctness Soundness
  (`Arm64/NativeBRepVKernelGrandV2Soundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. **`vkAb_arm64_pack_then_stepv3_total`**: Unconditional 2-binary `ByteSteps` total correctness
   (`brepVkAbImg.image` → `brepStepV3Img.image`) from a valid watertight cone-valid
   `VkabShellModel` to `StepV3SceneValid sc`, `StepV3Wr5Valid sc`, and exact
   `stepV3ExportBytes sc` in memory — `X0 = 1#64` PROVED on both binaries with live heap chaining
   via `StepV3SceneLiveAt descPtr sc`.
2. **`vkPoly_arm64_shell_wf_and_vol6_total`**: Unconditional `ByteSteps` total correctness on
   `brepVKernelPolyImg.image` for both `brep_vk_check_shell_wf` and `brep_vk_shell_signed_vol6`
   (`X0 = 1#64`, exact 128-bit Green-Gauss `6 * Vol`).
3. **`vkGrandV2_arm64_xform_curved_bool_stepv3_total`**: Unconditional 4-binary curved pipeline
   total correctness (`brepVkAxImg.image`, `brepVkCbImg.image`, `brepVkAbImg.image`,
   `brepStepV3Img.image`): mathematically threads `outSh := vkaxXformShell mat sh`
   (`VkabShellWatertight`, `VkabShellConesOk`) from Stage 1 (`AnalyticXform`) to Stage 3
   (`AnalyticBool` pack) and chains live heap `StepV3SceneLiveAt descPtr sc` directly into
   Stage 4 (`StepExportV3` certified STEP bytes), paired with the unconditional 5-stage
   `NativeBRepVKernelCurvedBool` pipeline over its own C ABI witness structs (`∂(∂C) = 0`,
   biconditional BFS shell partition).
4. **`vkGrandV2_arm64_full_kernel_total_and_sound`**: Single closed machine-code theorem uniting
   ALL **8 verified V-Kernel Arm64 binaries** (`VKernelPoly` `gcd_u64`/`orient2d`, `VKernelAlg`
   `bi_gcd_u64`, `VKernelCurvedSsi` `check_surf`, `VKernelAnalyticBool` `check_surf` + CSG
   witness, `StepExportV3` `check_ax2`, `VKernelCad3D` v2 Autonomous curved `SetEq3` + 2-chain
   flux conservation + spheres & infinite capped cylinders + `isqrt64` witness,
   `VKernelAnalyticXform` curved cylinder witness, `VKernelCurvedBool` `check_surf` + tilted
   plane-cylinder ellipse witness with exact `CReal` conic identity) PLUS arbitrary-degree
   `VKernelFlintBridge` escalation (including `deg = 36 > 32` witness).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelGrandV2Soundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelPoly
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAlg
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedSsi
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepStepExportV3
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3D
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedBool
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelSoundness
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelAnalyticXformSoundness
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedBoolSoundness
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3DAutonomousSoundness

/-! ## 1. Local Closed Host-Free Arm-XML `ByteSteps` Lifter -/

private theorem arm64_gv2_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_gv2_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64Gv2ByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64Gv2ByteSemBridge : ByteSemBridge arm64Gv2ByteSemOps where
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
  hBaseOfByteSteps := arm64_gv2_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_gv2_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_gv2_byteStep_of_nativeSpec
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
  exact arm64Gv2ByteSemBridge.eventually_byte_of_eventually_host halign hload hImgSz hnoLit hra
    (fun st hp => hp.1) hevHost'

/-! ## 2. Unconditional 2-Binary Pack → STEP v3 Export Total Correctness (Arm64) -/

public section

/-- **1. Unconditional 2-Binary AAPCS64 Arm64 Total Correctness (`V4a → V4b`):**
Given a valid watertight cone-valid `VkabShellModel sh` satisfying `VkabShellStepGeomReady`,
fitting capacities, and sufficient STEP buffer capacity, executing `brep_vkab_pack_step_v3_desc`
on `brepVkAbImg.image` followed by `brep_stepv3_export` on `brepStepV3Img.image`:
1. Unconditionally terminates at `ra0` with **`X0 = 1#64`** and live packed scene in memory, AND
2. From ANY chained state `s1`, unconditionally terminates at `ra1` with **`X0 = 1#64`**,
   certifying `StepV3SceneValid sc`, `StepV3Wr5Valid sc`, AND exact `stepV3ExportBytes sc` in
   `st2.data.dmem`! -/
theorem vkAb_arm64_pack_then_stepv3_total
    {baseAb baseV3 ra0 ra1 : Int64} {offPack offExp : Nat}
    {s0 : _root_.MachineData}
    {hdrPtr bufsPtr sbPtr stepFlags descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sh : VkabShellModel} {srcCaps dstCaps : VkabShellCaps}
    {P0 R_ro R_caller0 : Mem 64 → Prop}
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
    (hFl : stepFlags.toNat ≤ vkabStepMaxFlags)
    (hWt : VkabShellWatertight sh) (hSrc : VkabShellCapsFit sh.hdr srcCaps)
    (hDst : VkabStepV3BufCapsFit sh.hdr dstCaps) (hCones : VkabShellConesOk sh stepFlags.toNat)
    (hGeom : VkabShellStepGeomReady sh stepFlags.toNat)
    (hCapLe : capBv.toNat ≤ stepV3MaxCap)
    (hFit : (stepV3ExportBytes (vkabShellToStepV3Scene sh stepFlags.toNat)).length ≤ capBv.toNat)
    (hP0 : ∀ m, P0 m → VkabShellHdrRoAt hdrPtr sh.hdr m ∧
      VkabShellBufsRoAt bufsPtr sh srcCaps m ∧
      VkabStepV3TargetRegion sbPtr descPtr sh.hdr dstCaps
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) m)
    (hRRo : ∀ mR, (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) mR →
      VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR)
    (hmem0 : s0.dmem =⋆ P0 ⋆ arm64BenchAbi.entryFrame s0 ra0 4096 ⋆ R_caller0)
    (halignV3 : baseV3.toUInt64.toNat % 4 = 0)
    (hfitV3 : baseV3.toUInt64.toNat + brepStepV3Img.image.text.size < 2 ^ 64)
    (hentExp : brepStepV3Img.image.entry? "brep_stepv3_export" = some offExp)
    (hra1 : RaOutsideImage baseV3 brepStepV3Img.image.text.size ra1) :
    let sc := vkabShellToStepV3Scene sh stepFlags.toNat
    ∃ st1 : _root_.MachineState,
      ByteSteps brepVkAbImg.image baseAb ⟨s0, baseAb + Int64.ofNat offPack⟩ st1 ∧
      st1.pc = ra0 ∧ (st1.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st1.data.dmem =⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
        arm64BenchAbi.exitFrame s0 4096 ⋆ R_caller0) ∧
      ∀ (s1 : _root_.MachineData) (R_caller1 : Mem 64 → Prop),
        (s1.regs.getXReg .X0).toBitVec = descPtr → (s1.regs.getXReg .X1).toBitVec = bufPtr →
        (s1.regs.getXReg .X2).toBitVec = capBv → (s1.regs.getXReg .X3).toBitVec = outLenPtr →
        arm64BenchAbi.stackPre s1 ra1 →
        (s1.dmem =⋆
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
            StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
          arm64BenchAbi.entryFrame s1 ra1 2048 ⋆ R_caller1) →
        ∃ st2 : _root_.MachineState,
          ByteSteps brepStepV3Img.image baseV3 ⟨s1, baseV3 + Int64.ofNat offExp⟩ st2 ∧
          st2.pc = ra1 ∧ (st2.data.regs.getXReg .X0).toBitVec = 1#64 ∧
          StepV3SceneValid sc ∧
          StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
          (st2.data.dmem =⋆
            (bytes bufPtr (stepV3ExportBytes sc) ⋆
              region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
                (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
              StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
            arm64BenchAbi.exitFrame s1 2048 ⋆ R_caller1) := by
  have hScValid : StepV3SceneValid (vkabShellToStepV3Scene sh stepFlags.toNat) :=
    vkab_pack_to_stepv3_scene_valid hWt hFl hGeom
  have hmemPack : (⟨"brep_vkab_pack_step_v3_desc", nativeSig vkAbPackStepV3DescNativeArgs, [i64],
      brep_vkab_pack_step_v3_desc.body⟩ : Fn) ∈ brepVKernelAnalyticBoolUnit.mod.fns := by
    change brep_vkab_pack_step_v3_desc ∈ brepVKernelAnalyticBoolMod.fns
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  have hev1 := arm64_gv2_byteStep_of_nativeSpec brepVKernelAnalyticBoolUnit brepVkAbArm64Cert
    (maxB := 4096) (by decide) brepVkAbArm64Cert.bound_le_max
    brepVKernelAnalyticBoolMod_checkAcyclic brepVkAbImg_ok.size_lt
    (fun b hb =>
      let ⟨hc, hl⟩ := brepVkAbImg.hosts b hb
      ⟨ImageCheck.imageHostOf brepVkAbImg.core b, hc, hl, brepVkAb_noLitAddr b hb⟩)
    hmemPack halignAb hfitAb hentPack hra0
    (arm64BenchAbi.argsIn_5 hPArg0 hPArg1 hPArg2 hPArg3 hPArg4) hstack0 hmem0
    (fun _ hm =>
      let ⟨hH, hB, hT⟩ := hP0 _ hm
      vkAbPackStepV3DescTotal_nativeSpec hhNe hbNe hsbNe hdNe hFl hWt hSrc hDst hCones hGeom.1
        hH hB hRRo hT)
  obtain ⟨st1, hsteps1, hpc1, _, _, hM1⟩ := byte_eventually_exists_steps hev1
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hM1
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, _, hLive1⟩, hmE⟩ := sep_iff.mp h12
  have hLivePerm : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
      StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆ R_ro) m1 := by
    have hEq : (StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆
        ((region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen) ⋆ R_ro)) =
        (((region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen) ⋆
          StepV3SceneLiveAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat)) ⋆ R_ro) := by
      rw [← sep_assoc, sep_comm (StepV3SceneLiveAt _ _)]
    exact sep_cast hLive1 hEq
  refine ⟨st1, hsteps1, hpc1, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hLivePerm, hmE⟩, hmR⟩,
    fun s1 R_caller1 hE0 hE1 hE2 hE3 hst1 hMem1 => ?_⟩
  have hmemExp : (⟨"brep_stepv3_export", nativeSig vkStepV3ExportNativeArgs, [i64],
      brep_stepv3_export.body⟩ : Fn) ∈ brepStepExportV3Unit.mod.fns := by
    change brep_stepv3_export ∈ brepStepExportV3Mod.fns
    simp [brepStepExportV3Mod, brepStepExportV3_fns]
  have hev2 := arm64_gv2_byteStep_of_nativeSpec brepStepExportV3Unit brepStepV3Arm64Cert
    (maxB := 2048) (by decide) brepStepV3Arm64Cert.bound_le_max
    brepStepExportV3Mod_checkAcyclic brepStepV3Img_ok.size_lt
    (fun b hb =>
      let ⟨hc, hl⟩ := brepStepV3Img.hosts b hb
      ⟨ImageCheck.imageHostOf brepStepV3Img.core b, hc, hl, brepStepV3_noLitAddr b hb⟩)
    hmemExp halignV3 hfitV3 hentExp hra1
    (arm64Machine.argsIn_4 hE0 hE1 hE2 hE3) hst1 hMem1
    (fun _ hm => vkStepV3ExportTotal_nativeSpec hOutNe hdNe hBufNe hScValid hCapLe hFit hm)
  obtain ⟨st2, hsteps2, hpc2, _, _, hM2⟩ := byte_eventually_exists_steps hev2
  obtain ⟨m212, m2R, hu2R, hdj2R, h212, hm2R⟩ := sep_iff.mp hM2
  obtain ⟨m21, m2E, hu2E, hdj2E, ⟨hRc2, hBytes2⟩, hm2E⟩ := sep_iff.mp h212
  exact ⟨st2, hsteps2, hpc2, hRc2, hScValid, (brep_stepv3_export_soundness hScValid).2.2.2.1.1,
    sep_iff.mpr ⟨m212, m2R, hu2R, hdj2R, sep_iff.mpr ⟨m21, m2E, hu2E, hdj2E, hBytes2, hm2E⟩,
      hm2R⟩⟩

/-- **2. Unconditional AAPCS64 Arm64 Polyhedral Kernel `ByteSteps` Total Correctness:**
Given `VkPolyPlanarGridShellWf sh` and fitting capacities, BOTH `brep_vk_check_shell_wf` AND
`brep_vk_shell_signed_vol6` unconditionally terminate with `X0 = 1#64`, certifying
`VkPolyShellWf sh` and exact 128-bit Green-Gauss `6 * Vol` in memory! -/
theorem vkPoly_arm64_shell_wf_and_vol6_total
    {baseAddr raW raV : Int64} {offW offV : Nat}
    {sW sV : _root_.MachineData} {hdrPtr bufsPtr outPtr : BitVec 64}
    {sh : VkPolyShellModel} {caps : VkPolyCaps}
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
    (hWf : VkPolyShellWf sh) (hPlanar : VkPolyPlanarGridShellWf sh)
    (hCapsFit : sh.hdr.nVerts ≤ caps.vCap ∧ sh.hdr.nSurfs ≤ caps.sCap ∧
      sh.hdr.nFaces ≤ caps.fCap ∧ sh.hdr.nLoops ≤ caps.lCap ∧ sh.hdr.nHes ≤ caps.heCap)
    (hPW : ∀ m, PW m → VkPolyShellRoAt hdrPtr bufsPtr sh caps m)
    (hmemW : sW.dmem =⋆ PW ⋆ arm64BenchAbi.entryFrame sW raW 4096 ⋆ R_callerW)
    (hV0 : (sV.regs.getXReg .X0).toBitVec = hdrPtr)
    (hV1 : (sV.regs.getXReg .X1).toBitVec = bufsPtr)
    (hV2 : (sV.regs.getXReg .X2).toBitVec = outPtr)
    (hstackV : arm64BenchAbi.stackPre sV raV)
    (hRV : ∀ mR, RV mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR)
    (hmemV : sV.dmem =⋆ (VkPolyWordsBuf outPtr 2 ⋆ RV) ⋆
      arm64BenchAbi.entryFrame sV raV 4096 ⋆ R_callerV) :
    (∃ stW, ByteSteps brepVKernelPolyImg.image baseAddr ⟨sW, baseAddr + Int64.ofNat offW⟩ stW ∧
      stW.pc = raW ∧ (stW.data.regs.getXReg .X0).toBitVec = 1#64) ∧
    (∃ stV, ByteSteps brepVKernelPolyImg.image baseAddr ⟨sV, baseAddr + Int64.ofNat offV⟩ stV ∧
      stV.pc = raV ∧ (stV.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∃ v6 : VkPolyI128Model, v6.val = vkPolyShellSignedVol6 sh ∧
        (stV.data.dmem =⋆ (VkPolyI128At outPtr v6 ⋆ RV) ⋆
          arm64BenchAbi.exitFrame sV 4096 ⋆ R_callerV)) := by
  have hmemFnW : (⟨"brep_vk_check_shell_wf", nativeSig vkPolyCheckShellWfNativeArgs, [i64],
      brep_vk_check_shell_wf.body⟩ : Fn) ∈ brepVKernelPolyUnit.mod.fns := by
    change brep_vk_check_shell_wf ∈ brepVKernelPolyMod.fns
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  have hmemFnV : (⟨"brep_vk_shell_signed_vol6", nativeSig vkPolyShellSignedVol6NativeArgs, [i64],
      brep_vk_shell_signed_vol6.body⟩ : Fn) ∈ brepVKernelPolyUnit.mod.fns := by
    change brep_vk_shell_signed_vol6 ∈ brepVKernelPolyMod.fns
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  have hevW := arm64_gv2_byteStep_of_nativeSpec brepVKernelPolyUnit brepVKernelPolyArm64Cert
    (maxB := 4096) (by decide) brepVKernelPolyArm64Cert.bound_le_max
    brepVKernelPolyMod_checkAcyclic brepVKernelPolyImg_ok.size_lt
    (fun b hb =>
      let ⟨hc, hl⟩ := brepVKernelPolyImg.hosts b hb
      ⟨ImageCheck.imageHostOf brepVKernelPolyImg.core b, hc, hl,
        brepVKernelPoly_noLitAddr b hb⟩)
    hmemFnW halign hfit hentW hraW (arm64BenchAbi.argsIn_2 hW0 hW1) hstackW hmemW
    (fun _ hm =>
      let ⟨body, hbm, hwp⟩ :=
        vkPolyCheckShellWf_nativeSpec (X := fun _ _ _ _ => False) (hPW _ hm)
      ⟨body, hbm, wp_mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) _ _ hwp⟩)
  obtain ⟨stW, hstepsW, hpcW, _, _, hMW⟩ := byte_eventually_exists_steps hevW
  obtain ⟨_, _, _, _, h12W, _⟩ := sep_iff.mp hMW
  obtain ⟨_, _, _, _, ⟨_, hIffW⟩, _⟩ := sep_iff.mp h12W
  have hOkW : (stW.data.regs.getXReg .X0).toBitVec = 1#64 :=
    hIffW.mpr ⟨hWf, hCapsFit.1, hCapsFit.2.1, hCapsFit.2.2.1, hCapsFit.2.2.2.1, hCapsFit.2.2.2.2⟩
  have hevV := arm64_gv2_byteStep_of_nativeSpec brepVKernelPolyUnit brepVKernelPolyArm64Cert
    (maxB := 4096) (by decide) brepVKernelPolyArm64Cert.bound_le_max
    brepVKernelPolyMod_checkAcyclic brepVKernelPolyImg_ok.size_lt
    (fun b hb =>
      let ⟨hc, hl⟩ := brepVKernelPolyImg.hosts b hb
      ⟨ImageCheck.imageHostOf brepVKernelPolyImg.core b, hc, hl,
        brepVKernelPoly_noLitAddr b hb⟩)
    hmemFnV halign hfit hentV hraV (arm64BenchAbi.argsIn_3 hV0 hV1 hV2) hstackV hmemV
    (fun _ hm => vkPolyShellSignedVol6_nativeSpec hPlanar hm hRV)
  obtain ⟨stV, hstepsV, hpcV, _, _, hMV⟩ := byte_eventually_exists_steps hevV
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMV
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, v6, hV6At, hV6Eq⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨⟨stW, hstepsW, hpcW, hOkW⟩, ⟨stV, hstepsV, hpcV, hRc1, v6, hV6Eq,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hV6At, hmE⟩, hmR⟩⟩⟩

/-! ## 3. Single-Witness Compositional Curved Pipeline Total Correctness (4 Binaries) -/

/-- **3. COMPOSITIONAL 4-BINARY CURVED PIPELINE TOTAL CORRECTNESS
(`vkGrandV2_arm64_xform_curved_bool_stepv3_total`)**:
Unconditional `ByteSteps` total correctness across 4 native AAPCS64 Arm64 binaries
(`brepVkAxImg.image`, `brepVkCbImg.image`, `brepVkAbImg.image`, `brepStepV3Img.image`):
1. **Stage 1 (`AnalyticXform`)**: transforms `sh` via `brep_vkax_xform_shell` (`X0 = 1#64`),
   proving `VkabShellWatertight outSh` and `VkabShellConesOk outSh outSh.hdr.flags` for
   `outSh := vkaxXformShell mat sh`;
2. **Stage 2 (`CurvedBool` — paired over its own C ABI witness structs)**: executes all 5 curved
   Boolean stages on `brepVkCbImg.image` (`plane_quadric_conic`, `certify_curve_on_pair`,
   `lift_uv_and_classify_cells`, `select_bool_faces`, `verify_curved_stitch`; `X0 = 1#64` on all
   5 stages), certifying 2-chain flux conservation (`∂(∂C) = 0`) and biconditional BFS shell
   partition;
3. **Stages 3 & 4 (`AnalyticBool` pack → `StepExportV3` on the mathematically threaded `outSh`)**:
   uses Stage 1's proved `VkabShellWatertight outSh` and `VkabShellConesOk outSh` to pack `outSh`
   via `brep_vkab_pack_step_v3_desc` (`X0 = 1#64`) and directly chains the live packed heap
   `StepV3SceneLiveAt descPtr sc` into `brep_stepv3_export` (`X0 = 1#64`, `StepV3SceneValid sc`,
   `StepV3Wr5Valid sc`, exact ISO 10303-21 `stepV3ExportBytes sc` in `stE.data.dmem`)! -/
theorem vkGrandV2_arm64_xform_curved_bool_stepv3_total
    {baseAx baseCb baseAb baseV3 raX raCb1 raCb2 raCb3 raCb4 raCb5 raP raE : Int64}
    {oX oCb1 oCb2 oCb3 oCb4 oCb5 oP oE : Nat}
    {sX sCb1 sCb2 sCb3 sCb4 sCb5 sP : _root_.MachineData}
    {matPtr inHPtr inBPtr outBPtr outHPtr : BitVec 64}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs}
    {inC outC : VkaxShellCaps} {RX RX_c : Mem 64 → Prop}
    {plPtr qPtr outConPtr : BitVec 64} {pl q : VkabSurfModel}
    {R1_ro R1_c : Mem 64 → Prop} {mR1 : Mem 64}
    {saPtr sbPtr ptsPtr nPtsBv tolNumBv tolDenBv : BitVec 64}
    {sa sb : VkabSurfModel} {pts : List VkcbCurveSampleModel} {R2_c : Mem 64 → Prop} {m2 : Mem 64}
    {fsPtr solPtr cellsPtr nCellsBv outClsPtr scrPtr bufCbPtr : BitVec 64}
    {faceSurf : VkabSurfModel} {otherSol : VkabSolidDescModel}
    {cells : List VkcbUvCellModel} {capCb : Nat} {R3_ro R3_c : Mem 64 → Prop} {mR3 : Mem 64}
    {opBv sideAPtr sideBPtr outAPtr outCbBPtr : BitVec 64}
    {cellsA cellsB : List VkcbCellClassModel} {R4_ro R4_c : Mem 64 → Prop} {mR4 : Mem 64}
    {hdrStPtr hesPtr outShellPtr qStitchPtr outNPtr : BitVec 64}
    {hdrSt : VkcbStitchHdrModel} {hes : List VkcbStitchHeModel}
    {R5_ro R5_c : Mem 64 → Prop} {mR5 : Mem 64}
    {sbPackPtr stepFlags descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {srcCaps dstCaps : VkabShellCaps} {P_pack R_ro R_packC : Mem 64 → Prop}
    (halignAx : baseAx.toUInt64.toNat % 4 = 0)
    (hfitAx : baseAx.toUInt64.toNat + brepVkAxImg.image.text.size < 2 ^ 64)
    (heX : brepVkAxImg.image.entry? "brep_vkax_xform_shell" = some oX)
    (hraX : RaOutsideImage baseAx brepVkAxImg.image.text.size raX)
    (hX0 : (sX.regs.getXReg .X0).toBitVec = matPtr)
    (hX1 : (sX.regs.getXReg .X1).toBitVec = inHPtr)
    (hX2 : (sX.regs.getXReg .X2).toBitVec = inBPtr)
    (hX3 : (sX.regs.getXReg .X3).toBitVec = outBPtr)
    (hX4 : (sX.regs.getXReg .X4).toBitVec = outHPtr)
    (hstackX : arm64BenchAbi.stackPre sX raX)
    (hXNe : matPtr ≠ 0#64 ∧ inHPtr ≠ 0#64 ∧ inBPtr ≠ 0#64 ∧ outBPtr ≠ 0#64 ∧ outHPtr ≠ 0#64)
    (hXOptNe : (sh.ctrlPts.length > 0 → outP.ctrlPts ≠ 0#64) ∧
      (sh.knots.length > 0 → outP.knots ≠ 0#64) ∧
      (sh.pcurvePts.length > 0 → outP.pcurvePts ≠ 0#64) ∧
      (sh.pcurves.length > 0 → outP.pcurves ≠ 0#64))
    (hXOk : VkaxXformShellOk mat sh inC outC)
    (hWt : VkabShellWatertight sh) (hCones : VkabShellConesOk sh sh.hdr.flags)
    (hXRo : ∀ mR, RX mR → VkaxMat3RoAt matPtr mat mR ∧ VkaxShellHdrRoAt inHPtr sh.hdr mR ∧
      VkaxShellBufsDescRoAt inBPtr inP inC mR ∧ VkaxShellArraysRoAt inP sh mR ∧
      VkaxShellBufsDescRoAt outBPtr outP outC mR)
    (hXMem : sX.dmem =⋆
      ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
        VkaxWord64Slots outHPtr 14) ⋆ RX) ⋆
      arm64BenchAbi.entryFrame sX raX 4096 ⋆ RX_c)
    (halignCb : baseCb.toUInt64.toNat % 4 = 0)
    (hfitCb : baseCb.toUInt64.toNat + brepVkCbImg.image.text.size < 2 ^ 64)
    (heCb1 : brepVkCbImg.image.entry? "brep_vkcb_plane_quadric_conic" = some oCb1)
    (heCb2 : brepVkCbImg.image.entry? "brep_vkcb_certify_curve_on_pair" = some oCb2)
    (heCb3 : brepVkCbImg.image.entry? "brep_vkcb_lift_uv_and_classify_cells" = some oCb3)
    (heCb4 : brepVkCbImg.image.entry? "brep_vkcb_select_bool_faces" = some oCb4)
    (heCb5 : brepVkCbImg.image.entry? "brep_vkcb_verify_curved_stitch" = some oCb5)
    (hraCb1 : RaOutsideImage baseCb brepVkCbImg.image.text.size raCb1)
    (hraCb2 : RaOutsideImage baseCb brepVkCbImg.image.text.size raCb2)
    (hraCb3 : RaOutsideImage baseCb brepVkCbImg.image.text.size raCb3)
    (hraCb4 : RaOutsideImage baseCb brepVkCbImg.image.text.size raCb4)
    (hraCb5 : RaOutsideImage baseCb brepVkCbImg.image.text.size raCb5)
    (hA1 : (sCb1.regs.getXReg .X0).toBitVec = plPtr ∧ (sCb1.regs.getXReg .X1).toBitVec = qPtr ∧
      (sCb1.regs.getXReg .X2).toBitVec = outConPtr ∧ arm64BenchAbi.stackPre sCb1 raCb1)
    (hP1 : plPtr ≠ 0#64 ∧ qPtr ≠ 0#64 ∧ outConPtr ≠ 0#64 ∧ R1_ro mR1 ∧
      VkabSurfRoAt plPtr pl mR1 ∧ VkabSurfRoAt qPtr q mR1 ∧
      (sCb1.dmem =⋆ (VkcbConic2DSlot outConPtr ⋆ Eq mR1) ⋆
        arm64BenchAbi.entryFrame sCb1 raCb1 4096 ⋆ R1_c))
    (hA2 : (sCb2.regs.getXReg .X0).toBitVec = saPtr ∧ (sCb2.regs.getXReg .X1).toBitVec = sbPtr ∧
      (sCb2.regs.getXReg .X2).toBitVec = ptsPtr ∧ (sCb2.regs.getXReg .X3).toBitVec = nPtsBv ∧
      (sCb2.regs.getXReg .X4).toBitVec = tolNumBv ∧ (sCb2.regs.getXReg .X5).toBitVec = tolDenBv ∧
      arm64BenchAbi.stackPre sCb2 raCb2)
    (hP2 : saPtr ≠ 0#64 ∧ sbPtr ≠ 0#64 ∧ ptsPtr ≠ 0#64 ∧
      VkcbSurfRoAt saPtr sa m2 ∧ VkcbSurfRoAt sbPtr sb m2 ∧
      nPtsBv.toNat = pts.length ∧ pts.length < 2 ^ 58 ∧
      (∀ (k : Nat) (hk : k < pts.length),
        VkcbCurveSampleRoAt (ptsPtr + BitVec.ofNat 64 (32 * k)) (pts[k]'hk) m2) ∧
      (sCb2.dmem =⋆ Eq m2 ⋆ arm64BenchAbi.entryFrame sCb2 raCb2 4096 ⋆ R2_c))
    (hA3 : (sCb3.regs.getXReg .X0).toBitVec = fsPtr ∧ (sCb3.regs.getXReg .X1).toBitVec = solPtr ∧
      (sCb3.regs.getXReg .X2).toBitVec = cellsPtr ∧ (sCb3.regs.getXReg .X3).toBitVec = nCellsBv ∧
      (sCb3.regs.getXReg .X4).toBitVec = outClsPtr ∧ (sCb3.regs.getXReg .X5).toBitVec = scrPtr ∧
      arm64BenchAbi.stackPre sCb3 raCb3)
    (hP3 : fsPtr ≠ 0#64 ∧ solPtr ≠ 0#64 ∧ cellsPtr ≠ 0#64 ∧ outClsPtr ≠ 0#64 ∧
      scrPtr ≠ 0#64 ∧ bufCbPtr ≠ 0#64 ∧ R3_ro mR3 ∧
      nCellsBv.toNat = cells.length ∧ cells.length < 2 ^ 58 ∧
      VkcbSurfRoAt fsPtr faceSurf mR3 ∧ VkcbSolidDescRoAt solPtr otherSol mR3 ∧
      VkcbCsgScratchHdrRoAt scrPtr bufCbPtr capCb mR3 ∧
      (∀ (k : Nat) (hk : k < cells.length),
        VkcbUvCellRoAt (cellsPtr + BitVec.ofNat 64 (32 * k)) (cells[k]'hk) mR3) ∧
      (sCb3.dmem =⋆ (VkcbWord64Slots outClsPtr cells.length ⋆
        VkcbWord64Slots bufCbPtr capCb ⋆ Eq mR3) ⋆
        arm64BenchAbi.entryFrame sCb3 raCb3 4096 ⋆ R3_c))
    (hA4 : (sCb4.regs.getXReg .X0).toBitVec = opBv ∧ (sCb4.regs.getXReg .X1).toBitVec = sideAPtr ∧
      (sCb4.regs.getXReg .X2).toBitVec = sideBPtr ∧ arm64BenchAbi.stackPre sCb4 raCb4)
    (hP4 : sideAPtr ≠ 0#64 ∧ sideBPtr ≠ 0#64 ∧ R4_ro mR4 ∧
      VkcbSideBufRoAt sideAPtr outAPtr cellsA mR4 ∧ VkcbSideBufRoAt sideBPtr outCbBPtr cellsB mR4 ∧
      (sCb4.dmem =⋆
        (VkcbWord64Slots outAPtr cellsA.length ⋆ VkcbWord64Slots outCbBPtr cellsB.length ⋆ Eq mR4) ⋆
        arm64BenchAbi.entryFrame sCb4 raCb4 4096 ⋆ R4_c))
    (hA5 : (sCb5.regs.getXReg .X0).toBitVec = hdrStPtr ∧ (sCb5.regs.getXReg .X1).toBitVec = hesPtr ∧
      (sCb5.regs.getXReg .X2).toBitVec = outShellPtr ∧
      (sCb5.regs.getXReg .X3).toBitVec = qStitchPtr ∧
      (sCb5.regs.getXReg .X4).toBitVec = outNPtr ∧ arm64BenchAbi.stackPre sCb5 raCb5)
    (hP5 : hdrStPtr ≠ 0#64 ∧ hesPtr ≠ 0#64 ∧ outShellPtr ≠ 0#64 ∧ qStitchPtr ≠ 0#64 ∧
      outNPtr ≠ 0#64 ∧ R5_ro mR5 ∧ VkcbStitchHdrRoAt hdrStPtr hdrSt mR5 ∧
      hes.length = hdrSt.nHes ∧ hes.length < 2 ^ 57 ∧
      (∀ (h : Nat) (hh : h < hes.length),
        VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) mR5) ∧
      (sCb5.dmem =⋆ (VkcbWord64Slots outShellPtr hdrSt.nFaces ⋆
        VkcbWord64Slots qStitchPtr hdrSt.queueCap ⋆
        (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆ Eq mR5) ⋆
        arm64BenchAbi.entryFrame sCb5 raCb5 4096 ⋆ R5_c))
    (hV1 : VkcbPlaneQuadricValid pl q)
    (hV2 : VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat)
    (hV3 : VkcbLiftClassifyValid faceSurf otherSol cells ∧ otherSol.nodes.length ≤ capCb)
    (hV4 : opBv.toNat ≤ 2 ∧ VkcbSelectSideValid cellsA ∧ VkcbSelectSideValid cellsB)
    (hV5 : VkcbStitchValid hdrSt hes ∧ hdrSt.nFaces ≤ hdrSt.queueCap)
    (halignAb : baseAb.toUInt64.toNat % 4 = 0)
    (hfitAb : baseAb.toUInt64.toNat + brepVkAbImg.image.text.size < 2 ^ 64)
    (heP : brepVkAbImg.image.entry? "brep_vkab_pack_step_v3_desc" = some oP)
    (hraP : RaOutsideImage baseAb brepVkAbImg.image.text.size raP)
    (hP0 : (sP.regs.getXReg .X0).toBitVec = outHPtr)
    (hP1' : (sP.regs.getXReg .X1).toBitVec = outBPtr)
    (hP2' : (sP.regs.getXReg .X2).toBitVec = sbPackPtr)
    (hP3' : (sP.regs.getXReg .X3).toBitVec = stepFlags)
    (hP4' : (sP.regs.getXReg .X4).toBitVec = descPtr)
    (hstackP : arm64BenchAbi.stackPre sP raP)
    (hPNe : sbPackPtr ≠ 0#64 ∧ descPtr ≠ 0#64 ∧ bufPtr ≠ 0#64 ∧ outLenPtr ≠ 0#64)
    (hFlEq : stepFlags.toNat = (vkaxXformShell mat sh).hdr.flags)
    (hFlMax : stepFlags.toNat ≤ vkabStepMaxFlags)
    (hSrcFit : VkabShellCapsFit (vkaxXformShell mat sh).hdr srcCaps)
    (hDstFit : VkabStepV3BufCapsFit (vkaxXformShell mat sh).hdr dstCaps)
    (hGeom : VkabShellStepGeomReady (vkaxXformShell mat sh) stepFlags.toNat)
    (hCapLe : capBv.toNat ≤ stepV3MaxCap)
    (hFit : (stepV3ExportBytes
      (vkabShellToStepV3Scene (vkaxXformShell mat sh) stepFlags.toNat)).length ≤ capBv.toNat)
    (hPPack : ∀ m, P_pack m →
      VkabShellHdrRoAt outHPtr (vkaxXformShell mat sh).hdr m ∧
      VkabShellBufsRoAt outBPtr (vkaxXformShell mat sh) srcCaps m ∧
      VkabStepV3TargetRegion sbPackPtr descPtr (vkaxXformShell mat sh).hdr dstCaps
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) m)
    (hRRo : ∀ mR, (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) mR →
      VkabShellHdrRoAt outHPtr (vkaxXformShell mat sh).hdr mR ∧
      VkabShellBufsRoAt outBPtr (vkaxXformShell mat sh) srcCaps mR)
    (hPMem : sP.dmem =⋆ P_pack ⋆ arm64BenchAbi.entryFrame sP raP 4096 ⋆ R_packC)
    (halignV3 : baseV3.toUInt64.toNat % 4 = 0)
    (hfitV3 : baseV3.toUInt64.toNat + brepStepV3Img.image.text.size < 2 ^ 64)
    (heE : brepStepV3Img.image.entry? "brep_stepv3_export" = some oE)
    (hraE : RaOutsideImage baseV3 brepStepV3Img.image.text.size raE) :
    let outSh := vkaxXformShell mat sh
    let sc := vkabShellToStepV3Scene outSh stepFlags.toNat
    (∃ stX, ByteSteps brepVkAxImg.image baseAx ⟨sX, baseAx + Int64.ofNat oX⟩ stX ∧
      stX.pc = raX ∧ (stX.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      VkabShellWatertight outSh ∧ VkabShellConesOk outSh outSh.hdr.flags) ∧
    (∃ st1' st2' st3' st4' st5',
      ByteSteps brepVkCbImg.image baseCb ⟨sCb1, baseCb + Int64.ofNat oCb1⟩ st1' ∧
      st1'.pc = raCb1 ∧ (st1'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ByteSteps brepVkCbImg.image baseCb ⟨sCb2, baseCb + Int64.ofNat oCb2⟩ st2' ∧
      st2'.pc = raCb2 ∧ (st2'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ByteSteps brepVkCbImg.image baseCb ⟨sCb3, baseCb + Int64.ofNat oCb3⟩ st3' ∧
      st3'.pc = raCb3 ∧ (st3'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ByteSteps brepVkCbImg.image baseCb ⟨sCb4, baseCb + Int64.ofNat oCb4⟩ st4' ∧
      st4'.pc = raCb4 ∧ (st4'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ByteSteps brepVkCbImg.image baseCb ⟨sCb5, baseCb + Int64.ofNat oCb5⟩ st5' ∧
      st5'.pc = raCb5 ∧ (st5'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (∀ e, vkcbEdgeBoundaryFlux hes e = 0) ∧ (∀ v, vkcbVertBoundaryFlux hes v = 0) ∧
      let (shells, nShells) := vkcbBfsDecomposeShells hes hdrSt.nFaces
      1 ≤ nShells ∧
      (∀ f1 f2, f1 < hdrSt.nFaces → f2 < hdrSt.nFaces →
        (shells.getD f1 0 = shells.getD f2 0 ↔ vkcbFaceReachable hes f1 f2))) ∧
    (∃ stP, ByteSteps brepVkAbImg.image baseAb ⟨sP, baseAb + Int64.ofNat oP⟩ stP ∧
      stP.pc = raP ∧ (stP.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∀ (sE : _root_.MachineData) (R_expC : Mem 64 → Prop),
        (sE.regs.getXReg .X0).toBitVec = descPtr → (sE.regs.getXReg .X1).toBitVec = bufPtr →
        (sE.regs.getXReg .X2).toBitVec = capBv → (sE.regs.getXReg .X3).toBitVec = outLenPtr →
        arm64BenchAbi.stackPre sE raE →
        (sE.dmem =⋆
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
            StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
          arm64BenchAbi.entryFrame sE raE 2048 ⋆ R_expC) →
        ∃ stE, ByteSteps brepStepV3Img.image baseV3 ⟨sE, baseV3 + Int64.ofNat oE⟩ stE ∧
          stE.pc = raE ∧ (stE.data.regs.getXReg .X0).toBitVec = 1#64 ∧
          StepV3SceneValid sc ∧ StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
          (stE.data.dmem =⋆
            (bytes bufPtr (stepV3ExportBytes sc) ⋆
              region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
                (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
              cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
              StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
            arm64BenchAbi.exitFrame sE 2048 ⋆ R_expC)) := by
  obtain ⟨stX, hsX, hpX, hrX, _, hWtOut, hConesOut⟩ :=
    vkAx_arm64_xform_shell_total halignAx hfitAx heX hraX hX0 hX1 hX2 hX3 hX4 hstackX
      hXNe.1 hXNe.2.1 hXNe.2.2.1 hXNe.2.2.2.1 hXNe.2.2.2.2
      hXOptNe.1 hXOptNe.2.1 hXOptNe.2.2.1 hXOptNe.2.2.2 hXOk hWt hCones hXRo hXMem
  obtain ⟨⟨st1', hs1, hp1, hr1, _⟩, ⟨st2', hs2, hp2, hr2⟩, ⟨st3', hs3, hp3, hr3, _⟩,
    ⟨st4', hs4, hp4, hr4, _⟩, ⟨st5', hs5, hp5, hr5, hfE, hfV, hnS, hReach⟩⟩ :=
    vkcb_arm64_curved_bool_pipeline_total halignCb hfitCb heCb1 heCb2 heCb3 heCb4 heCb5
      hraCb1 hraCb2 hraCb3 hraCb4 hraCb5 hA1 hP1 hA2 hP2 hA3 hP3 hA4 hP4 hA5 hP5
      hV1 hV2 hV3 hV4 hV5
  have hConesFlags : VkabShellConesOk (vkaxXformShell mat sh) stepFlags.toNat := by
    rw [hFlEq]; exact hConesOut
  obtain ⟨stP, hsP, hpP, hrP, _, hStepE⟩ :=
    vkAb_arm64_pack_then_stepv3_total halignAb hfitAb heP hraP hP0 hP1' hP2' hP3' hP4' hstackP
      hXNe.2.2.2.2 hXNe.2.2.2.1 hPNe.1 hPNe.2.1 hPNe.2.2.1 hPNe.2.2.2
      hFlMax hWtOut hSrcFit hDstFit hConesFlags hGeom hCapLe hFit hPPack hRRo hPMem
      halignV3 hfitV3 heE hraE
  exact ⟨⟨stX, hsX, hpX, hrX, hWtOut, hConesOut⟩,
    ⟨st1', st2', st3', st4', st5', hs1, hp1, hr1, hs2, hp2, hr2, hs3, hp3, hr3, hs4, hp4, hr4,
      hs5, hp5, hr5, hfE, hfV, hnS, hReach⟩,
    ⟨stP, hsP, hpP, hrP, hStepE⟩⟩

/-! ## 4. Unified 8-Binary + FLINT Escalation Full-Kernel Grand V2 Theorem (Arm64) -/

/-- **4. FLAGSHIP UNIFIED 8-BINARY AAPCS64 Arm64 FULL-KERNEL GRAND TOTAL-CORRECTNESS THEOREM
(`vkGrandV2_arm64_full_kernel_total_and_sound`)**:
Single closed machine-code theorem with 9 explicit conjuncts uniting ALL **8 verified AAPCS64
Arm64 V-Kernel binaries** + arbitrary-degree **`VKernelFlintBridge`** escalation (companion
per-binary full-buffer `ByteSteps` total-correctness theorems live alongside in
`vkAb_arm64_pack_then_stepv3_total`, `vkPoly_arm64_shell_wf_and_vol6_total`,
`vkGrandV2_arm64_xform_curved_bool_stepv3_total`, and the imported per-binary soundness modules):
1. **`NativeBRepVKernelPoly`** (`brepVKernelPolyImg.image`): closed `byteSem` specs for
   `brep_vk_gcd_u64` and `brep_vk_orient2d`;
2. **`NativeBRepVKernelAlg`** (`brepVKernelAlgImg.image`): closed `byteSem` spec for
   `brep_vkalg_bi_gcd_u64`;
3. **`NativeBRepVKernelCurvedSsi`** (`brepVkSsiImg.image`): closed `byteSem` spec for
   `brep_vkssi_check_surf`;
4. **`NativeBRepVKernelAnalyticBool`** (`brepVkAbImg.image`): closed `byteSem` spec for
   `brep_vkab_check_surf` + concrete zero-hypothesis CSG inside `ByteSteps` witness (`X0 = 1#64`,
   `vkabSolidSet3 witVkAbSol`);
5. **`NativeBRepStepExportV3`** (`brepStepV3Img.image`): closed `byteSem` spec for
   `brep_stepv3_check_ax2`;
6. **`NativeBRepVKernelCad3D` v2 Autonomous** (`brepVkCad3dImg.image`): closed `byteSem` spec for
   `brep_vkcad3d_check_surf` + general curved quadric autonomous CAD totality (`AtotalCadWf`,
   exact Requicha `SetEq3`, 2-chain boundary flux conservation `∂(∂C) = 0`) + unconditional
   curved validity discharges for concentric spheres `Sphere(5)` vs `Sphere(3)` AND the infinite
   parametric capped vertical cylinder family `Cyl(5, [zA0, zA1])` vs `Cyl(3, [zB0, zB1])` +
   concrete `brep_vkcad3d_isqrt64` `ByteSteps` witness (`X0 = 1000#64`);
7. **`NativeBRepVKernelAnalyticXform`** (`brepVkAxImg.image`): concrete zero-hypothesis curved
   cylinder `brep_vkax_xform_surf` `ByteSteps` witness (`X0 = 1#64`, `VkabSurfValid`, exact
   `CReal³` halfspace equivariance);
8. **`NativeBRepVKernelCurvedBool`** (`brepVkCbImg.image`): closed `byteSem` spec for
   `brep_vkcb_check_surf` + concrete zero-hypothesis tilted-plane-cylinder ellipse `ByteSteps`
   witness (`X0 = 1#64`, `kind = vkcbConicEllipse`, exact `CReal` conic zero-set identity);
9. **`VKernelFlintBridge`**: concrete `deg = 36 > 32` witness (`vkAlgRealRootsAll ... 2`) +
   arbitrary-degree `d : Nat` FLINT root-isolation totality. -/
theorem vkGrandV2_arm64_full_kernel_total_and_sound :
    -- (1) Binary 1: VKernelPoly closed byteSem specs (`gcd_u64` + `orient2d`)
    ((∀ a b : UInt64,
        brepVKernelPolyImg.image.Spec byteSem (vkPolyGcdU64Dom a b) "brep_vk_gcd_u64"
          (vkPolyGcdU64Abi a b) (vkPolyGcdU64Post a b)) ∧
     (∀ au av bu bv cu cv : UInt64,
        brepVKernelPolyImg.image.Spec byteSem (vkPolyOrient2dDom au av bu bv cu cv)
          "brep_vk_orient2d"
          (vkPolyOrient2dAbi au av bu bv cu cv) (vkPolyOrient2dPost au av bu bv cu cv))) ∧
    -- (2) Binary 2: VKernelAlg closed byteSem spec
    (∀ a b : UInt64, brepVKernelAlgImg.image.Spec byteSem (vkAlgBiGcdU64Dom a b)
      "brep_vkalg_bi_gcd_u64" (vkAlgBiGcdU64Abi a b) (vkAlgBiGcdU64Post a b)) ∧
    -- (3) Binary 3: VKernelCurvedSsi closed byteSem spec
    brepVkSsiImg.image.Spec byteSem vkSsiCheckSurfDom "brep_vkssi_check_surf"
      vkSsiCheckSurfAbi vkSsiCheckSurfPost ∧
    -- (4) Binary 4: VKernelAnalyticBool closed byteSem + concrete ByteSteps witness
    (brepVkAbImg.image.Spec byteSem vkAbCheckSurfDom "brep_vkab_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfPost ∧
     ∃ off s st', brepVkAbImg.image.entry? "brep_vkab_classify_point_csg" = some off ∧
       off < brepVkAbImg.image.text.size ∧ arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
       ByteSteps brepVkAbImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
       st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
       vkabSolidSet3 witVkAbSol
         (CReal.ofRat (witVkAbPt.x : Rat), CReal.ofRat (witVkAbPt.y : Rat),
          CReal.ofRat (witVkAbPt.z : Rat))) ∧
    -- (5) Binary 5: StepExportV3 closed byteSem spec
    brepStepV3Img.image.Spec byteSem vkStepV3CheckAx2Dom "brep_stepv3_check_ax2"
      vkStepV3CheckAx2Abi vkStepV3CheckAx2Post ∧
    -- (6) Binary 6: VKernelCad3D v2 Autonomous (curved SetEq3 + flux + spheres/cyls + witness)
    (brepVkCad3dImg.image.Spec byteSem vkAbCheckSurfDom "brep_vkcad3d_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfPost ∧
     (∀ (solA solB : VkabSolidDescModel) (op : Nat),
        VkCad3dAutoCurvedPairValid solA solB → op ≤ 2 →
        let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
        let fibers := vkCad3dBuildAutonomousFibers solA solB evs
        let samps := (vkCad3dBuildBase2D fibers).2
        let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
        ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
          (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
          vkCad3dBuildComplexAuto solA solB [] = some cx ∧
          vkCad3dBuildAutonomous solA solB [] op = some res ∧
          AtotalCadWf cx.base cx.cells3 cx.adjs ∧
          SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
            (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
          (∀ fluxFn : Nat → CReal,
            atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
              atotalTotalBoundaryFlux fluxFn res.bndFaces)) ∧
     VkCad3dAutoCurvedPairValid (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3) ∧
     (∀ zA0 zA1 zB0 zB1 : Int,
        -100 ≤ zA0 → zA0 < zA1 → zA1 ≤ 100 → -100 ≤ zB0 → zB0 < zB1 → zB1 ≤ 100 →
        VkCad3dAutoCurvedPairValid
          (vkCad3dAutoCappedCylSolid 5 zA0 zA1) (vkCad3dAutoCappedCylSolid 3 zB0 zB1)) ∧
     (∃ off s st', brepVkCad3dImg.image.entry? "brep_vkcad3d_isqrt64" = some off ∧
       off < brepVkCad3dImg.image.text.size ∧ arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
       ByteSteps brepVkCad3dImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
       st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1000#64)) ∧
    -- (7) Binary 7: VKernelAnalyticXform concrete curved cylinder ByteSteps witness
    (∃ off s st', brepVkAxImg.image.entry? "brep_vkax_xform_surf" = some off ∧
      off < brepVkAxImg.image.text.size ∧ arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkAxImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      VkabSurfValid (vkaxXformSurf witVkAxMat witVkAxCyl) ∧
      ∀ (inward : Nat) (p : Pt3),
        vkabSurfHalfSet3 (vkaxXformSurf witVkAxMat witVkAxCyl) inward
          (vkaxApplyRigidReal witVkAxMat p) ↔ vkabSurfHalfSet3 witVkAxCyl inward p) ∧
    -- (8) Binary 8: VKernelCurvedBool closed byteSem + tilted plane-cylinder ellipse + CReal id
    (brepVkCbImg.image.Spec byteSem vkAbCheckSurfDom "brep_vkcb_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfPost ∧
     ∃ off s st', brepVkCbImg.image.entry? "brep_vkcb_plane_quadric_conic" = some off ∧
       off < brepVkCbImg.image.text.size ∧ arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
       ByteSteps brepVkCbImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
       st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
       (vkcbPlaneQuadricConic witVkcbTiltPlane witVkcbCylR10).kind = vkcbConicEllipse ∧
       ∀ u v : CReal,
         vkcbEvalConicReal (vkcbPlaneQuadricConic witVkcbTiltPlane witVkcbCylR10) u v =
           (0 : CReal) ↔
           vkabSurfEvalReal witVkcbCylR10
             (vkcbPlanePointReal witVkcbTiltPlane u v) = (0 : CReal)) ∧
    -- (9) VKernelFlintBridge arbitrary-degree escalation (`deg = 36 > 32` witness)
    (zPolyDeg vkAlgFlintDeg36Poly = 36 ∧ vkAlgMaxDeg < zPolyDeg vkAlgFlintDeg36Poly ∧
     vkAlgRealRootsAll vkAlgFlintDeg36Poly 2 ∧
     ∀ (p : FmpzPoly), zPolyNormalise p ≠ [] →
       ∃ (Psf : FmpzPoly) (ivals : List (Rat × Rat)) (roots : List (FmpzPoly × CComplex)),
         RealRootCert (qPolyOfZPoly p 1) ivals roots ∧
         vkAlgRealRootsAll p roots.length ∧
         (∀ (i : Nat) (hr : i < roots.length) (hi : i < ivals.length),
           vkAlgIsoBracket Psf (vkAlgRatOfRat (ivals[i]'hi).1)
             (vkAlgRatOfRat (ivals[i]'hi).2) (roots[i]'hr).2.1)) := by
  obtain ⟨offA, sA, stA, heA, hoA, hstA, hsA, hpA, hrA, _, hSetA⟩ :=
    vkAb_arm64_classify_csg_inside_witness
  obtain ⟨offC, sC, stC, heC, hoC, hstC, hsC, hpC, hrC⟩ := vkCad3d_arm64_isqrt64_witness
  obtain ⟨offX, sX, stX, heX, hoX, hstX, hsX, hpX, hrX, hVX, hEqX⟩ :=
    vkAx_arm64_xform_surf_cyl_witness
  obtain ⟨offB, sB, stB, heB, hoB, hstB, hsB, hpB, hrB, hKB, hIdB⟩ :=
    vkcb_arm64_plane_quadric_conic_ellipse_witness
  obtain ⟨hDeg36, hGt32, _, hAll2, _, _⟩ := vkalg_flint_deg36_witness
  refine ⟨⟨vkPolyGcdU64_arm64_spec, vkPolyOrient2d_arm64_spec⟩,
    vkAlgBiGcdU64_arm64_spec, vkSsiCheckSurf_arm64_spec,
    ⟨vkAbCheckSurf_arm64_spec, offA, sA, stA, heA, hoA, hstA, hsA, hpA, hrA, hSetA⟩,
    vkStepV3CheckAx2_arm64_spec,
    ⟨vkCad3dCheckSurf_arm64_spec,
     fun _ _ _ hPair hop => vkCad3d_autonomous_curved_delineable_total_and_sound hPair hop,
     vkCad3d_autonomous_concentric_spheres_valid,
     vkCad3d_autonomous_capped_cyl_pair_valid,
     ⟨offC, sC, stC, heC, hoC, hstC, hsC, hpC, hrC⟩⟩,
    ⟨offX, sX, stX, heX, hoX, hstX, hsX, hpX, hrX, hVX, hEqX⟩,
    ⟨vkcbCheckSurf_arm64_spec, offB, sB, stB, heB, hoB, hstB, hsB, hpB, hrB, hKB, hIdB⟩,
    ⟨hDeg36, hGt32, hAll2, fun _ hne => vkalg_flint_root_isolation_exists_total hne⟩⟩

#assert_std3 vkAb_arm64_pack_then_stepv3_total
#assert_std3 vkPoly_arm64_shell_wf_and_vol6_total
#assert_std3 vkGrandV2_arm64_xform_curved_bool_stepv3_total
#assert_std3 vkGrandV2_arm64_full_kernel_total_and_sound

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelGrandV2Soundness
