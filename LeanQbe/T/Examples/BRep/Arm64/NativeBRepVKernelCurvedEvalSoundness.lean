/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedEval
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalCallSpecs
import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedEvalMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` Soundness for `NativeBRepVKernelCurvedEval`
  (`Arm64/NativeBRepVKernelCurvedEvalSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
Unconditional closed Arm-XML `ByteSteps` total correctness across ALL 6 exports:
1. `vkce_arm64_arrange_uv_2d_total` (`brep_vkce_arrange_uv_2d`)
2. `vkce_arm64_uv_point_winding_total` (`brep_vkce_uv_point_winding`)
3. `vkce_arm64_check_surf_total` (`brep_vkce_check_surf`)
4. `vkce_arm64_certify_ssi_monotone_chain_total` (`brep_vkce_certify_ssi_monotone_chain`)
5. `vkce_arm64_accumulate_poly_vol_area_total` (`brep_vkce_accumulate_poly_vol_area`)
6. `vkce_arm64_merge_shell_vol_bounds_total` (`brep_vkce_merge_shell_vol_bounds`)
7. `vkce_arm64_merge_hollow_box_witness`: concrete `X0 = 1#64` non-vacuity `ByteSteps`
   execution witness running `brep_vkce_merge_shell_vol_bounds` on the `[0, 10]^3 \ [2, 8]^3`
   hollow-box solid (`6 * V = 4704 > 0`, `2 * Area = 1632`, `nOuter = 1`, `nCavity = 1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedEvalSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedEval
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedEval

/-! ## 1. Closed Host-Free Arm-XML `stepB`/`ByteSteps` Lifter -/

private theorem arm64_vkce_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_vkce_baseAlign_of_byteSteps {img : CodeImage} {baseAddr ra : Int64}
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

private noncomputable abbrev arm64VkCeByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64VkCeByteSemBridge : ByteSemBridge arm64VkCeByteSemOps where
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
  hBaseOfByteSteps := arm64_vkce_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_vkce_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_vkce_fit0 {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem arm64_vkce_ra_outside (sz : Nat) : RaOutsideImage 0x400000 sz 0x1234 :=
  Or.inl (by decide)

private theorem arm64_vkce_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCeImg.image.text.size < 2 ^ 64)
    (hent : brepVkCeImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVkCeImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m → brepVKernelCurvedEvalUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVkCeImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨hc, hload⟩ := brepVkCeImg.hosts baseAddr hfit
  have hnoLit := brepVkCe_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelCurvedEvalUnit brepVkCeArm64Cert
    brepVKernelCurvedEvalMod_checkAcyclic rfl (ImageCheck.imageHostOf brepVkCeImg.core baseAddr) hc
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hload) hmem
  let b := brepVkCeArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVkCeArm64Cert.bound_le_max fn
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
  have hevHost := abi_of_returns arm64BenchAbi (ImageCheck.imageHostOf brepVkCeImg.core baseAddr)
    hfnSpec (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : arm64BenchAbi.T.mach.labelAddr (ImageCheck.imageHostOf brepVkCeImg.core baseAddr) fn =
      baseAddr + Int64.ofNat off :=
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).entry_label_eq hload hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually
      (armTarget.mach.step (ImageCheck.imageHostOf brepVkCeImg.core baseAddr))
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
  exact arm64VkCeByteSemBridge.eventually_byte_of_eventually_host halign hload
    brepVkCeImg_ok.size_lt hnoLit hra (fun _ h => h.1) hevHost'

private theorem arm64_vkce_exists_init_4096 (payload : List UInt8)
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

private theorem arm64_vkce_sep_replace {P1 P2 A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ A ⋆ B) m) (hImpl : ∀ mx, P1 mx → P2 mx) : (P2 ⋆ A ⋆ B) m := by
  obtain ⟨m12, mB, hu1, hd1, h12, hmB⟩ := sep_iff.mp h
  obtain ⟨m1, mA, hu2, hd2, hm1, hmA⟩ := sep_iff.mp h12
  exact sep_iff.mpr ⟨m12, mB, hu1, hd1, sep_iff.mpr ⟨m1, mA, hu2, hd2, hImpl m1 hm1, hmA⟩, hmB⟩

private theorem arm64_vkce_sep_extract {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B) m) : ∃ mx, P mx := by
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp h
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp h12
  exact ⟨m1, hm1⟩

private theorem arm64_vkce_nativeSpec_weaken {fn : Sym} {l : List NativeArg}
    {args : Tup Val (nativeSig l)} {m : Mem 64} {Q Q' : Post [i64]} {X : XPost}
    (h : brepVKernelCurvedEvalUnit.nativeSpec fn l args m Q X)
    (himp : ∀ r m', Q r m' → Q' r m') :
    brepVKernelCurvedEvalUnit.nativeSpec fn l args m Q' X := by
  obtain ⟨body, hmem, hwp⟩ := h
  exact ⟨body, hmem, wp_mono himp (fun _ _ _ _ hx => hx) _ _ hwp⟩

/-! ## 2. Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total Correctness & Soundness (6 Exports) -/

public section

/-- 1. Closed host-free Arm64 `ByteSteps` total correctness & universal DCEL soundness for
`brep_vkce_arrange_uv_2d`: preserves exact output buffers + caller frame `R_c` in `st'.data.dmem`
and composes `vkce_arrange_uv_2d_euler_and_loops.1` (twin involution, bijective `next`/`prev`,
and exact loop orientation signs). -/
theorem vkce_arm64_arrange_uv_2d_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pDesc pSegs pHes pLoops pScr vPtr oPtr visPtr : BitVec 64}
    {desc : VkceUvArrDescModel} {segs : List VkceUvSegModel}
    {vCap nV0 nH0 nL0 pad0 : Nat} {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCeImg.image.text.size < 2 ^ 64)
    (hent : brepVkCeImg.image.entry? "brep_vkce_arrange_uv_2d" = some off)
    (hra : RaOutsideImage baseAddr brepVkCeImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pDesc) (ha1 : (s.regs.getXReg .X1).toBitVec = pSegs)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pHes) (ha3 : (s.regs.getXReg .X3).toBitVec = pLoops)
    (ha4 : (s.regs.getXReg .X4).toBitVec = pScr) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pDesc ≠ 0#64 ∧ pSegs ≠ 0#64 ∧ pHes ≠ 0#64 ∧ pLoops ≠ 0#64 ∧ pScr ≠ 0#64)
    (hPtrNe : vPtr ≠ 0#64 ∧ oPtr ≠ 0#64 ∧ visPtr ≠ 0#64)
    (hDescOk : 1 ≤ desc.nSegs ∧ desc.nSegs ≤ vkceMaxSegs ∧
      0 ≤ desc.uPeriod ∧ desc.uPeriod ≤ vkceUvBound ∧
      2 * desc.nSegs ≤ desc.heCap ∧ 1 ≤ desc.loopCap)
    (hRmR : R_ro mR) (hDescRo : VkceUvArrDescRoAt pDesc desc mR)
    (hSegsLen : segs.length = desc.nSegs) (hSegsRo : VkceUvSegRoArrayAt pSegs segs mR)
    (hmem : s.dmem =⋆
      (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV0 nH0 nL0 pad0 ⋆
       VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
       VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
       VkceUvLoopSlots pLoops desc.loopCap ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, verts, hes, loops) := vkceArrangeUv2dEval desc segs vCap
    ∃ st', ByteSteps brepVkCeImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc ∧
      (rc = vkceOk →
        (st'.data.dmem =⋆
          (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr verts.length hes.length
             loops.length pad0 ⋆
           VkceUvPtArrayAt vPtr verts ⋆
           VkceUvPtSlots (vPtr + BitVec.ofNat 64 (16 * verts.length)) (vCap - verts.length) ⋆
           VkceWord64Slots oPtr desc.heCap ⋆ VkceWord64Slots visPtr desc.heCap ⋆
           VkceUvHeArrayAt pHes hes ⋆
           VkceUvHeSlots (pHes + BitVec.ofNat 64 (64 * hes.length)) (desc.heCap - hes.length) ⋆
           VkceUvLoopArrayAt pLoops loops ⋆
           VkceUvLoopSlots (pLoops + BitVec.ofNat 64 (48 * loops.length))
             (desc.loopCap - loops.length) ⋆ R_ro) ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        hes.length = 2 * segs.length ∧ verts.length ≤ vCap ∧ loops.length ≤ desc.loopCap ∧
        (∀ h < hes.length,
          let he := hes.getD h default
          he.twin < hes.length ∧ (hes.getD he.twin default).twin = h ∧ he.twin ≠ h ∧
          he.next < hes.length ∧ he.prev < hes.length ∧
          (hes.getD he.next default).prev = h ∧ (hes.getD he.prev default).next = h) ∧
        (∀ lp ∈ loops, lp.areaSgn = vkceIntSign (vkabI128Val lp.area2))) ∧
      (rc ≠ vkceOk →
        (st'.data.dmem =⋆
          (fun m' => ∃ nV' nH' nL',
            (VkceUvArrScratchHdrAt pScr vPtr vCap oPtr visPtr nV' nH' nL' pad0 ⋆
             VkceUvPtSlots vPtr vCap ⋆ VkceWord64Slots oPtr desc.heCap ⋆
             VkceWord64Slots visPtr desc.heCap ⋆ VkceUvHeSlots pHes desc.heCap ⋆
             VkceUvLoopSlots pLoops desc.loopCap ⋆ R_ro) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkce_arrange_uv_2d", nativeSig vkceArrangeUv2dNativeArgs, [i64],
      brep_vkce_arrange_uv_2d.body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns := by
    change brep_vkce_arrange_uv_2d ∈ brepVKernelCurvedEvalMod.fns
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  have hev := arm64_vkce_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => vkceArrangeUv2d_nativeSpec hNe hPtrNe hDescOk hRmR hDescRo hSegsLen hSegsRo hm)
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkce_sep_extract hMem'
  have hMath := vkce_arrange_uv_2d_euler_and_loops.1 desc segs vCap
  exact ⟨st', hsteps, hpc, hcal, hsp, hQ.1,
    fun hOk => ⟨arm64_vkce_sep_replace hMem' (fun _ h => h.2.1 hOk), hMath hOk⟩,
    fun hNeOk => arm64_vkce_sep_replace hMem' (fun _ h => h.2.2 hNeOk)⟩

/-- 2. Closed host-free Arm64 `ByteSteps` total correctness & exact winding soundness for
`brep_vkce_uv_point_winding`: preserves `cell64 pOutW` + `R_ro` + `R_c` in `st'.data.dmem` and
composes `vkce_uv_point_winding_exact` (3-way partition & boundary-incidence equivalence). -/
theorem vkce_arm64_uv_point_winding_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pPts pRings nRings pQuery pOutW w0 : BitVec 64}
    {pts : List VkceUvPtModel} {rings : List VkceUvRingSpanModel} {query : VkceUvPtModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCeImg.image.text.size < 2 ^ 64)
    (hent : brepVkCeImg.image.entry? "brep_vkce_uv_point_winding" = some off)
    (hra : RaOutsideImage baseAddr brepVkCeImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pPts) (ha1 : (s.regs.getXReg .X1).toBitVec = pRings)
    (ha2 : (s.regs.getXReg .X2).toBitVec = nRings) (ha3 : (s.regs.getXReg .X3).toBitVec = pQuery)
    (ha4 : (s.regs.getXReg .X4).toBitVec = pOutW) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pPts ≠ 0#64 ∧ pRings ≠ 0#64 ∧ pQuery ≠ 0#64 ∧ pOutW ≠ 0#64)
    (hnRings : 1 ≤ nRings.toNat ∧ nRings.toNat ≤ vkceMaxRings)
    (hRmR : R_ro mR) (hRLen : rings.length = nRings.toNat)
    (hQRo : VkceUvPtRoAt pQuery query mR)
    (hRingsRo : VkceUvRingSpanRoArrayAt pRings rings mR)
    (hSpanIn : ∀ r ∈ rings, 3 ≤ r.count ∧ r.start + r.count ≤ vkceMaxPolyPts →
      r.start + r.count ≤ pts.length)
    (hPtsRo : VkceUvPtRoArrayAt pPts pts mR)
    (hmem : s.dmem =⋆ (cell64 pOutW w0 ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    ∃ st', ByteSteps brepVkCeImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (VkceUvWindInputValid pts rings query →
        let (rc, w) := vkceUvPointWindingRes pts rings query
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc ∧
        (st'.data.dmem =⋆
          (cell64 pOutW (BitVec.ofInt 64 w) ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        (rc = vkceWindOnBoundary ↔
          ∃ r ∈ rings, ∃ k < r.count,
            let nxt := if k + 1 = r.count then 0 else k + 1
            let a := pts.getD (r.start + k) default
            let b := pts.getD (r.start + nxt) default
            vkcePtOnClosedSegB a.u a.v b.u b.v query.u query.v = true) ∧
        (∀ wVal, vkceMultiRingWindEval pts rings query = some wVal →
          w = wVal ∧ rc = if wVal ≠ 0 then vkceWindInside else vkceWindOutside)) ∧
      (¬ VkceUvWindInputValid pts rings query →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkceWindErr ∧
        (st'.data.dmem =⋆
          (cell64 pOutW w0 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkce_uv_point_winding", nativeSig vkceUvPointWindingNativeArgs, [i64],
      brep_vkce_uv_point_winding.body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns := by
    change brep_vkce_uv_point_winding ∈ brepVKernelCurvedEvalMod.fns
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  have hev := arm64_vkce_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      (VkceUvWindInputValid pts rings query →
        let (rc, w) := vkceUvPointWindingRes pts rings query
        rets.1 = BitVec.ofNat 64 rc ∧ (cell64 pOutW (BitVec.ofInt 64 w) ⋆ R_ro) m') ∧
      (¬ VkceUvWindInputValid pts rings query →
        rets.1 = BitVec.ofNat 64 vkceWindErr ∧ (cell64 pOutW w0 ⋆ Eq mR) m'))
    (fun _ hm => arm64_vkce_nativeSpec_weaken
      (vkceUvPointWinding_nativeSpec hNe hnRings hRmR hRLen hQRo hRingsRo hSpanIn hPtsRo hm)
      (fun _ _ h => ⟨h.1, fun hnv => ⟨(h.2 hnv).1, (h.2 hnv).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkce_sep_extract hMem'
  have hW1 := vkce_uv_point_winding_exact.1 pts rings query
  have hW2 := vkce_uv_point_winding_exact.2.1 pts rings query
  exact ⟨st', hsteps, hpc, hcal, hsp,
    fun hv => ⟨(hQ.1 hv).1, arm64_vkce_sep_replace hMem' (fun _ h => (h.1 hv).2),
      hW1.1.symm.trans hW2, hW1.2⟩,
    fun hnv => ⟨(hQ.2 hnv).1, arm64_vkce_sep_replace hMem' (fun _ h => (h.2 hnv).2)⟩⟩

/-- 3. Closed host-free Arm64 `ByteSteps` total correctness & read-only memory preservation for
`brep_vkce_check_surf`: proves `X0 = 1#64 ↔ VkabSurfValid surf` AND `Eq mSurf ⋆ exitFrame ⋆ R_c`
in `st'.data.dmem`. -/
theorem vkce_arm64_check_surf_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSurf : BitVec 64} {surf : VkabSurfModel} {mSurf : Mem 64} {R_c : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCeImg.image.text.size < 2 ^ 64)
    (hent : brepVkCeImg.image.entry? "brep_vkce_check_surf" = some off)
    (hra : RaOutsideImage baseAddr brepVkCeImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pSurf) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pSurf ≠ 0#64) (hRo : VkceSurfRoAt pSurf surf mSurf)
    (hmem : s.dmem =⋆ Eq mSurf ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    ∃ st', ByteSteps brepVkCeImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ∨
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkceErrDegenerate) ∧
      ((st'.data.regs.getXReg .X0).toBitVec = 1#64 ↔ VkabSurfValid surf) ∧
      (st'.data.dmem =⋆ Eq mSurf ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) := by
  have hmemFn : (⟨"brep_vkce_check_surf", nativeSig vkceCheckSurfNativeArgs, [i64],
      brep_vkce_check_surf.body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns := by
    change brep_vkce_check_surf ∈ brepVKernelCurvedEvalMod.fns
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  have hev := arm64_vkce_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_1 ha0) hstack hmem
    (Q := fun rets m' => m' = mSurf ∧
      (rets.1 = 1#64 ∨ rets.1 = BitVec.ofNat 64 vkceErrDegenerate) ∧
      (rets.1 = 1#64 ↔ VkabSurfValid surf))
    (fun _ hm => hm ▸ vkceCheckSurf_nativeSpec hNe hRo)
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkce_sep_extract hMem'
  exact ⟨st', hsteps, hpc, hcal, hsp, hQ.2.1, hQ.2.2,
    arm64_vkce_sep_replace hMem' (fun _ h => h.1.symm)⟩

/-- 4. Closed host-free Arm64 `ByteSteps` total correctness & `CReal³` residual/Bezier soundness
for `brep_vkce_certify_ssi_monotone_chain`: preserves `VkceSsiCertOutAt pOut` + `R_ro` + `R_c` in
`st'.data.dmem` and composes `vkce_ssi_chain_monotone_and_residual_sound`. -/
theorem vkce_arm64_certify_ssi_monotone_chain_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pPts pCfg pOut epPtr bzPtr : BitVec 64}
    {sa sb : VkabSurfModel} {pts eps bz : List VkceSsiSampleModel} {cfg : VkceSsiCertCfgModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCeImg.image.text.size < 2 ^ 64)
    (hent : brepVkCeImg.image.entry? "brep_vkce_certify_ssi_monotone_chain" = some off)
    (hra : RaOutsideImage baseAddr brepVkCeImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pSa) (ha1 : (s.regs.getXReg .X1).toBitVec = pSb)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pPts) (ha3 : (s.regs.getXReg .X3).toBitVec = pCfg)
    (ha4 : (s.regs.getXReg .X4).toBitVec = pOut) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pPts ≠ 0#64 ∧ pCfg ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R_ro mR) (hSaRo : VkceSurfRoAt pSa sa mR) (hSbRo : VkceSurfRoAt pSb sb mR)
    (hCfgRo : VkceSsiCertCfgRoAt pCfg cfg epPtr bzPtr mR)
    (hPtsRo : 2 ≤ cfg.nPts ∧ cfg.nPts ≤ vkceMaxSamples →
      pts.length = cfg.nPts ∧ VkceSsiSampleRoArrayAt pPts pts mR)
    (hEpsRo : cfg.hasEndpoints = 1 ∧ epPtr ≠ 0#64 →
      2 ≤ eps.length ∧ VkceSsiSampleRoArrayAt epPtr eps mR)
    (hBzRo : cfg.hasBezier = 1 ∧ bzPtr ≠ 0#64 →
      4 ≤ bz.length ∧ VkceSsiSampleRoArrayAt bzPtr bz mR)
    (hmem : s.dmem =⋆ (VkceWord64Slots pOut 8 ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    ∃ st', ByteSteps brepVkCeImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      let ok := (cfg.hasEndpoints = 1 → epPtr ≠ 0#64) ∧ (cfg.hasBezier = 1 → bzPtr ≠ 0#64) ∧
        VkceSsiChainCertOk sa sb pts cfg eps bz
      let out := vkceSsiChainCertOut pts cfg bz
      (ok → (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
        (st'.data.dmem =⋆
          (VkceSsiCertOutAt pOut out ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        (∀ k, (hk : k < pts.length) →
          let pR := vkceSampleReal pts[k];
          let taR : CReal := CReal.ofRat (cfg.tolANum : Rat) / CReal.ofRat (cfg.tolADen : Rat);
          let tbR : CReal := CReal.ofRat (cfg.tolBNum : Rat) / CReal.ofRat (cfg.tolBDen : Rat);
          -taR ≤ vkabSurfEvalReal sa pR ∧ vkabSurfEvalReal sa pR ≤ taR ∧
          -tbR ≤ vkabSurfEvalReal sb pR ∧ vkabSurfEvalReal sb pR ≤ tbR ∧
          vkcePtInAabbReal out.minX out.minY out.minZ out.maxX out.maxY out.maxZ pR) ∧
        (∀ i j, (hi : i < pts.length) → (hj : j < pts.length) → i < j → pts[i].t < pts[j].t) ∧
        (cfg.hasBezier = 1 → ∀ t : CReal, (0 : CReal) ≤ t → t ≤ (1 : CReal) →
          vkcePtInAabbReal out.minX out.minY out.minZ out.maxX out.maxY out.maxZ
            (vkceCubicBezierReal (vkceSampleReal bz[0]!) (vkceSampleReal bz[1]!)
              (vkceSampleReal bz[2]!) (vkceSampleReal bz[3]!) t))) ∧
      (¬ ok → (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkceErrCertFail ∧
        (st'.data.dmem =⋆
          (VkceWord64Slots pOut 8 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkce_certify_ssi_monotone_chain",
      nativeSig vkceCertifySsiMonotoneChainNativeArgs, [i64],
      brep_vkce_certify_ssi_monotone_chain.body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns := by
    change brep_vkce_certify_ssi_monotone_chain ∈ brepVKernelCurvedEvalMod.fns
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  have hev := arm64_vkce_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      let ok := (cfg.hasEndpoints = 1 → epPtr ≠ 0#64) ∧ (cfg.hasBezier = 1 → bzPtr ≠ 0#64) ∧
        VkceSsiChainCertOk sa sb pts cfg eps bz
      (ok → rets.1 = 1#64 ∧ (VkceSsiCertOutAt pOut (vkceSsiChainCertOut pts cfg bz) ⋆ R_ro) m') ∧
      (¬ ok → rets.1 = BitVec.ofNat 64 vkceErrCertFail ∧ (VkceWord64Slots pOut 8 ⋆ Eq mR) m'))
    (fun _ hm => arm64_vkce_nativeSpec_weaken
      (vkceCertifySsiMonotoneChain_nativeSpec hNe hRmR hSaRo hSbRo hCfgRo hPtsRo hEpsRo hBzRo hm)
      (fun _ _ h => ⟨h.1, fun hnok => ⟨(h.2 hnok).1, (h.2 hnok).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkce_sep_extract hMem'
  exact ⟨st', hsteps, hpc, hcal, hsp,
    fun hok =>
      let hM := vkce_ssi_chain_monotone_and_residual_sound sa sb pts eps bz cfg hok.2.2
      ⟨(hQ.1 hok).1, arm64_vkce_sep_replace hMem' (fun _ h => (h.1 hok).2), hM.1, hM.2.1, hM.2.2⟩,
    fun hnok => ⟨(hQ.2 hnok).1, arm64_vkce_sep_replace hMem' (fun _ h => (h.2 hnok).2)⟩⟩

/-- 5. Closed host-free Arm64 `ByteSteps` total correctness & Gauss-divergence soundness for
`brep_vkce_accumulate_poly_vol_area`: preserves `VkceVolAreaAccAt pAcc` + `R_ro` + `R_c` in
`st'.data.dmem` and composes BOTH `vkce_vol_area_divergence_exact.1` (`reset = 1`) AND
`vkce_vol_area_incremental_exact.1` (`reset = 0`)! -/
theorem vkce_arm64_accumulate_poly_vol_area_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pTris nTris resetAcc pAcc : BitVec 64}
    {tris : List VkceTri3Model} {acc0 : VkceVolAreaAccModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCeImg.image.text.size < 2 ^ 64)
    (hent : brepVkCeImg.image.entry? "brep_vkce_accumulate_poly_vol_area" = some off)
    (hra : RaOutsideImage baseAddr brepVkCeImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pTris) (ha1 : (s.regs.getXReg .X1).toBitVec = nTris)
    (ha2 : (s.regs.getXReg .X2).toBitVec = resetAcc) (ha3 : (s.regs.getXReg .X3).toBitVec = pAcc)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pTris ≠ 0#64 ∧ pAcc ≠ 0#64)
    (hnTris : 1 ≤ nTris.toNat ∧ nTris.toNat ≤ vkceMaxTris)
    (hInit : resetAcc.toNat ≤ 1)
    (hRmR : R_ro mR) (hLen : tris.length = nTris.toNat)
    (hTrisRo : VkceTri3RoArrayAt pTris tris mR)
    (hmem : s.dmem =⋆
      (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    ∃ st', ByteSteps brepVkCeImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      let capFail := resetAcc.toNat = 0 ∧
        (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)
      let ok := ¬ capFail ∧ (resetAcc.toNat = 0 → VkceAccInRange acc0) ∧
        (∀ t ∈ tris, VkceTri3Valid t)
      let acc := vkceAccPolyVolArea acc0 tris resetAcc.toNat
      (capFail → (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkceErrCapacity ∧
        (st'.data.dmem =⋆
          (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) ∧
      (ok → (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
        (st'.data.dmem =⋆
          (VkceVolAreaAccAt pAcc acc ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        (∀ v6True : Int,
          let baseV6 := if resetAcc.toNat = 1 then 0 else vkabI128Val acc0.vol6
          let baseErr := if resetAcc.toNat = 1 then 0 else vkabI128Val acc0.vol6Err
          let baseSq := if resetAcc.toNat = 1 then 0 else vkabI128Val acc0.area2Sq
          let v6Sum := tris.foldl (fun a t => a + vkceTriDet t) baseV6
          let errSum := tris.foldl (fun a t => a + (vkceTriVol6Err t : Int)) baseErr
          let sqSum := tris.foldl (fun a t => a + (vkceTriNormSq t : Int)) baseSq
          vkabI128Val acc.vol6 = v6Sum ∧ vkabI128Val acc.vol6Err = errSum ∧
          vkabI128Val acc.area2Sq = sqSum ∧
          vkabI128Val acc.vol6Lo = v6Sum - errSum ∧ vkabI128Val acc.vol6Hi = v6Sum + errSum ∧
          (-errSum ≤ v6True - v6Sum ∧ v6True - v6Sum ≤ errSum →
            vkabI128Val acc.vol6Lo ≤ v6True ∧ v6True ≤ vkabI128Val acc.vol6Hi))) ∧
      (¬ capFail ∧ ¬ ok →
        (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 vkceErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkce_accumulate_poly_vol_area",
      nativeSig vkceAccumulatePolyVolAreaNativeArgs, [i64],
      brep_vkce_accumulate_poly_vol_area.body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns := by
    change brep_vkce_accumulate_poly_vol_area ∈ brepVKernelCurvedEvalMod.fns
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  obtain ⟨mIn, hmIn⟩ := arm64_vkce_sep_extract hmem
  obtain ⟨mAcc0, _, _, _, hAccAt0, _⟩ := sep_iff.mp hmIn
  have hLo0 : acc0.vol6.lo < 2 ^ 64 ∧ acc0.vol6Err.lo < 2 ^ 64 ∧ acc0.area2Sq.lo < 2 ^ 64 ∧
      acc0.area2Lo.lo < 2 ^ 64 ∧ acc0.area2Hi.lo < 2 ^ 64 := by
    obtain ⟨m8, _, _, _, h8, _⟩ := sep_iff.mp hAccAt0.2.2
    obtain ⟨m7, _, _, _, h7, _⟩ := sep_iff.mp h8
    obtain ⟨m6, _, _, _, h6, hE⟩ := sep_iff.mp h7
    obtain ⟨m5, _, _, _, h5, hH⟩ := sep_iff.mp h6
    obtain ⟨m4, _, _, _, h4, hL⟩ := sep_iff.mp h5
    obtain ⟨m3, _, _, _, h3, hS⟩ := sep_iff.mp h4
    obtain ⟨m2, _, _, _, h2, _⟩ := sep_iff.mp h3
    obtain ⟨_, _, _, _, hV, _⟩ := sep_iff.mp h2
    exact ⟨hV.1, hE.1, hS.1, hL.1, hH.1⟩
  have hev := arm64_vkce_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64Machine.argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (Q := fun rets m' =>
      let capFail := resetAcc.toNat = 0 ∧
        (vkceMaxTris < acc0.nTris ∨ vkceMaxTris < acc0.nTris + tris.length)
      let ok := ¬ capFail ∧ (resetAcc.toNat = 0 → VkceAccInRange acc0) ∧
        (∀ t ∈ tris, VkceTri3Valid t)
      (capFail → rets.1 = BitVec.ofNat 64 vkceErrCapacity ∧
        (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) m') ∧
      (ok → rets.1 = 1#64 ∧
        (VkceVolAreaAccAt pAcc (vkceAccPolyVolArea acc0 tris resetAcc.toNat) ⋆ R_ro) m') ∧
      (¬ capFail ∧ ¬ ok → rets.1 = BitVec.ofNat 64 vkceErrDegenerate ∧
        (VkceVolAreaAccAt pAcc acc0 ⋆ Eq mR) m'))
    (fun _ hm => arm64_vkce_nativeSpec_weaken
      (vkceAccumulatePolyVolArea_nativeSpec hNe hnTris hInit hRmR hLen hTrisRo hm)
      (fun _ _ h => ⟨fun hc => ⟨(h.1 hc).1, (h.1 hc).2 ▸ hm⟩, h.2.1,
        fun hd => ⟨(h.2.2 hd).1, (h.2.2 hd).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkce_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp,
    fun hc => ⟨(hQ.1 hc).1, arm64_vkce_sep_replace hMem' (fun _ h => (h.1 hc).2)⟩,
    fun hok => ⟨(hQ.2.1 hok).1, arm64_vkce_sep_replace hMem' (fun _ h => (h.2.1 hok).2),
      fun v6True => ?_⟩,
    fun hd => ⟨(hQ.2.2 hd).1, arm64_vkce_sep_replace hMem' (fun _ h => (h.2.2 hd).2)⟩⟩
  by_cases hr1 : resetAcc.toNat = 1
  · simp only [hr1, ↓reduceIte]
    have hM := vkce_vol_area_divergence_exact.1 acc0 tris v6True (by omega) hok.2.2
    exact ⟨hM.1, hM.2.2.1, hM.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1⟩
  · have hr0 : resetAcc.toNat = 0 := by omega
    simp only [hr0, Nat.zero_ne_one, ↓reduceIte]
    have hM := vkce_vol_area_incremental_exact.1 acc0 tris v6True (hok.2.1 hr0)
      hLo0.1 hLo0.2.1 hLo0.2.2.1 hLo0.2.2.2.1 hLo0.2.2.2.2 (by omega) hok.2.2
    exact ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2⟩

/-- 6. Closed host-free Arm64 `ByteSteps` total correctness & universal multi-shell soundness for
`brep_vkce_merge_shell_vol_bounds`: preserves `VkceMergedSolidAt pOut` + `R_ro` + `R_c` in
`st'.data.dmem` and composes `vkce_merge_shell_vol_bounds_sound.1`! -/
theorem vkce_arm64_merge_shell_vol_bounds_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pShells nShells pOut : BitVec 64} {shells : List VkceShellDescModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCeImg.image.text.size < 2 ^ 64)
    (hent : brepVkCeImg.image.entry? "brep_vkce_merge_shell_vol_bounds" = some off)
    (hra : RaOutsideImage baseAddr brepVkCeImg.image.text.size ra)
    (ha0 : (s.regs.getXReg .X0).toBitVec = pShells) (ha1 : (s.regs.getXReg .X1).toBitVec = nShells)
    (ha2 : (s.regs.getXReg .X2).toBitVec = pOut) (hstack : arm64BenchAbi.stackPre s ra)
    (hNe : pShells ≠ 0#64 ∧ pOut ≠ 0#64)
    (hnSh : 1 ≤ nShells.toNat ∧ nShells.toNat ≤ vkceMaxShells)
    (hRmR : R_ro mR) (hLen : shells.length = nShells.toNat)
    (hShRo : VkceShellDescRoArrayAt pShells shells mR)
    (hmem : s.dmem =⋆
      (VkceWord64Slots pOut 18 ⋆ Eq mR) ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, res) := vkceMergeShellsEval shells
    ∃ st', ByteSteps brepVkCeImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧ arm64BenchAbi.spRestored s st'.data ∧
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 rc ∧
      (rc = vkceOk →
        (st'.data.dmem =⋆
          (VkceMergedSolidAt pOut res ⋆ R_ro) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        1 ≤ res.nOuter ∧ res.nOuter + res.nCavity = shells.length ∧
        0 < vkabI128Val res.totalVol6 ∧
        vkabI128Val res.totalVol6 = shells.foldl (fun a sh => a + vkabI128Val sh.vol6) 0 ∧
        vkabI128Val res.totalVol6Lo =
          vkabI128Val res.totalVol6 - shells.foldl (fun a sh => a + vkabI128Val sh.vol6Err) 0 ∧
        vkabI128Val res.totalVol6Hi =
          vkabI128Val res.totalVol6 + shells.foldl (fun a sh => a + vkabI128Val sh.vol6Err) 0 ∧
        vkabI128Val res.totalArea2Lo = shells.foldl (fun a sh => a + vkabI128Val sh.area2Lo) 0 ∧
        vkabI128Val res.totalArea2Hi = shells.foldl (fun a sh => a + vkabI128Val sh.area2Hi) 0 ∧
        vkabI128Val res.totalArea2Lo ≤ vkabI128Val res.totalArea2Hi ∧
        (∀ sh ∈ shells,
          res.minX ≤ sh.minX ∧ sh.maxX ≤ res.maxX ∧
          res.minY ≤ sh.minY ∧ sh.maxY ≤ res.maxY ∧
          res.minZ ≤ sh.minZ ∧ sh.maxZ ≤ res.maxZ)) ∧
      (rc ≠ vkceOk →
        (st'.data.dmem =⋆
          (VkceWord64Slots pOut 18 ⋆ Eq mR) ⋆ arm64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkce_merge_shell_vol_bounds",
      nativeSig vkceMergeShellVolBoundsNativeArgs, [i64],
      brep_vkce_merge_shell_vol_bounds.body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns := by
    change brep_vkce_merge_shell_vol_bounds ∈ brepVKernelCurvedEvalMod.fns
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  have hShLo : ∀ sh ∈ shells, sh.vol6.lo < 2 ^ 64 ∧ sh.vol6Err.lo < 2 ^ 64 ∧
      sh.area2Lo.lo < 2 ^ 64 ∧ sh.area2Hi.lo < 2 ^ 64 := by
    intro sh hsh
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hsh
    obtain ⟨_, _, _, _, _, _, _, _, hV, hE, hL, hH, _⟩ := hShRo k hk
    exact ⟨hV.1, hE.1, hL.1, hH.1⟩
  have hev := arm64_vkce_byteStep_of_nativeSpec hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (Q := fun rets m' =>
      let (rc, res) := vkceMergeShellsEval shells
      rets.1 = BitVec.ofNat 64 rc ∧
      (rc = vkceOk → (VkceMergedSolidAt pOut res ⋆ R_ro) m') ∧
      (rc ≠ vkceOk → (VkceWord64Slots pOut 18 ⋆ Eq mR) m'))
    (fun _ hm => arm64_vkce_nativeSpec_weaken
      (vkceMergeShellVolBounds_nativeSpec hNe hnSh hRmR hLen hShRo hm)
      (fun _ _ h => by
        cases hEv : vkceMergeShellsEval shells with
        | mk rc res =>
          rw [hEv] at h; dsimp only at h ⊢
          refine ⟨?_, fun hOk => (h.1 hOk).2, fun hNeOk => (h.2 hNeOk).2 ▸ hm⟩
          by_cases hOk : rc = vkceOk
          · rw [hOk]; exact (h.1 hOk).1
          · exact (h.2 hOk).1))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkce_sep_extract hMem'
  have hMath := vkce_merge_shell_vol_bounds_sound.1 shells hShLo
  exact ⟨st', hsteps, hpc, hcal, hsp, hQ.1,
    fun hOk => ⟨arm64_vkce_sep_replace hMem' (fun _ h => h.2.1 hOk), hMath hOk⟩,
    fun hNeOk => arm64_vkce_sep_replace hMem' (fun _ h => h.2.2 hNeOk)⟩

/-- 7. **Concrete `X0 = 1#64` Non-Vacuity AAPCS64 Arm64 `ByteSteps` Execution Witness
(`brepVkCeImg.image`):**
Executes `brep_vkce_merge_shell_vol_bounds` on the hollow-box `[0, 10]^3 \ [2, 8]^3`
(`BREP_WITH_VOIDS`) solid from a concrete constrained Arm64 state, proving termination at
`0x1234`, `X0 = 1#64`, live `VkceMergedSolidAt` in `st'.data.dmem`, `totalVol6 = 4704 > 0`,
`totalArea2 = 1632`, `nOuter = 1`, `nCavity = 1`, and tight `[0, 10]^3` AABB! -/
theorem vkce_arm64_merge_hollow_box_witness :
    let res := (vkceMergeShellsEval witVkceHollowBoxShells).2
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState) (R_w : Mem 64 → Prop),
      brepVkCeImg.image.entry? "brep_vkce_merge_shell_vol_bounds" = some off ∧
      off < brepVkCeImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkCeImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      (st'.data.dmem =⋆
        (VkceMergedSolidAt (0x20000#64 + 256#64) res ⋆ fun _ => True) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_w) ∧
      vkabI128Val res.totalVol6 = 4704 ∧ 0 < vkabI128Val res.totalVol6 ∧
      vkabI128Val res.totalArea2Lo = 1632 ∧ vkabI128Val res.totalArea2Hi = 1632 ∧
      res.minX = 0 ∧ res.minY = 0 ∧ res.minZ = 0 ∧
      res.maxX = 10 ∧ res.maxY = 10 ∧ res.maxZ = 10 ∧
      res.nOuter = 1 ∧ res.nCavity = 1 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkCeImg_ok.entry_ok "brep_vkce_merge_shell_vol_bounds" (by decide)
  have hfit := arm64_vkce_fit0 brepVkCeImg_ok.size_lt
  have hra := arm64_vkce_ra_outside brepVkCeImg.image.text.size
  have hplen : witVkceHollowBoxPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkceHollowBoxPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    arm64_vkce_exists_init_4096 witVkceHollowBoxPayload hplen
      0x20000#64 2#64 (0x20000#64 + 256#64) 0#64 0#64 0#64
  have hmemFn : (⟨"brep_vkce_merge_shell_vol_bounds", nativeSig vkceMergeShellVolBoundsNativeArgs,
      [i64], brep_vkce_merge_shell_vol_bounds.body⟩ : Fn) ∈ brepVKernelCurvedEvalUnit.mod.fns := by
    change brep_vkce_merge_shell_vol_bounds ∈ brepVKernelCurvedEvalMod.fns
    simp [brepVKernelCurvedEvalMod, brepVKernelCurvedEval_fns]
  have hev := arm64_vkce_byteStep_of_nativeSpec hmemFn (by decide) hfit hent hra
    (arm64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun _ hm => hm ▸ witVkceMergeShellVolBounds_nativeSpec_ok 0x20000#64 (by decide))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := arm64_vkce_sep_extract hMem'
  exact ⟨off, s, st', R', hent, hoff, hstack, hsteps, hpc, hQ.1,
    arm64_vkce_sep_replace hMem' (fun _ h => h.2.1),
    hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1,
    hQ.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.1,
    hQ.2.2.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.2.2.2.1,
    hQ.2.2.2.2.2.2.2.2.2.2.2.2.1, hQ.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

#assert_std3 vkce_arm64_arrange_uv_2d_total
#assert_std3 vkce_arm64_uv_point_winding_total
#assert_std3 vkce_arm64_check_surf_total
#assert_std3 vkce_arm64_certify_ssi_monotone_chain_total
#assert_std3 vkce_arm64_accumulate_poly_vol_area_total
#assert_std3 vkce_arm64_merge_shell_vol_bounds_total
#assert_std3 vkce_arm64_merge_hollow_box_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCurvedEvalSoundness
