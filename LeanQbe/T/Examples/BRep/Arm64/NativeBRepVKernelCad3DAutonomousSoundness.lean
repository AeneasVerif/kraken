/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCallSpecs
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCurvedCallSpecs
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCylMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free AAPCS64 Arm64 `byteSem` / `ByteSteps` Total Correctness for Autonomous 3D
  Collins CAD (`Arm64/NativeBRepVKernelCad3DAutonomousSoundness.lean`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Closed host-free AAPCS64 Arm64 `CodeImage.Spec byteSem` theorems via `Real.lift (by decide)`:
   * `vkCad3dIsqrt64_arm64_spec`: exact `r^2 ≤ n < (r + 1)^2` for ALL `u64`
   * `vkCad3dFloorDiv_arm64_spec`: exact `q * den ≤ num < (q + 1) * den` for `|num| < 2^62, den > 0`
2. Closed host-free Arm-XML `ByteSteps` **TOTAL CORRECTNESS** theorems on `brepVkCad3dImg.image`:
   * `vkCad3d_arm64_sort_dedup_i64_total`: ALWAYS terminates at `ra` with exact deduplicated count &
     strictly increasing deduplicated `i64` array in `st'.data.dmem`
   * **`vkCad3d_arm64_build_autonomous_total_set3`**: unconditional machine-code total correctness
     for `brep_vkcad3d_build_autonomous` — from ANY initial Arm64 state holding a valid
     `VkCad3dAutoPlanarPairValid solA solB`, `op ≤ 2`, and sufficient empty caller workspace buffers
     `VkCad3dAutoCapsOk L solA solB` (with ZERO caller-supplied fibers or z-root tables!), proves:
     termination at `ra`, **`X0 = 1#64` UNCONDITIONALLY**, exact `VkCad3dRegOutHdrAt` &
     `VkCad3dBndFaceArrayAt` in `st'.data.dmem`, exact Requicha `SetEq3` with
     `RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)`, AND exact 2-chain
     boundary flux conservation!
   * `vkCad3d_arm64_build_autonomous_box_diff_total_set3`: concrete box-diff machine-code totality
     & `SetEq3` theorem on `[0, 4]^3 \ [1, 3]^3` (ZERO validity hypotheses on the solids!)
3. Concrete zero-hypothesis Arm-XML `ByteSteps` execution witness on `brepVkCad3dImg.image`:
   * `vkCad3d_arm64_isqrt64_witness`: `brep_vkcad3d_isqrt64(1000000)` terminates at `0x1234` with
     `X0 = 1000#64`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3DAutonomousSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3D

/-! ## 1. Closed Host-Free AAPCS64 Arm64 `byteSem` `CodeImage.Spec` Theorems -/

public section

/-- 1. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkcad3d_isqrt64` (all `u64`). -/
theorem vkCad3dIsqrt64_arm64_spec (n : UInt64) :
    brepVkCad3dImg.image.Spec byteSem (vkCad3dIsqrt64Dom n) "brep_vkcad3d_isqrt64"
      (vkCad3dIsqrt64Abi n) (vkCad3dIsqrt64Post n) :=
  brepVkCad3dReal.lift (by decide) (vkCad3dIsqrt64_callSpec n)

/-- 2. AAPCS64 Arm64 `byteSem` `CodeImage.Spec` for `brep_vkcad3d_floor_div`. -/
theorem vkCad3dFloorDiv_arm64_spec (num den : UInt64) :
    brepVkCad3dImg.image.Spec byteSem (vkCad3dFloorDivDom num den) "brep_vkcad3d_floor_div"
      (vkCad3dFloorDivAbi num den) (vkCad3dFloorDivPost num den) :=
  brepVkCad3dReal.lift (by decide) (vkCad3dFloorDiv_callSpec num den)

end

/-! ## 2. Closed Host-Free Arm-XML `stepB` / `ByteSteps` Mutating-Heap Lifter -/

private theorem arm64_auto_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private theorem arm64_auto_baseAlign_of_byteSteps
    {img : CodeImage} {baseAddr ra : Int64} {off : Nat}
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

private noncomputable abbrev arm64AutoByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem arm64AutoByteSemBridge : ByteSemBridge arm64AutoByteSemOps where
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
  hBaseOfByteSteps := arm64_auto_baseAlign_of_byteSteps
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => arm64_auto_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun halign hload hsz hno hpk hpc => by
    have hsz4 := instr_size_eq_4_of_loaded hload hpk
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    rw [hsz4]
    exact (stepB_eq_instr_interp_of_loaded_core hload hsz halign hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ => Iff.rfl
  hByteArch := rfl

private theorem arm64_auto_byteStep_of_nativeSpec_mut
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hargs : armTarget.ArgsIn args s) (hstack : arm64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ arm64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m → brepVKernelCad3DUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVkCad3dImg.image baseAddr)
      (fun st =>
        st.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st.data ∧ arm64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q ((st.data.regs.getXReg .X0).toBitVec, ()) m') ⋆
          arm64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨hc, hload⟩ := brepVkCad3dImg.hosts baseAddr hfit
  let host := ImageCheck.imageHostOf brepVkCad3dImg.core baseAddr
  have hnoLit := brepVkCad3d_noLitAddr baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelCad3DUnit brepVkCad3dArm64Cert
    brepVKernelCad3DMod_checkAcyclic rfl host hc
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).labels_unique hload) hmem
  let b := brepVkCad3dArm64Cert.bound fn
  let sp := s.regs.SP.toBitVec
  let P_lo : Mem 64 → Prop := region (sp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVkCad3dArm64Cert.bound_le_max fn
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
  have hlbl : arm64BenchAbi.T.mach.labelAddr host fn =
      baseAddr + Int64.ofNat off :=
    ((arm64LoadedOk ArmXmlKrakenDecodeRel).entry_label_eq hload hent).1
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
          sep_mono (fun _ hL' => sep_mono hQ hL') hmem'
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
  exact arm64AutoByteSemBridge.eventually_byte_of_eventually_host halign hload
    brepVkCad3dImg_ok.size_lt hnoLit hra (fun st hp => hp.1) hevHost'

private theorem arm64_auto_exists_init_4096 (payload : List UInt8)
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

/-! ## 3. Closed Host-Free AAPCS64 Arm64 `ByteSteps` Total-Correctness Theorems -/

public section

/-- **3. AAPCS64 Arm64 `ByteSteps` Total Correctness for `brep_vkcad3d_sort_dedup_i64`:**
ALWAYS terminates at `ra`, returning exact deduplicated count `(vkCad3dSortDedupI64 xs).length`
in `X0` and writing the strictly increasing deduplicated array in-place! -/
theorem vkCad3d_arm64_sort_dedup_i64_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {arrPtr nBv : BitVec 64} {xs : List Int} {R R_caller : Mem 64 → Prop}
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_sort_dedup_i64" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = arrPtr)
    (hArg1 : (s.regs.getXReg .X1).toBitVec = nBv)
    (hstack : arm64BenchAbi.stackPre s ra)
    (hN : nBv.toNat = xs.length) (hLt : xs.length < 2 ^ 60)
    (hmem : s.dmem =⋆ (VkCad3dI64ArrayAt arrPtr xs ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧
      arm64BenchAbi.spRestored s st'.data ∧
      let res := vkCad3dSortDedupI64 xs
      (st'.data.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 res.length ∧
      (∀ i j (hi : i < res.length) (hj : j < res.length), i < j → res[i]'hi < res[j]'hj) ∧
      (∀ x, x ∈ res ↔ x ∈ xs) ∧
      (st'.data.dmem =⋆
        (VkCad3dI64ArrayAt arrPtr res ⋆
         VkCad3dWord64Slots (arrPtr + BitVec.ofNat 64 (8 * res.length))
           (xs.length - res.length) ⋆ R) ⋆
        arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcad3d_sort_dedup_i64",
      nativeSig vkCad3dSortDedupI64NativeArgs, [i64],
      brep_vkcad3d_sort_dedup_i64.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_sort_dedup_i64 ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev := arm64_auto_byteStep_of_nativeSpec_mut hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_2 hArg0 hArg1) hstack hmem
    (fun _ hm => vkCad3dSortDedupI64_nativeSpec hN hLt hm)
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc, hStrict, hMemIff, hArr⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hcal, hsp, hRc, hStrict, hMemIff,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hArr, hmE⟩, hmR⟩⟩

/-- **4. FLAGSHIP AAPCS64 Arm64 UNCONDITIONAL TOTAL CORRECTNESS & `SetEq3` FOR AUTONOMOUS 3D
COLLINS CAD (`vkCad3d_arm64_build_autonomous_total_set3`)**:
From ANY initial Arm64 machine state holding a valid autonomous solid pair
`VkCad3dAutoPlanarPairValid solA solB`, ANY Boolean operation `op ≤ 2`, and sufficient empty caller
workspace buffers `VkCad3dAutoCapsOk L solA solB` (ZERO caller-supplied fibers or z-root tables!),
executing `brep_vkcad3d_build_autonomous` on `brepVkCad3dImg.image`:
1. **TERMINATES AT `ra` WITH `X0 = 1#64` UNCONDITIONALLY** (NEVER fails!),
2. Writes exact `VkCad3dRegOutHdrAt L.roPtr` & `VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces` into
   `st'.data.dmem` while preserving callee-saved registers, stack pointer, and framed caller heap,
3. Certifies exact Requicha `SetEq3` with
   `RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)`, AND
4. Certifies exact 2-chain boundary flux conservation across all separating sheets! -/
theorem vkCad3d_arm64_build_autonomous_total_set3
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {L : VkCad3dAutoLayout} {solA solB : VkabSolidDescModel} {op : Nat}
    {R R_caller : Mem 64 → Prop}
    (hPair : VkCad3dAutoPlanarPairValid solA solB) (hop : op ≤ 2)
    (hCaps : VkCad3dAutoCapsOk L solA solB)
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_build_autonomous" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = L.actxPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr solA m1 ∧ VkCad3dSolidDescRoAt L.sbPtr solB m1)
    (hmem : s.dmem =⋆ (VkCad3dAutoMutPre L op ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧
      arm64BenchAbi.spRestored s st'.data ∧
      (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
        (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
        vkCad3dBuildComplexAuto solA solB [] = some cx ∧
        vkCad3dBuildAutonomous solA solB [] op = some res ∧
        AtotalCadWf cx.base cx.cells3 cx.adjs ∧
        SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
          (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
        (∀ fluxFn : Nat → CReal,
          atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
            atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
        ∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
          (st'.data.dmem =⋆
            (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut res.bndFaces.length L.tCapOut
               0 (vkCad3dCountKilledLow cx.base res.cells3) padOut ⋆
             VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces ⋆ MutRest ⋆ R) ⋆
            arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcad3d_build_autonomous",
      nativeSig vkCad3dBuildAutonomousNativeArgs, [i64],
      brep_vkcad3d_build_autonomous.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_build_autonomous ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev := arm64_auto_byteStep_of_nativeSpec_mut hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_1 hArg0) hstack hmem
    (fun _ hm => vkCad3dBuildAutonomousTotal_nativeSpec hPair hop hCaps hm hRo)
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE,
    ⟨hRc1, cx, res, w, hAutoCx, hAutoRes, hWf, hSetEq, hFlux, padOut, MutRest, hOutM⟩, hmE⟩ :=
    sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hcal, hsp, hRc1, cx, res, w, hAutoCx, hAutoRes, hWf, hSetEq, hFlux,
    padOut, MutRest,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOutM, hmE⟩, hmR⟩⟩

/-- **5. Concrete Box-Difference `[0, 4]^3 \ [1, 3]^3` Arm64 Machine-Code Total Correctness**:
Instantiates `vkCad3d_arm64_build_autonomous_total_set3` with `vkCad3d_autonomous_box_diff_valid`
(ZERO hypotheses on the input solids!). -/
theorem vkCad3d_arm64_build_autonomous_box_diff_total_set3
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {L : VkCad3dAutoLayout} {R R_caller : Mem 64 → Prop}
    (hCaps : VkCad3dAutoCapsOk L (vkCad3dAutoBoxSolid 0 4 0 4 0 4)
      (vkCad3dAutoBoxSolid 1 3 1 3 1 3))
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_build_autonomous" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = L.actxPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr (vkCad3dAutoBoxSolid 0 4 0 4 0 4) m1 ∧
      VkCad3dSolidDescRoAt L.sbPtr (vkCad3dAutoBoxSolid 1 3 1 3 1 3) m1)
    (hmem : s.dmem =⋆ (VkCad3dAutoMutPre L 2 ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    let solA := vkCad3dAutoBoxSolid 0 4 0 4 0 4
    let solB := vkCad3dAutoBoxSolid 1 3 1 3 1 3
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
        (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
        vkCad3dBuildComplexAuto solA solB [] = some cx ∧
        vkCad3dBuildAutonomous solA solB [] 2 = some res ∧
        SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
          (RegOp .diff (vkabSolidSet3 solA) (vkabSolidSet3 solB)) := by
  obtain ⟨st', hsteps, hpc, _, _, hRc1, cx, res, w, hAutoCx, hAutoRes, _, hSetEq, _, _⟩ :=
    vkCad3d_arm64_build_autonomous_total_set3 vkCad3d_autonomous_box_diff_valid (by decide : 2 ≤ 2)
      hCaps halign hfit hent hra hArg0 hstack hRo hmem
  exact ⟨st', hsteps, hpc, hRc1, cx, res, w, hAutoCx, hAutoRes, hSetEq⟩

/-- **6. FLAGSHIP CURVED QUADRIC AAPCS64 Arm64 UNCONDITIONAL TOTAL CORRECTNESS & `SetEq3` FOR
AUTONOMOUS 3D COLLINS CAD (`vkCad3d_arm64_build_autonomous_curved_total_set3`)**:
From ANY initial Arm64 machine state holding a valid curved quadric solid pair
`VkCad3dAutoCurvedPairValid solA solB` (covering `Plane`, `Cylinder`, `Sphere`, `VerticalCone`
with ZERO caller-supplied fibers or z-root tables!), ANY Boolean operation `op ≤ 2`, and
sufficient empty caller workspace buffers `VkCad3dAutoCurvedCapsOk L solA solB`, executing
`brep_vkcad3d_build_autonomous` on `brepVkCad3dImg.image`:
1. **TERMINATES AT `ra` WITH `X0 = 1#64` UNCONDITIONALLY** (NEVER fails!),
2. Writes exact `VkCad3dRegOutHdrAt L.roPtr` & `VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces` into
   `st'.data.dmem` while preserving callee-saved registers, stack pointer, and framed caller heap,
3. Certifies exact Requicha `SetEq3` with
   `RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)`, AND
4. Certifies exact 2-chain boundary flux conservation across all separating sheets! -/
theorem vkCad3d_arm64_build_autonomous_curved_total_set3
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {L : VkCad3dAutoLayout} {solA solB : VkabSolidDescModel} {op : Nat}
    {R R_caller : Mem 64 → Prop}
    (hPair : VkCad3dAutoCurvedPairValid solA solB) (hop : op ≤ 2)
    (hCaps : VkCad3dAutoCurvedCapsOk L solA solB)
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_build_autonomous" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = L.actxPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr solA m1 ∧ VkCad3dSolidDescRoAt L.sbPtr solB m1)
    (hmem : s.dmem =⋆ (VkCad3dAutoMutPre L op ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ arm64BenchAbi.calleeSavedOk s st'.data ∧
      arm64BenchAbi.spRestored s st'.data ∧
      (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
        (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
        vkCad3dBuildComplexAuto solA solB [] = some cx ∧
        vkCad3dBuildAutonomous solA solB [] op = some res ∧
        AtotalCadWf cx.base cx.cells3 cx.adjs ∧
        SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
          (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
        (∀ fluxFn : Nat → CReal,
          atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
            atotalTotalBoundaryFlux fluxFn res.bndFaces) ∧
        ∃ (padOut : Nat) (MutRest : Mem 64 → Prop),
          (st'.data.dmem =⋆
            (VkCad3dRegOutHdrAt L.roPtr L.bfPtr L.twPtr L.bCapOut res.bndFaces.length L.tCapOut
               0 (vkCad3dCountKilledLow cx.base res.cells3) padOut ⋆
             VkCad3dBndFaceArrayAt L.bfPtr res.bndFaces ⋆ MutRest ⋆ R) ⋆
            arm64BenchAbi.exitFrame s 4096 ⋆ R_caller) := by
  have hmemFn : (⟨"brep_vkcad3d_build_autonomous",
      nativeSig vkCad3dBuildAutonomousNativeArgs, [i64],
      brep_vkcad3d_build_autonomous.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_build_autonomous ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hev := arm64_auto_byteStep_of_nativeSpec_mut hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_1 hArg0) hstack hmem
    (fun _ hm => vkCad3dBuildAutonomousCurvedTotal_nativeSpec hPair hop hCaps hm hRo)
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE,
    ⟨hRc1, cx, res, w, hAutoCx, hAutoRes, hWf, hSetEq, hFlux, padOut, MutRest, hOutM⟩, hmE⟩ :=
    sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hcal, hsp, hRc1, cx, res, w, hAutoCx, hAutoRes, hWf, hSetEq, hFlux,
    padOut, MutRest,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOutM, hmE⟩, hmR⟩⟩

/-- **7. Concrete Non-Vacuous Curved 3D Spheres `ByteSteps` `SetEq3` Witness (Arm64):**
Instantiates `vkCad3d_arm64_build_autonomous_curved_total_set3` unconditionally on doubly curved
concentric 3D spheres `Sphere(5)` vs `Sphere(3)` across ALL `op ≤ 2` (ZERO validity hypotheses
on the solids!). -/
theorem vkCad3d_arm64_build_autonomous_curved_witness
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {L : VkCad3dAutoLayout} {op : Nat} {R R_caller : Mem 64 → Prop}
    (hop : op ≤ 2)
    (hCaps : VkCad3dAutoCurvedCapsOk L (vkCad3dWitSphereSolid 5) (vkCad3dWitSphereSolid 3))
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_build_autonomous" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = L.actxPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr (vkCad3dWitSphereSolid 5) m1 ∧
      VkCad3dSolidDescRoAt L.sbPtr (vkCad3dWitSphereSolid 3) m1)
    (hmem : s.dmem =⋆ (VkCad3dAutoMutPre L op ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    let solA := vkCad3dWitSphereSolid 5
    let solB := vkCad3dWitSphereSolid 3
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
        (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
        vkCad3dBuildComplexAuto solA solB [] = some cx ∧
        vkCad3dBuildAutonomous solA solB [] op = some res ∧
        SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
          (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
        (∀ fluxFn : Nat → CReal,
          atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
            atotalTotalBoundaryFlux fluxFn res.bndFaces) := by
  obtain ⟨st', hsteps, hpc, _, _, hRc1, cx, res, w, hAutoCx, hAutoRes, _, hSetEq, hFlux, _⟩ :=
    vkCad3d_arm64_build_autonomous_curved_total_set3 vkCad3d_autonomous_concentric_spheres_valid
      hop hCaps halign hfit hent hra hArg0 hstack hRo hmem
  exact ⟨st', hsteps, hpc, hRc1, cx, res, w, hAutoCx, hAutoRes, hSetEq, hFlux⟩

/-- **8. Infinite Parametric Capped Vertical Cylinder `ByteSteps` `SetEq3` Theorem (Arm64):**
For ANY `-100 ≤ zA0 < zA1 ≤ 100`, `-100 ≤ zB0 < zB1 ≤ 100`, and ANY `op ≤ 2`, proves
unconditional AAPCS64 Arm64 machine-code total correctness & `SetEq3` on `Cyl(5, [zA0, zA1])` vs
`Cyl(3, [zB0, zB1])`! -/
theorem vkCad3d_arm64_build_autonomous_capped_cyl_total_set3
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {L : VkCad3dAutoLayout} {zA0 zA1 zB0 zB1 : Int} {op : Nat} {R R_caller : Mem 64 → Prop}
    (hA0 : -100 ≤ zA0) (hAA : zA0 < zA1) (hA1 : zA1 ≤ 100)
    (hB0 : -100 ≤ zB0) (hBB : zB0 < zB1) (hB1 : zB1 ≤ 100) (hop : op ≤ 2)
    (hCaps : VkCad3dAutoCurvedCapsOk L
      (vkCad3dAutoCappedCylSolid 5 zA0 zA1) (vkCad3dAutoCappedCylSolid 3 zB0 zB1))
    (halign : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64)
    (hent : brepVkCad3dImg.image.entry? "brep_vkcad3d_build_autonomous" = some off)
    (hra : RaOutsideImage baseAddr brepVkCad3dImg.image.text.size ra)
    (hArg0 : (s.regs.getXReg .X0).toBitVec = L.actxPtr) (hstack : arm64BenchAbi.stackPre s ra)
    (hRo : ∀ m1 P, (P ⋆ R) m1 →
      VkCad3dSolidDescRoAt L.saPtr (vkCad3dAutoCappedCylSolid 5 zA0 zA1) m1 ∧
      VkCad3dSolidDescRoAt L.sbPtr (vkCad3dAutoCappedCylSolid 3 zB0 zB1) m1)
    (hmem : s.dmem =⋆ (VkCad3dAutoMutPre L op ⋆ R) ⋆
      arm64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    let solA := vkCad3dAutoCappedCylSolid 5 zA0 zA1
    let solB := vkCad3dAutoCappedCylSolid 3 zB0 zB1
    let evs := vkCad3dSortDedupEvents (vkCad3dCollectXEvents solA solB [])
    let fibers := vkCad3dBuildAutonomousFibers solA solB evs
    let samps := (vkCad3dBuildBase2D fibers).2
    let zStacks := samps.map (vkCad3dSolveZStackAuto solA solB)
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkCad3dImg.image baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ (st'.data.regs.getXReg .X0).toBitVec = 1#64 ∧
      ∃ (cx : VkCad3dComplexModel) (res : AtotalPipelineResult)
        (w : VkCad3dFiberGeomWitness solA solB fibers zStacks),
        vkCad3dBuildComplexAuto solA solB [] = some cx ∧
        vkCad3dBuildAutonomous solA solB [] op = some res ∧
        SetEq3 (atotalKeptSolidSet3 cx.base res.cells3 (vkCad3dCellRegion w.xEv w.ySec w.zSec cx))
          (RegOp (atotalOpOfNat op) (vkabSolidSet3 solA) (vkabSolidSet3 solB)) ∧
        (∀ fluxFn : Nat → CReal,
          atotalTotalCellsFlux res.cells3 fluxFn cx.sheets =
            atotalTotalBoundaryFlux fluxFn res.bndFaces) := by
  obtain ⟨st', hsteps, hpc, _, _, hRc1, cx, res, w, hAutoCx, hAutoRes, _, hSetEq, hFlux, _⟩ :=
    vkCad3d_arm64_build_autonomous_curved_total_set3
      (vkCad3d_autonomous_capped_cyl_pair_valid zA0 zA1 zB0 zB1 hA0 hAA hA1 hB0 hBB hB1)
      hop hCaps halign hfit hent hra hArg0 hstack hRo hmem
  exact ⟨st', hsteps, hpc, hRc1, cx, res, w, hAutoCx, hAutoRes, hSetEq, hFlux⟩

/-- **9. Concrete Zero-Hypothesis Non-Vacuity AAPCS64 Arm64 `ByteSteps` Witness
(`brepVkCad3dImg.image`):**
Executes `brep_vkcad3d_isqrt64(1000000)` on `brepVkCad3dImg.image`, proving termination at `0x1234`
with `X0 = 1000#64`! -/
theorem vkCad3d_arm64_isqrt64_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkCad3dImg.image.entry? "brep_vkcad3d_isqrt64" = some off ∧
      off < brepVkCad3dImg.image.text.size ∧
      arm64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkCad3dImg.image 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ (st'.data.regs.getXReg .X0).toBitVec = 1000#64 := by
  obtain ⟨off, hent, hoff⟩ := brepVkCad3dImg_ok.entry_ok "brep_vkcad3d_isqrt64" (by decide)
  have halign : (0x400000 : Int64).toUInt64.toNat % 4 = 0 := by decide
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVkCad3dImg.image.text.size < 2 ^ 64 := by
    have hsz := brepVkCad3dImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVkCad3dImg.image.text.size 0x1234 := Or.inl (by decide)
  obtain ⟨s, R', hstack, ha0, _, _, _, _, _, hm4096⟩ :=
    arm64_auto_exists_init_4096 [] (Nat.zero_le _) 1000000#64 0#64 0#64 0#64 0#64 0#64
  have hmemFn : (⟨"brep_vkcad3d_isqrt64", nativeSig [.imm 0], [i64],
      brep_vkcad3d_isqrt64.body⟩ : Fn) ∈ brepVKernelCad3DUnit.mod.fns := by
    change brep_vkcad3d_isqrt64 ∈ brepVKernelCad3DMod.fns
    simp [brepVKernelCad3DMod, brepVKernelCad3D_fns]
  have hHas : brepVKernelCad3DEnv.Has "brep_vkcad3d_isqrt64" vkCad3dIsqrt64Spec :=
    (Env.Sat.ofTable_self
      (by simp [vkCad3dSpecs] : (vkCad3dSpecs.map SpecEntry.name).Nodup)).has_of_noExit_false
      (show (⟨"brep_vkcad3d_isqrt64", [i64], [i64], vkCad3dIsqrt64Spec, false⟩ : SpecEntry) ∈
        vkCad3dSpecs by simp [vkCad3dSpecs]) rfl
  have hFnOk : ∀ (m : Mem 64),
      Func.wp brepVKernelCad3DEnv brep_vkcad3d_isqrt64.body (1000000#64, ()) m
        (fun rets _ => rets.1 = 1000#64) (fun _ _ _ _ => False) := by
    intro m
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp
      (show brep_vkcad3d_isqrt64 ∈ brepVKernelCad3DMod.fns by
        simp [brepVKernelCad3DMod, brepVKernelCad3D_fns])
    exact (brepVKernelCad3DMod_ok.fnsOk pre brep_vkcad3d_isqrt64 post hsplit).2.2 _ _ _ _
      (hHas (1000000#64, ()) m _ _ (by decide : BitVec.ofNat 64 (vkCad3dIsqrt64 1000000) = 1000#64))
  have hev := arm64_auto_byteStep_of_nativeSpec_mut hmemFn halign hfit hent hra
    (arm64BenchAbi.argsIn_1 ha0) hstack hm4096
    (fun m _ => ⟨brep_vkcad3d_isqrt64.body, hmemFn, hFnOk m⟩)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, hRc, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`9` Public Theorems) -/

#assert_std3 vkCad3dIsqrt64_arm64_spec
#assert_std3 vkCad3dFloorDiv_arm64_spec
#assert_std3 vkCad3d_arm64_sort_dedup_i64_total
#assert_std3 vkCad3d_arm64_build_autonomous_total_set3
#assert_std3 vkCad3d_arm64_build_autonomous_box_diff_total_set3
#assert_std3 vkCad3d_arm64_build_autonomous_curved_total_set3
#assert_std3 vkCad3d_arm64_build_autonomous_curved_witness
#assert_std3 vkCad3d_arm64_build_autonomous_capped_cyl_total_set3
#assert_std3 vkCad3d_arm64_isqrt64_witness

end

end LeanQbe.T.Examples.BRep.Arm64.NativeBRepVKernelCad3DAutonomousSoundness
