/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExportV3
public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelPoly
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCallSpecs
import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
import LeanQbe.T.Examples.BRep.Proofs.StepExportV3Wp
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free SysV x86-64 `byteSem` V-Kernel Soundness
  (`Amd64/NativeBRepVKernelSoundness.lean`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Lifts flagship flat-buffer `QbeCallSpec` contracts across all three V-Kernel machine-code
   binaries (`brepVkAbImg`, `brepStepV3Img`, `brepVKernelPolyImg`) via `Real.lift (by decide)`
   directly to closed host-free SysV x86-64 `CodeImage.Spec byteSem` theorems.
2. Lifts full arbitrary pointer-graph flagship contracts directly to closed host-free Intel XED
   `stepB` / `byteStep1` / `ByteSteps` machine-code soundness theorems:
   * `vkStepV3_x64_export_sound_and_complete`: observed x86-64 `ByteSteps` run of
     `brep_stepv3_export` establishes full tri-branch anti-stub return-code completeness
     (`rax ∈ {1, 5, 6}`, exact `rc = 1#64` / `5#64` / `6#64` branches, and full `iff` completeness
     under `StepV3ScenePtrsOk` via `brep_stepv3_export_complete`); on `rax = 1#64`, certifies
     `StepV3SceneValid sc` (yielding full `brep_stepv3_export_soundness`), exact
     `stepV3ExportBytes sc` in `bufPtr`, ISO-10303-21 framing, AIC 514 `WR5`, `CReal` cone
     `< cPi / 2`, and non-spindle torus.
   * `vkAb_x64_classify_csg_sound_set3`: observed x86-64 `ByteSteps` run of
     `brep_vkab_classify_point_csg` returning `rax = 1#64` writes `cls` directly certifying
     `vkabSolidSet3 sol p` (`INSIDE`) / `¬ vkabSolidSet3 sol p` (`OUTSIDE`).
   * `vkAb_x64_pack_then_stepv3_sound`: **SHARED-WITNESS** two-binary machine-code composition
     taking ONE concrete `VkabShellModel sh`: observed x86-64 `ByteSteps` run of
     `brep_vkab_pack_step_v3_desc` on `brepVkAbImg` followed by observed x86-64 `ByteSteps` run of
     `brep_stepv3_export` on `brepStepV3Img` certifies `VkabShellWatertight sh`,
     `VkabShellConesOk sh`, `StepV3SceneValid sc` (whence full `brep_stepv3_export_soundness`),
     `StepV3Wr5Valid`, and exact `stepV3ExportBytes sc` in `st2.data.dmem` for THAT SAME `sh`!
   * `vkPoly_x64_shell_wf_and_vol6_sound`: observed x86-64 `ByteSteps` runs of
     `brep_vk_check_shell_wf` and `brep_vk_shell_signed_vol6` on `brepVKernelPolyImg` certify
     `VkPolyShellWf sh` and exact 128-bit Green-Gauss `6 * Vol`.
3. Concrete `rax = 1#64` non-vacuity Intel XED `ByteSteps` execution witness
   (`vkAb_x64_classify_csg_inside_witness`) proving the lifted preconditions are genuinely
   satisfiable on concrete machine states.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelPoly
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Src.StepExportV3
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExportV3
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelPoly

/-! ## 1. Lifted SysV x86-64 `byteSem` `CodeImage.Spec` Theorems (All `3` V-Kernel Binaries) -/

public section

/-- 1. SysV x86-64 `byteSem` `CodeImage.Spec` for `brep_vkab_check_surf`. -/
theorem vkAbCheckSurf_x64_spec :
    brepVkAbImg.Spec byteSem vkAbCheckSurfDom "brep_vkab_check_surf"
      vkAbCheckSurfAbi vkAbCheckSurfPost :=
  brepVkAbReal.lift (by decide) vkAbCheckSurf_callSpec

/-- 2. SysV x86-64 `byteSem` `CodeImage.Spec` for `brep_vkab_eval_surf_sign`. -/
theorem vkAbEvalSurfSign_x64_spec (px py pz inw : UInt64) :
    brepVkAbImg.Spec byteSem (vkAbEvalSurfSignDom px py pz inw) "brep_vkab_eval_surf_sign"
      (vkAbEvalSurfSignAbi px py pz inw) (vkAbEvalSurfSignPost px py pz inw) :=
  brepVkAbReal.lift (by decide) (vkAbEvalSurfSign_callSpec px py pz inw)

/-- 3. SysV x86-64 `byteSem` `CodeImage.Spec` for `brep_stepv3_check_ax2`. -/
theorem vkStepV3CheckAx2_x64_spec :
    brepStepV3Img.Spec byteSem vkStepV3CheckAx2Dom "brep_stepv3_check_ax2"
      vkStepV3CheckAx2Abi vkStepV3CheckAx2Post :=
  brepStepV3Real.lift (by decide) vkStepV3CheckAx2_callSpec

/-- 4. SysV x86-64 `byteSem` `CodeImage.Spec` for `brep_vk_gcd_u64`. -/
theorem vkPolyGcdU64_x64_spec (a b : UInt64) :
    brepVKernelPolyImg.Spec byteSem (vkPolyGcdU64Dom a b) "brep_vk_gcd_u64"
      (vkPolyGcdU64Abi a b) (vkPolyGcdU64Post a b) :=
  brepVKernelPolyReal.lift (by decide) (vkPolyGcdU64_callSpec a b)

/-- 5. SysV x86-64 `byteSem` `CodeImage.Spec` for `brep_vk_orient2d`. -/
theorem vkPolyOrient2d_x64_spec (au av bu bv cu cv : UInt64) :
    brepVKernelPolyImg.Spec byteSem (vkPolyOrient2dDom au av bu bv cu cv) "brep_vk_orient2d"
      (vkPolyOrient2dAbi au av bu bv cu cv) (vkPolyOrient2dPost au av bu bv cu cv) :=
  brepVKernelPolyReal.lift (by decide) (vkPolyOrient2d_callSpec au av bu bv cu cv)

end

/-! ## 2. Generic Closed Host-Free Intel XED `stepB`/`ByteSteps` Mutating-Heap Lifter -/

private theorem x64_vk_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev x64VkByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
  mach := x64Machine
  CodeLoaded := X64V2CodeLoaded XedKrakenDecodeRel
  ProgClean := fun p => noBareRelLabelProg p = true
  byteSem := byteSem
  stepBDone := fun img baseAddr st => stepB img baseAddr st .done
  doneEff := Kraken.Effects.done
  effAll := fun e P => Kraken.Effects.All P e
  effReach := x64EffectsReach
  progOf := @_root_.Host.prog
  layoutOf := @_root_.Host.layout
  exeOf := @_root_.Host.exe
  interpOf := fun h => @_root_.Directives.interp (Kraken.Executable.labels (@_root_.Host.exe h))

private theorem x64VkByteSemBridge : ByteSemBridge x64VkByteSemOps where
  hLoaded := x64LoadedOk XedKrakenDecodeRel
  hDoneMk := fun _ => rfl
  hStep1 := fun _ _ _ => rfl
  hStepRel := fun _ _ _ => rfl
  hallDone := fun _ _ h => h
  hExeGetElem := fun h k => @_root_.Host.exe_getElem? h k
  hLoadTextSize := fun hload => by
    have hlen : (Kraken.Executable.program (@_root_.Host.exe _)).length =
        (_root_.Host.prog).length := by simp [_root_.Host.exe, Kraken.Layout.apply]
    rw [hlen]; exact hload.refines_prog.1.symm
  hLoadStart := fun hload => hload.layout_start
  hLoadFits := fun hload => hload.fits_addr
  hPcIff := fun _ _ => Iff.rfl
  hByteStepRelStutter := fun hra => byte_stepRel_stutter_of_ra_outside hra
  hBaseOfByteSteps := fun _ _ _ _ _ => trivial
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => x64_vk_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

private theorem x64_vk_fit0 {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem x64_vk_ra_outside (sz : Nat) : RaOutsideImage 0x400000 sz 0x1234 :=
  Or.inl (by decide)

private theorem x64_vk_byteStep_of_nativeSpec_mut
    (unit : QbeUnit) {maxB : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean unit.mod [] [] 0 maxB)
    (hMaxB : maxB + 8 < 2 ^ 64) (hBdLe : ∀ f, cert.bound f ≤ maxB)
    (hAcy : unit.mod.checkAcyclic = true)
    {img : CodeImage} (hImgSz : img.text.size < 2 ^ 63)
    (hHost : ∀ (b : Int64), b.toUInt64.toNat + img.text.size < 2 ^ 64 →
      ∃ h : _root_.Host, cert.code.IsInfixAt h.prog 0 ∧
        X64V2CodeLoaded XedKrakenDecodeRel img b h ∧ noBareRelLabelProg h.prog = true)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ unit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    (hent : img.entry? fn = some off)
    (hra : RaOutsideImage baseAddr img.text.size ra)
    (hargs : x64Target.ArgsIn args s) (hstack : x64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ x64BenchAbi.entryFrame s ra maxB ⋆ R)
    (hspec : ∀ m, P m → unit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 img baseAddr)
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s maxB ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  obtain ⟨host, hc, hload, hnoRel⟩ := hHost baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert unit cert hAcy rfl
    host hc ((x64LoadedOk XedKrakenDecodeRel).labels_unique hload) hmem
  let b := cert.bound fn
  let rsp := s.regs.get64 .rsp
  let P_lo : Mem 64 → Prop := region (rsp - BitVec.ofNat 64 maxB) (maxB - b)
  have hble : b ≤ maxB := hBdLe fn
  obtain ⟨m, hm, hmEqMax⟩ := sep_extract_eq hmemSep
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmEqMax
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  have hsplit : (P_lo ⋆ x64BenchAbi.entryFrame s ra b) ms :=
    sep_cast (sep_mono (fun _ hr => region_split_bound rsp hble (by omega) hr) hms)
      (sep_assoc _ _ _)
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (Eq m ⋆ (P_lo ⋆ x64BenchAbi.entryFrame s ra b)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have hrearr1 : (Eq m ⋆ (P_lo ⋆ x64BenchAbi.entryFrame s ra b)) =
      (Eq m ⋆ x64BenchAbi.entryFrame s ra b ⋆ P_lo) := by
    rw [sep_comm P_lo (x64BenchAbi.entryFrame s ra b), ← sep_assoc]
  have h2 : (Eq m ⋆ x64BenchAbi.entryFrame s ra b ⋆ P_lo ⋆ R) s.dmem :=
    sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  have hmEq : s.dmem =⋆ Eq m ⋆ x64BenchAbi.entryFrame s ra b ⋆ (P_lo ⋆ R) :=
    sep_cast h2 (sep_assoc (Eq m ⋆ x64BenchAbi.entryFrame s ra b) P_lo R)
  have hevHost := abi_of_returns x64BenchAbi host hfnSpec
    (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : x64BenchAbi.T.mach.labelAddr host fn = baseAddr + Int64.ofNat off :=
    ((x64LoadedOk XedKrakenDecodeRel).entry_label_eq hload hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually (x64Target.mach.step host)
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s maxB ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨r, ⟨⟩⟩, m', hq, hrets, hmem'⟩ => by
        have hr : st.data.regs.get64 .rax = r := x64BenchAbi.retGpr_eq_of_retsIn hrets
        have hQ : ∀ m1, Eq m' m1 → Q (st.data.regs.get64 .rax, ()) m1 := fun _ heq =>
          hr.symm ▸ heq ▸ hq
        have hExitMerge : (P_lo ⋆ x64BenchAbi.exitFrame s b) = x64BenchAbi.exitFrame s maxB := by
          have hsp' := region_split (a := rsp - BitVec.ofNat 64 maxB)
            (n1 := maxB - b) (n2 := b + 8) (by omega)
          rw [bv64_sub_add_sub rsp hble, show (maxB - b) + (b + 8) = maxB + 8 by omega] at hsp'
          exact hsp'.symm
        have hmem1 : ((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
            x64BenchAbi.exitFrame s b ⋆ (P_lo ⋆ R)) st.data.dmem :=
          sep_mono (fun _ hL => sep_mono hQ hL) hmem'
        have hmem2 : ((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
            x64BenchAbi.exitFrame s maxB ⋆ R) st.data.dmem := by
          have heq : (((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
              x64BenchAbi.exitFrame s b) ⋆ (P_lo ⋆ R)) =
              (((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
              x64BenchAbi.exitFrame s maxB) ⋆ R) := by
            rw [sep_assoc _ (x64BenchAbi.exitFrame s b) (P_lo ⋆ R),
              ← sep_assoc (x64BenchAbi.exitFrame s b) P_lo R,
              sep_comm (x64BenchAbi.exitFrame s b) P_lo, hExitMerge,
              ← sep_assoc _ (x64BenchAbi.exitFrame s maxB) R]
          exact sep_cast hmem1 heq
        exact ⟨hpc, hcal, hsp, hmem2⟩)
      hevHost
  exact x64VkByteSemBridge.eventually_byte_of_eventually_host trivial hload hImgSz hnoRel hra
    (fun st hp => hp.1) hevHost'

private theorem x64_exists_init_4096 (payload : List UInt8)
    (hplen : payload.length ≤ maxNativeArenaBytes) (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    ∃ (s : _root_.MachineData) (R : Mem 64 → Prop),
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      s.regs.get64 .rdi = a0 ∧ s.regs.get64 .rsi = a1 ∧ s.regs.get64 .rdx = a2 ∧
      s.regs.get64 .rcx = a3 ∧ s.regs.get64 .r8 = a4 ∧ s.regs.get64 .r9 = a5 ∧
      (s.dmem =⋆
        Eq (payload.At 0x20010#64) ⋆ x64BenchAbi.entryFrame s (0x1234 : Int64) 4096 ⋆ R) := by
  let s := x64LowInitOps.mkInit payload a0 a1 a2 a3 a4 a5
  have hargs := x64LowInitOk.args_eq payload a0 a1 a2 a3 a4 a5
  have hstack := x64LowInitOk.stack_pre payload a0 a1 a2 a3 a4 a5
  have hmsplit := x64LowInitOk.mem_split hplen a0 a1 a2 a3 a4 a5
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmsplit
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  obtain ⟨P_lo, hsplit⟩ := x64Machine.shrink_entryFrame s 0x1234 4096 maxNativeStack
    (by unfold maxNativeStack; decide) (by unfold maxNativeStack; decide) ms hms
  obtain ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩ := sep_iff.mp hsplit
  have h1 : (Eq (payload.At 0x20010#64) ⋆ (P_lo ⋆ x64BenchAbi.entryFrame s 0x1234 4096)) mf :=
    sep_iff.mpr ⟨ma, ms, hu2, hd2, hma, sep_iff.mpr ⟨mlo, mhi, hu3, hd3, hmlo, hmhi⟩⟩
  have hrearr1 : (Eq (payload.At 0x20010#64) ⋆ (P_lo ⋆ x64BenchAbi.entryFrame s 0x1234 4096)) =
      (Eq (payload.At 0x20010#64) ⋆ x64BenchAbi.entryFrame s 0x1234 4096 ⋆ P_lo) := by
    rw [sep_comm P_lo (x64BenchAbi.entryFrame s 0x1234 4096), ← sep_assoc]
  have h2 : (Eq (payload.At 0x20010#64) ⋆ x64BenchAbi.entryFrame s 0x1234 4096 ⋆ P_lo ⋆ _)
      s.dmem := sep_iff.mpr ⟨mf, mR, hu1, hd1, sep_cast h1 hrearr1, hmR⟩
  exact ⟨s, P_lo ⋆ _, hstack, hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2.1,
    hargs.2.2.2.2.1, hargs.2.2.2.2.2,
    sep_cast h2
      (sep_assoc (Eq (payload.At 0x20010#64) ⋆ x64BenchAbi.entryFrame s 0x1234 4096) P_lo _)⟩

/-! ## 3. Flagship SysV x86-64 `ByteSteps` Soundness & Shared-Witness Composition -/

public section

/-- **Flagship SysV x86-64 STEP v3 Export `ByteSteps` Soundness & Anti-Stub Completeness
(`brepStepV3Img`):**
For ANY observed Intel XED `ByteSteps` run of `brep_stepv3_export` (with NO assumption on `rax`),
certifies full tri-branch return-code behavior (`rax ∈ {1, 5, 6}`):
* `rax = 1#64`: writes exact `stepV3ExportBytes sc` into `bufPtr` and exact length to `outLenPtr`,
  certifies `StepV3SceneValid sc` (from which all `brep_stepv3_export_soundness` properties follow,
  including explicit ISO-10303-21 framing, AIC 514 `WR5`, `CReal` cone `< cPi / 2`, and
  non-spindle torus below);
* `rax = 5#64`: proves `stepV3MaxCap < cap` or `StepV3SceneValid sc ∧ cap < out.length`, zeroing
  `*outLenPtr` and preserving `StepV3SceneAt ⋆ R_scene`;
* `rax = 6#64`: proves `cap ≤ stepV3MaxCap ∧ (¬ StepV3SceneValid sc ∨ ¬ StepV3ScenePtrsOk ...)`,
  zeroing `*outLenPtr` and preserving `StepV3SceneAt ⋆ R_scene`;
* Under `StepV3ScenePtrsOk descPtr sc st'.data.dmem`, delivers `brep_stepv3_export_complete`
  anti-stub `iff` characterizations for `rax = 1#64`, `5#64`, and `6#64`! -/
theorem vkStepV3_x64_export_sound_and_complete
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sc : StepV3SceneModel} {R_scene R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepStepV3Img.text.size < 2 ^ 64)
    (hent : brepStepV3Img.entry? "brep_stepv3_export" = some off)
    (hra : RaOutsideImage baseAddr brepStepV3Img.text.size ra)
    (hArg0 : s.regs.get64 .rdi = descPtr) (hArg1 : s.regs.get64 .rsi = bufPtr)
    (hArg2 : s.regs.get64 .rdx = capBv) (hArg3 : s.regs.get64 .rcx = outLenPtr)
    (hstack : x64BenchAbi.stackPre s ra)
    (hOutNe : outLenPtr ≠ 0#64) (hDescNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64)
    (hmem : s.dmem =⋆
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
        StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
      x64BenchAbi.entryFrame s ra 2048 ⋆ R_caller)
    (hsteps : ByteSteps brepStepV3Img baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) :
    let rc := st'.data.regs.get64 .rax
    (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) ∧
    (rc = 1#64 →
      StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap ∧
      (stepV3ExportBytes sc).length ≤ capBv.toNat ∧
      (st'.data.dmem =⋆
        (bytes bufPtr (stepV3ExportBytes sc) ⋆
          region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
            (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
          cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
          StepV3SceneLiveAt descPtr sc ⋆ R_scene) ⋆
        x64BenchAbi.exitFrame s 2048 ⋆ R_caller) ∧
      (let out := stepV3ExportBytes sc
       ((∃ suf, out = stepV3AsciiBytes "ISO-10303-21;\nHEADER;\n" ++ suf) ∧
        (∃ pre, out = pre ++ stepV3AsciiBytes "ENDSEC;\nEND-ISO-10303-21;\n") ∧
        (∃ pre suf, out = pre ++ stepV3AbsrSdrBytes sc ++ suf)) ∧
       StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) ∧
       (∀ f (hf : f < sc.faces.length),
         let fc := sc.faces[f]'hf
         (fc.surfKind = stepV3SurfCone →
           (0 : CReal) < stepV3NatCReal sc.flags fc.rMinorS ∧
           stepV3NatCReal sc.flags fc.rMinorS < cPi / (2 : CReal)) ∧
         (fc.surfKind = stepV3SurfTorus →
           (0 : Rat) < stepV3NatRat sc.flags fc.rMinorS ∧
           stepV3NatRat sc.flags fc.rMinorS < stepV3NatRat sc.flags fc.rMajorS)))) ∧
    (rc = 5#64 →
      (stepV3MaxCap < capBv.toNat ∨
        (StepV3SceneValid sc ∧ capBv.toNat < (stepV3ExportBytes sc).length)) ∧
      (st'.data.dmem =⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
          StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
        x64BenchAbi.exitFrame s 2048 ⋆ R_caller)) ∧
    (rc = 6#64 →
      capBv.toNat ≤ stepV3MaxCap ∧
      (¬ StepV3SceneValid sc ∨ ¬ StepV3ScenePtrsOk descPtr sc st'.data.dmem) ∧
      (st'.data.dmem =⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
          StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
        x64BenchAbi.exitFrame s 2048 ⋆ R_caller)) ∧
    (StepV3ScenePtrsOk descPtr sc st'.data.dmem →
      (rc = 1#64 ↔ StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap ∧
        (stepV3ExportBytes sc).length ≤ capBv.toNat) ∧
      (rc = 6#64 ↔ capBv.toNat ≤ stepV3MaxCap ∧ ¬ StepV3SceneValid sc) ∧
      (StepV3SceneValid sc ∧ capBv.toNat ≤ stepV3MaxCap →
        rc ≠ 6#64 ∧
        (rc = 1#64 ↔ (stepV3ExportBytes sc).length ≤ capBv.toNat) ∧
        (rc = 5#64 ↔ capBv.toNat < (stepV3ExportBytes sc).length))) := by
  have hmemFn : (⟨"brep_stepv3_export", nativeSig vkStepV3ExportNativeArgs, [i64],
      brep_stepv3_export.body⟩ : Fn) ∈ brepStepExportV3Unit.mod.fns := by
    change brep_stepv3_export ∈ brepStepExportV3Mod.fns
    simp [brepStepExportV3Mod, brepStepExportV3_fns]
  have hev := x64_vk_byteStep_of_nativeSpec_mut brepStepExportV3Unit brepStepV3X64Cert
    (maxB := 2048) (by decide)
    brepStepV3X64Cert.bound_le_max brepStepExportV3Mod_checkAcyclic brepStepV3Img_ok.size_lt
    (fun b hb =>
      let hL := brepStepV3Img.loaded b hb
      ⟨brepStepV3Img.hostOf b, hL.1, hL.2, brepStepV3_noBareRelLabel b hb⟩)
    hmemFn hfit hent hra
    (x64Machine.argsIn_4 hArg0 hArg1 hArg2 hArg3) hstack hmem
    (fun _ hm => vkStepV3Export_nativeSpec hOutNe hDescNe hBufNe hm)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost
  obtain ⟨m1, mE, huE, hdjE, ⟨hRng, h1, h5, h6⟩, hmE⟩ := sep_iff.mp h12
  have hLift : ∀ {P : Mem 64 → Prop}, P m1 →
      (P ⋆ x64BenchAbi.exitFrame s 2048 ⋆ R_caller) st'.data.dmem := fun hP =>
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hP, hmE⟩, hmR⟩
  have hSub1 : (Eq m1 ⋆ (x64BenchAbi.exitFrame s 2048 ⋆ R_caller)) st'.data.dmem :=
    sep_cast (hLift (P := Eq m1) rfl) (sep_assoc _ _ _)
  have h6' : st'.data.regs.get64 .rax = 6#64 →
      capBv.toNat ≤ stepV3MaxCap ∧
      (¬ StepV3SceneValid sc ∨ ¬ StepV3ScenePtrsOk descPtr sc st'.data.dmem) ∧
      (st'.data.dmem =⋆
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆
          StepV3SceneAt descPtr sc ⋆ R_scene) ⋆
        x64BenchAbi.exitFrame s 2048 ⋆ R_caller) := by
    intro hEq6
    obtain ⟨hCap, hDisj, hM6⟩ := h6 hEq6
    refine ⟨hCap, ?_, hLift hM6⟩
    rcases hDisj with hNV | hNL
    · exact Or.inl hNV
    · refine Or.inr fun hPtrs => hNL ?_
      have hM6Re : (StepV3SceneAt descPtr sc ⋆
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64 ⋆ R_scene)) m1 := by
        have hEq : (((region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64) ⋆
            StepV3SceneAt descPtr sc) ⋆ R_scene) =
            (StepV3SceneAt descPtr sc ⋆
              ((region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64) ⋆ R_scene)) := by
          rw [sep_comm (region bufPtr capBv.toNat ⋆ cell64 outLenPtr 0#64), sep_assoc]
        exact sep_cast hM6 hEq
      obtain ⟨mSc, mRest, huS, hdjS, hAtSc, hRestSc⟩ := sep_iff.mp hM6Re
      have hSubSc : (Eq mSc ⋆ (Eq mRest ⋆
          (x64BenchAbi.exitFrame s 2048 ⋆ R_caller))) st'.data.dmem := by
        have h1' : ((Eq mSc ⋆ Eq mRest) ⋆
            (x64BenchAbi.exitFrame s 2048 ⋆ R_caller)) st'.data.dmem :=
          sep_mono (fun _ heq => heq ▸ sep_iff.mpr ⟨mSc, mRest, huS, hdjS, rfl, rfl⟩) hSub1
        exact sep_cast h1' (sep_assoc _ _ _)
      exact sep_iff.mpr ⟨mSc, mRest, huS, hdjS,
        vk_stepV3_liveAt_of_ptrsOk_super hSubSc hAtSc hPtrs, hRestSc⟩
  refine ⟨hRng, fun hOk => ?_, fun hEq5 => let ⟨hBad, hM5⟩ := h5 hEq5; ⟨hBad, hLift hM5⟩,
    h6', fun hPtrs => brep_stepv3_export_complete hRng
      (fun h => let ⟨hV, hC, hL, _⟩ := h1 h; ⟨hV, hC, hL⟩)
      (fun h => (h5 h).1)
      (fun h => let ⟨hC, hD, _⟩ := h6' h; ⟨hC, hD.resolve_right (fun hnp => hnp hPtrs)⟩)⟩
  obtain ⟨hV, hCap, hLen, hM1⟩ := h1 hOk
  have hS := brep_stepv3_export_soundness hV
  exact ⟨hV, hCap, hLen, hLift hM1,
    ⟨hS.1.1, hS.1.2.1, hS.1.2.2.2.2⟩, hS.2.2.2.1.1, fun f hf =>
      ⟨(hS.2.2.2.2.2.2.2.2.1 f hf).2.2.1, (hS.2.2.2.2.2.2.2.2.1 f hf).2.2.2⟩⟩

/-- **Flagship SysV x86-64 CSG Point-in-Solid `ByteSteps` Soundness (`brepVkAbImg`):**
An observed Intel XED `ByteSteps` run of `brep_vkab_classify_point_csg` returning `rax = 1#64`
writes exact `cls := vkabClassifyPointCsg sol pt` to `outPtr`, directly implying
`vkabSolidSet3 sol p` (`INSIDE`) or `¬ vkabSolidSet3 sol p` (`OUTSIDE`) over `CReal³`! -/
theorem vkAb_x64_classify_csg_sound_set3
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {st' : _root_.MachineState}
    {solPtr ptPtr scrPtr scrCap outPtr : BitVec 64}
    {sol : VkabSolidDescModel} {pt : VkabPt3Model} {P R_csg R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVkAbImg.text.size < 2 ^ 64)
    (hent : brepVkAbImg.entry? "brep_vkab_classify_point_csg" = some off)
    (hra : RaOutsideImage baseAddr brepVkAbImg.text.size ra)
    (hArg0 : s.regs.get64 .rdi = solPtr) (hArg1 : s.regs.get64 .rsi = ptPtr)
    (hArg2 : s.regs.get64 .rdx = scrPtr) (hArg3 : s.regs.get64 .rcx = scrCap)
    (hArg4 : s.regs.get64 .r8 = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hSolNe : solPtr ≠ 0#64) (hPtNe : ptPtr ≠ 0#64) (hScrNe : scrPtr ≠ 0#64)
    (hOutNe : outPtr ≠ 0#64)
    (hP : ∀ m, P m → VkabSolidDescRoAt solPtr sol m ∧ VkabPt3RoAt ptPtr pt m ∧
      (sol.nodes.length ≤ scrCap.toNat →
        (VkabWord64Slots scrPtr sol.nodes.length ⋆ VkabWord64Slots outPtr 1 ⋆ R_csg) m))
    (hRRo : ∀ mR, R_csg mR → VkabSolidDescRoAt solPtr sol mR ∧ VkabPt3RoAt ptPtr pt mR)
    (hmem : s.dmem =⋆ P ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller)
    (hsteps : ByteSteps brepVkAbImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st')
    (hpc : st'.pc = ra) (hOk : st'.data.regs.get64 .rax = 1#64) :
    let p : Pt3 := (CReal.ofRat (pt.x : Rat), CReal.ofRat (pt.y : Rat), CReal.ofRat (pt.z : Rat))
    let cls := vkabClassifyPointCsg sol pt
    VkabSolidDescValid sol ∧
    (st'.data.dmem =⋆
      (VkabWord64Slots scrPtr sol.nodes.length ⋆
        cell64 outPtr (BitVec.ofNat 64 cls) ⋆ R_csg) ⋆
      x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
    (cls = vkabClassInside → vkabSolidSet3 sol p) ∧
    (cls = vkabClassOutside → ¬ vkabSolidSet3 sol p) := by
  have hmemFn : (⟨"brep_vkab_classify_point_csg", nativeSig vkAbClassifyCsgNativeArgs, [i64],
      brep_vkab_classify_point_csg.body⟩ : Fn) ∈ brepVKernelAnalyticBoolUnit.mod.fns := by
    change brep_vkab_classify_point_csg ∈ brepVKernelAnalyticBoolMod.fns
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  have hev := x64_vk_byteStep_of_nativeSpec_mut brepVKernelAnalyticBoolUnit brepVkAbX64Cert
    (maxB := 4096) (by decide)
    brepVkAbX64Cert.bound_le_max brepVKernelAnalyticBoolMod_checkAcyclic brepVkAbImg_ok.size_lt
    (fun b hb =>
      let hL := brepVkAbImg.loaded b hb
      ⟨brepVkAbImg.hostOf b, hL.1, hL.2, brepVkAb_noBareRelLabel b hb⟩)
    hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 hArg0 hArg1 hArg2 hArg3 hArg4) hstack hmem
    (fun _ hm =>
      let ⟨hS, hPt, hSl⟩ := hP _ hm
      vkAbClassifyCsg_nativeSpec hSolNe hPtNe hScrNe hOutNe hS hPt hRRo hSl)
  have hPost := byte_eventually_sound_at_ra hra
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev) hsteps hpc
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost
  obtain ⟨m1, mE, huE, hdjE, ⟨_, _, hSound⟩, hmE⟩ := sep_iff.mp h12
  obtain ⟨hSolV, _, _, _, _, hM1⟩ := hSound hOk
  have hSet := vkab_classify_point_csg_sound hSolV pt
  exact ⟨hSolV,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hM1, hmE⟩, hmR⟩,
    hSet.1, hSet.2.1⟩

/-- **Flagship SHARED-WITNESS SysV x86-64 Machine-Code Composition (`V4a → V4b`):**
Takes ONE concrete `VkabShellModel sh` and composes TWO observed host-free Intel XED `ByteSteps`
runs across `brepVkAbImg` (`brep_vkab_pack_step_v3_desc`) and `brepStepV3Img`
(`brep_stepv3_export`), threading the packed `BrepStepV3Desc` memory DIRECTLY from `st1.data.dmem`
into `s1.dmem` via `vkab_packed_desc_implies_stepV3SceneLiveAt` to certify `VkabShellWatertight sh`,
`VkabShellConesOk sh`, `StepV3SceneValid sc` (yielding full `brep_stepv3_export_soundness`),
`StepV3Wr5Valid`, and exact `stepV3ExportBytes (vkabShellToStepV3Scene sh stepFlags.toNat)` in
`st2.data.dmem` for THAT EXACT SAME `sh`! -/
theorem vkAb_x64_pack_then_stepv3_sound
    {baseAb baseV3 ra0 ra1 : Int64} {offPack offExp : Nat}
    {s0 s1 : _root_.MachineData} {st1 st2 : _root_.MachineState}
    {hdrPtr bufsPtr sbPtr stepFlags descPtr bufPtr capBv outLenPtr oldLen : BitVec 64}
    {sh : VkabShellModel} {srcCaps dstCaps : VkabShellCaps}
    {P0 R_ro R_caller0 R_caller1 : Mem 64 → Prop}
    (hfitAb : baseAb.toUInt64.toNat + brepVkAbImg.text.size < 2 ^ 64)
    (hentPack : brepVkAbImg.entry? "brep_vkab_pack_step_v3_desc" = some offPack)
    (hra0 : RaOutsideImage baseAb brepVkAbImg.text.size ra0)
    (hPArg0 : s0.regs.get64 .rdi = hdrPtr) (hPArg1 : s0.regs.get64 .rsi = bufsPtr)
    (hPArg2 : s0.regs.get64 .rdx = sbPtr) (hPArg3 : s0.regs.get64 .rcx = stepFlags)
    (hPArg4 : s0.regs.get64 .r8 = descPtr) (hstack0 : x64BenchAbi.stackPre s0 ra0)
    (hhNe : hdrPtr ≠ 0#64) (hbNe : bufsPtr ≠ 0#64) (hsbNe : sbPtr ≠ 0#64)
    (hdNe : descPtr ≠ 0#64) (hBufNe : bufPtr ≠ 0#64) (hOutNe : outLenPtr ≠ 0#64)
    (hVertId : ∀ (i : Nat) (hi : i < sh.verts.length), (sh.verts[i]'hi).geomVertId = i)
    (hP0 : ∀ m, P0 m → VkabShellHdrRoAt hdrPtr sh.hdr m ∧
      VkabShellBufsRoAt bufsPtr sh srcCaps m ∧
      VkabStepV3TargetRegion sbPtr descPtr sh.hdr dstCaps
        (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) m)
    (hRRo : ∀ mR, (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro) mR →
      VkabShellHdrRoAt hdrPtr sh.hdr mR ∧ VkabShellBufsRoAt bufsPtr sh srcCaps mR)
    (hmem0 : s0.dmem =⋆ P0 ⋆ x64BenchAbi.entryFrame s0 ra0 4096 ⋆ R_caller0)
    (hsteps1 : ByteSteps brepVkAbImg baseAb ⟨s0, baseAb + Int64.ofNat offPack⟩ st1)
    (hpc1 : st1.pc = ra0) (hOk1 : st1.data.regs.get64 .rax = 1#64)
    (hfitV3 : baseV3.toUInt64.toNat + brepStepV3Img.text.size < 2 ^ 64)
    (hentExp : brepStepV3Img.entry? "brep_stepv3_export" = some offExp)
    (hra1 : RaOutsideImage baseV3 brepStepV3Img.text.size ra1)
    (hEArg0 : s1.regs.get64 .rdi = descPtr) (hEArg1 : s1.regs.get64 .rsi = bufPtr)
    (hEArg2 : s1.regs.get64 .rdx = capBv) (hEArg3 : s1.regs.get64 .rcx = outLenPtr)
    (hstack1 : x64BenchAbi.stackPre s1 ra1)
    (hChainHeap : ∀ Q : Mem 64 → Prop,
      (st1.data.dmem =⋆ Q ⋆ x64BenchAbi.exitFrame s0 4096 ⋆ R_caller0) →
      (s1.dmem =⋆ Q ⋆ x64BenchAbi.entryFrame s1 ra1 2048 ⋆ R_caller1))
    (hsteps2 : ByteSteps brepStepV3Img baseV3 ⟨s1, baseV3 + Int64.ofNat offExp⟩ st2)
    (hpc2 : st2.pc = ra1) (hOk2 : st2.data.regs.get64 .rax = 1#64) :
    let sc := vkabShellToStepV3Scene sh stepFlags.toNat
    VkabShellWatertight sh ∧ VkabShellConesOk sh stepFlags.toNat ∧ StepV3SceneValid sc ∧
    (st2.data.dmem =⋆
      (bytes bufPtr (stepV3ExportBytes sc) ⋆
        region (bufPtr + BitVec.ofNat 64 (stepV3ExportBytes sc).length)
          (capBv.toNat - (stepV3ExportBytes sc).length) ⋆
        cell64 outLenPtr (BitVec.ofNat 64 (stepV3ExportBytes sc).length) ⋆
        StepV3SceneLiveAt descPtr sc ⋆ R_ro) ⋆
      x64BenchAbi.exitFrame s1 2048 ⋆ R_caller1) ∧
    StepV3Wr5Valid sc (stepV3CanonicalSolidEnv sc) := by
  have hmemPack : (⟨"brep_vkab_pack_step_v3_desc", nativeSig vkAbPackStepV3DescNativeArgs, [i64],
      brep_vkab_pack_step_v3_desc.body⟩ : Fn) ∈ brepVKernelAnalyticBoolUnit.mod.fns := by
    change brep_vkab_pack_step_v3_desc ∈ brepVKernelAnalyticBoolMod.fns
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  have hev1 := x64_vk_byteStep_of_nativeSpec_mut brepVKernelAnalyticBoolUnit brepVkAbX64Cert
    (maxB := 4096) (by decide)
    brepVkAbX64Cert.bound_le_max brepVKernelAnalyticBoolMod_checkAcyclic brepVkAbImg_ok.size_lt
    (fun b hb =>
      let hL := brepVkAbImg.loaded b hb
      ⟨brepVkAbImg.hostOf b, hL.1, hL.2, brepVkAb_noBareRelLabel b hb⟩)
    hmemPack hfitAb hentPack hra0
    (x64BenchAbi.argsIn_5 hPArg0 hPArg1 hPArg2 hPArg3 hPArg4) hstack0 hmem0
    (fun _ hm =>
      let ⟨hH, hB, hT⟩ := hP0 _ hm
      vkAbPackStepV3Desc_nativeSpec hhNe hbNe hsbNe hdNe hH hB hRRo hT)
  have hPost1 := byte_eventually_sound_at_ra hra0
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hev1) hsteps1 hpc1
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPost1
  obtain ⟨m1, mE, huE, hdjE, ⟨_, hIff1, hSc1⟩, hmE⟩ := sep_iff.mp h12
  obtain ⟨hFl3, hWt, _, _, hCones⟩ := hIff1.mp hOk1
  have hPacked : (VkabStepV3PackedSceneAt descPtr sh stepFlags.toNat ⋆
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro)) m1 := hSc1 hOk1
  have hSt1Mem : st1.data.dmem =⋆
      (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
        StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆ R_ro) ⋆
      x64BenchAbi.exitFrame s0 4096 ⋆ R_caller0 := by
    have hAt : (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆
        StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆ R_ro) m1 := by
      have hL : (StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆
          (region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen ⋆ R_ro)) m1 :=
        sep_mono (fun _ h => (vkab_packed_desc_implies_stepV3SceneLiveAt hWt hFl3 hVertId h).1)
          hPacked
      have hEq : (StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat) ⋆
          ((region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen) ⋆ R_ro)) =
          (((region bufPtr capBv.toNat ⋆ cell64 outLenPtr oldLen) ⋆
            StepV3SceneAt descPtr (vkabShellToStepV3Scene sh stepFlags.toNat)) ⋆ R_ro) := by
        rw [← sep_assoc, sep_comm (StepV3SceneAt _ _)]
      exact sep_cast hL hEq
    exact sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hAt, hmE⟩, hmR⟩
  have hS1Mem := hChainHeap _ hSt1Mem
  obtain ⟨_, hExp1, _, _, _⟩ := vkStepV3_x64_export_sound_and_complete hfitV3 hentExp hra1
    hEArg0 hEArg1 hEArg2 hEArg3 hstack1 hOutNe hdNe hBufNe hS1Mem hsteps2 hpc2
  obtain ⟨hV, _, _, hM2, _, hWr5, _⟩ := hExp1 hOk2
  exact ⟨hWt, hCones, hV, hM2, hWr5⟩

/-- **Flagship SysV x86-64 Polyhedral Kernel `ByteSteps` Soundness (`brepVKernelPolyImg`):**
Observed Intel XED `ByteSteps` runs of `brep_vk_check_shell_wf` (returning `rax = 1#64`) and
`brep_vk_shell_signed_vol6` certify `VkPolyShellWf sh` and exact 128-bit Green-Gauss `6 * Vol`! -/
theorem vkPoly_x64_shell_wf_and_vol6_sound
    {baseAddr raW raV : Int64} {offW offV : Nat}
    {sW sV : _root_.MachineData} {stW stV : _root_.MachineState}
    {hdrPtr bufsPtr outPtr : BitVec 64} {sh : VkPolyShellModel} {caps : VkPolyCaps}
    {PW RV R_callerW R_callerV : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVKernelPolyImg.text.size < 2 ^ 64)
    (hentW : brepVKernelPolyImg.entry? "brep_vk_check_shell_wf" = some offW)
    (hentV : brepVKernelPolyImg.entry? "brep_vk_shell_signed_vol6" = some offV)
    (hraW : RaOutsideImage baseAddr brepVKernelPolyImg.text.size raW)
    (hraV : RaOutsideImage baseAddr brepVKernelPolyImg.text.size raV)
    (hW0 : sW.regs.get64 .rdi = hdrPtr) (hW1 : sW.regs.get64 .rsi = bufsPtr)
    (hstackW : x64BenchAbi.stackPre sW raW)
    (hPW : ∀ m, PW m → VkPolyShellRoAt hdrPtr bufsPtr sh caps m)
    (hmemW : sW.dmem =⋆ PW ⋆ x64BenchAbi.entryFrame sW raW 4096 ⋆ R_callerW)
    (hstepsW : ByteSteps brepVKernelPolyImg baseAddr ⟨sW, baseAddr + Int64.ofNat offW⟩ stW)
    (hpcW : stW.pc = raW) (hOkW : stW.data.regs.get64 .rax = 1#64)
    (hV0 : sV.regs.get64 .rdi = hdrPtr) (hV1 : sV.regs.get64 .rsi = bufsPtr)
    (hV2 : sV.regs.get64 .rdx = outPtr) (hstackV : x64BenchAbi.stackPre sV raV)
    (hPlanar : VkPolyPlanarGridShellWf sh)
    (hRV : ∀ mR, RV mR → VkPolyShellRoAt hdrPtr bufsPtr sh caps mR)
    (hmemV : sV.dmem =⋆ (VkPolyWordsBuf outPtr 2 ⋆ RV) ⋆
      x64BenchAbi.entryFrame sV raV 4096 ⋆ R_callerV)
    (hstepsV : ByteSteps brepVKernelPolyImg baseAddr ⟨sV, baseAddr + Int64.ofNat offV⟩ stV)
    (hpcV : stV.pc = raV) :
    VkPolyShellWf sh ∧ stV.data.regs.get64 .rax = 1#64 ∧
    ∃ v6 : VkPolyI128Model, v6.val = vkPolyShellSignedVol6 sh ∧
      (stV.data.dmem =⋆ (VkPolyI128At outPtr v6 ⋆ RV) ⋆
        x64BenchAbi.exitFrame sV 4096 ⋆ R_callerV) := by
  have hmemFnW : (⟨"brep_vk_check_shell_wf", nativeSig vkPolyCheckShellWfNativeArgs, [i64],
      brep_vk_check_shell_wf.body⟩ : Fn) ∈ brepVKernelPolyUnit.mod.fns := by
    change brep_vk_check_shell_wf ∈ brepVKernelPolyMod.fns
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  have hmemFnV : (⟨"brep_vk_shell_signed_vol6", nativeSig vkPolyShellSignedVol6NativeArgs, [i64],
      brep_vk_shell_signed_vol6.body⟩ : Fn) ∈ brepVKernelPolyUnit.mod.fns := by
    change brep_vk_shell_signed_vol6 ∈ brepVKernelPolyMod.fns
    simp [brepVKernelPolyMod, brepVKernelPoly_fns]
  have hevW := x64_vk_byteStep_of_nativeSpec_mut brepVKernelPolyUnit brepVKernelPolyX64Cert
    (maxB := 4096) (by decide)
    brepVKernelPolyX64Cert.bound_le_max brepVKernelPolyMod_checkAcyclic
    brepVKernelPolyImg_ok.size_lt
    (fun b hb =>
      let hL := brepVKernelPolyImg.loaded b hb
      ⟨brepVKernelPolyImg.hostOf b, hL.1, hL.2, brepVKernelPoly_noBareRelLabel b hb⟩)
    hmemFnW hfit hentW hraW
    (x64BenchAbi.argsIn_2 hW0 hW1) hstackW hmemW
    (fun _ hm =>
      let ⟨body, hbm, hwp⟩ :=
        vkPolyCheckShellWf_nativeSpec (X := fun _ _ _ _ => False) (hPW _ hm)
      ⟨body, hbm, wp_mono (fun _ _ h => h.2) (fun _ _ _ _ h => h) _ _ hwp⟩)
  have hPostW := byte_eventually_sound_at_ra hraW
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hevW) hstepsW hpcW
  obtain ⟨_, _, _, _, h12W, _⟩ := sep_iff.mp hPostW
  obtain ⟨_, _, _, _, ⟨_, hIffW⟩, _⟩ := sep_iff.mp h12W
  have hWf : VkPolyShellWf sh := (hIffW.mp hOkW).1
  have hevV := x64_vk_byteStep_of_nativeSpec_mut brepVKernelPolyUnit brepVKernelPolyX64Cert
    (maxB := 4096) (by decide)
    brepVKernelPolyX64Cert.bound_le_max brepVKernelPolyMod_checkAcyclic
    brepVKernelPolyImg_ok.size_lt
    (fun b hb =>
      let hL := brepVKernelPolyImg.loaded b hb
      ⟨brepVKernelPolyImg.hostOf b, hL.1, hL.2, brepVKernelPoly_noBareRelLabel b hb⟩)
    hmemFnV hfit hentV hraV
    (x64BenchAbi.argsIn_3 hV0 hV1 hV2) hstackV hmemV
    (fun _ hm => vkPolyShellSignedVol6_nativeSpec hPlanar hm hRV)
  have hPostV := byte_eventually_sound_at_ra hraV
    (eventually_weaken _ _ _ _ (fun st h => ⟨h.1, h.2.2.2⟩) hevV) hstepsV hpcV
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hPostV
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, v6, hV6At, hV6Eq⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨hWf, hRc1, v6, hV6Eq,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hV6At, hmE⟩, hmR⟩⟩

/-- **Concrete `rax = 1#64` Non-Vacuity SysV x86-64 `ByteSteps` Witness (`brepVkAbImg`):**
Executes `brep_vkab_classify_point_csg` from a concrete constrained x86-64 machine state holding
the `272`-byte unit-sphere CSG payload (`witVkAbPayload 0x20010#64`), proving termination at `ra`,
`rax = 1#64`, `*outPtr = 1#64` (`INSIDE`), AND `vkabSolidSet3 witVkAbSol (0, 0, 0)`! -/
theorem vkAb_x64_classify_csg_inside_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkAbImg.entry? "brep_vkab_classify_point_csg" = some off ∧
      off < brepVkAbImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkAbImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      loadVal st'.data.dmem i64 (0x20010#64 + 264#64) = some 1#64 ∧
      vkabSolidSet3 witVkAbSol
        (CReal.ofRat (witVkAbPt.x : Rat), CReal.ofRat (witVkAbPt.y : Rat),
         CReal.ofRat (witVkAbPt.z : Rat)) := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkAbImg_ok.entry_ok "brep_vkab_classify_point_csg" (by decide)
  have hfit := x64_vk_fit0 brepVkAbImg_ok.size_lt
  have hra := x64_vk_ra_outside brepVkAbImg.text.size
  have hplen : (witVkAbPayload 0x20010#64).length ≤ maxNativeArenaBytes := by
    rw [witVkAbPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, ha4, _, hm4096⟩ :=
    x64_exists_init_4096 (witVkAbPayload 0x20010#64) hplen
      0x20010#64 (0x20010#64 + 224#64) (0x20010#64 + 256#64) 1#64 (0x20010#64 + 264#64) 0#64
  have hmemFn : (⟨"brep_vkab_classify_point_csg", nativeSig vkAbClassifyCsgNativeArgs, [i64],
      brep_vkab_classify_point_csg.body⟩ : Fn) ∈ brepVKernelAnalyticBoolUnit.mod.fns := by
    change brep_vkab_classify_point_csg ∈ brepVKernelAnalyticBoolMod.fns
    simp [brepVKernelAnalyticBoolMod, brepVKernelAnalyticBool_fns]
  have hev := x64_vk_byteStep_of_nativeSpec_mut brepVKernelAnalyticBoolUnit brepVkAbX64Cert
    (maxB := 4096) (by decide)
    brepVkAbX64Cert.bound_le_max brepVKernelAnalyticBoolMod_checkAcyclic brepVkAbImg_ok.size_lt
    (fun b hb =>
      let hL := brepVkAbImg.loaded b hb
      ⟨brepVkAbImg.hostOf b, hL.1, hL.2, brepVkAb_noBareRelLabel b hb⟩)
    hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hm4096
    (fun m hm => hm ▸ witVkAbClassifyCsg_nativeSpec_ok 0x20010#64 (Or.inl rfl))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hLd1, hSet⟩, hmE⟩ := sep_iff.mp h12
  have hLd12 : loadVal m12 i64 (0x20010#64 + 264#64) = some 1#64 :=
    loadVal_frame (sep_iff.mpr ⟨m1, mE, huE, hdjE, rfl, hmE⟩ : (Eq m1 ⋆ _) m12) hLd1
  have hLdFull : loadVal st'.data.dmem i64 (0x20010#64 + 264#64) = some 1#64 :=
    loadVal_frame (sep_iff.mpr ⟨m12, mR, huR, hdjR, rfl, hmR⟩ : (Eq m12 ⋆ _) st'.data.dmem) hLd12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hLdFull, hSet⟩

/-! ## 4. `<= std3` Compile-Time Axiom Guards (`10` Public Theorems) -/

#assert_std3 vkAbCheckSurf_x64_spec
#assert_std3 vkAbEvalSurfSign_x64_spec
#assert_std3 vkStepV3CheckAx2_x64_spec
#assert_std3 vkPolyGcdU64_x64_spec
#assert_std3 vkPolyOrient2d_x64_spec
#assert_std3 vkStepV3_x64_export_sound_and_complete
#assert_std3 vkAb_x64_classify_csg_sound_set3
#assert_std3 vkAb_x64_pack_then_stepv3_sound
#assert_std3 vkPoly_x64_shell_wf_and_vol6_sound
#assert_std3 vkAb_x64_classify_csg_inside_witness

end

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSoundness
