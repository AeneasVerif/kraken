/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTrace
public import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceCallSpecs
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceMath
import LeanQbe.T.Examples.BRep.Proofs.VKernelSsiTraceChainMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free SysV x86-64 `byteSem` Soundness for `NativeBRepVKernelSsiTrace`
  (`Amd64/NativeBRepVKernelSsiTraceSoundness.lean`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
Unconditional closed Intel XED `ByteSteps` total correctness across ALL 6 exports + 2 witnesses:
1. `vkst_x64_eval_surf_grad_q_total` (`brep_vkst_eval_surf_grad_q`)
2. `vkst_x64_ssi_tangent_q_total` (`brep_vkst_ssi_tangent_q`)
3. `vkst_x64_newton_project_step_total` (`brep_vkst_newton_project_step`)
4. `vkst_x64_march_ssi_segment_total` (`brep_vkst_march_ssi_segment`)
5. `vkst_x64_detect_branch_and_split_total` (`brep_vkst_detect_branch_and_split`)
6. `vkst_x64_fit_hermite_bezier_seg_total` (`brep_vkst_fit_hermite_bezier_seg`)
7. `vkst_x64_ellipse_tangent_witness`: concrete `rax = 1#64` Plane∩Cyl ellipse witness
8. `vkst_x64_steinmetz_march_witness`: concrete `rax = 1#64` Steinmetz Cyl∩Cyl march witness
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTraceSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelSsiTrace
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTrace

/-! ## 1. Closed Host-Free Intel XED `stepB`/`ByteSteps` Lifter -/

private theorem x64_vkst_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev x64VkStByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem x64VkStByteSemBridge : ByteSemBridge x64VkStByteSemOps where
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => x64_vkst_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

private theorem x64_vkst_fit0 {sz : Nat} (hsz : sz < 2 ^ 63) :
    (0x400000 : Int64).toUInt64.toNat + sz < 2 ^ 64 := by
  rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega

private theorem x64_vkst_ra_outside (sz : Nat) : RaOutsideImage 0x400000 sz 0x1234 :=
  Or.inl (by decide)

private theorem x64_vkst_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.text.size < 2 ^ 64)
    (hent : brepVkStImg.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.text.size ra)
    (hargs : x64Target.ArgsIn args s) (hstack : x64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m → brepVKernelSsiTraceUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVkStImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  have hL := brepVkStImg.loaded baseAddr hfit
  have hnoRel := brepVkSt_noBareRelLabel baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelSsiTraceUnit brepVkStX64Cert
    brepVKernelSsiTraceMod_checkAcyclic rfl (brepVkStImg.hostOf baseAddr) hL.1
    ((x64LoadedOk XedKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepVkStX64Cert.bound fn
  let rsp := s.regs.get64 .rsp
  let P_lo : Mem 64 → Prop := region (rsp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVkStX64Cert.bound_le_max fn
  obtain ⟨m, hm, hmEqMax⟩ := sep_extract_eq hmemSep
  obtain ⟨mf, mR, hu1, hd1, hmf, hmR⟩ := sep_iff.mp hmEqMax
  obtain ⟨ma, ms, hu2, hd2, hma, hms⟩ := sep_iff.mp hmf
  have hsplit : (P_lo ⋆ x64BenchAbi.entryFrame s ra b) ms :=
    sep_cast (sep_mono (fun _ hr => region_split_bound rsp hble (by decide) hr) hms)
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
  have hevHost := abi_of_returns x64BenchAbi (brepVkStImg.hostOf baseAddr) hfnSpec
    (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : x64BenchAbi.T.mach.labelAddr (brepVkStImg.hostOf baseAddr) fn =
      baseAddr + Int64.ofNat off :=
    ((x64LoadedOk XedKrakenDecodeRel).entry_label_eq hL.2 hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually (x64Target.mach.step (brepVkStImg.hostOf baseAddr))
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ :=
    eventually_weaken _ _ _ _
      (fun st ⟨hpc, hcal, hsp, ⟨r, ⟨⟩⟩, m', hq, hrets, hmem'⟩ => by
        have hr : st.data.regs.get64 .rax = r := x64BenchAbi.retGpr_eq_of_retsIn hrets
        have hQ : ∀ m1, Eq m' m1 → Q (st.data.regs.get64 .rax, ()) m1 := fun _ heq =>
          hr.symm ▸ heq ▸ hq
        have hExitMerge : (P_lo ⋆ x64BenchAbi.exitFrame s b) = x64BenchAbi.exitFrame s 4096 := by
          have hsp' := region_split (a := rsp - BitVec.ofNat 64 4096)
            (n1 := 4096 - b) (n2 := b + 8) (by omega)
          rw [bv64_sub_add_sub rsp hble, show (4096 - b) + (b + 8) = 4096 + 8 by omega] at hsp'
          exact hsp'.symm
        have hmem1 : ((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
            x64BenchAbi.exitFrame s b ⋆ (P_lo ⋆ R)) st.data.dmem :=
          sep_mono (fun _ hL => sep_mono hQ hL) hmem'
        have hmem2 : ((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
            x64BenchAbi.exitFrame s 4096 ⋆ R) st.data.dmem := by
          have heq : (((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
              x64BenchAbi.exitFrame s b) ⋆ (P_lo ⋆ R)) =
              (((fun m1 => Q (st.data.regs.get64 .rax, ()) m1) ⋆
              x64BenchAbi.exitFrame s 4096) ⋆ R) := by
            rw [sep_assoc _ (x64BenchAbi.exitFrame s b) (P_lo ⋆ R),
              ← sep_assoc (x64BenchAbi.exitFrame s b) P_lo R,
              sep_comm (x64BenchAbi.exitFrame s b) P_lo, hExitMerge,
              ← sep_assoc _ (x64BenchAbi.exitFrame s 4096) R]
          exact sep_cast hmem1 heq
        exact ⟨hpc, hcal, hsp, hmem2⟩)
      hevHost
  exact x64VkStByteSemBridge.eventually_byte_of_eventually_host trivial hL.2
    brepVkStImg_ok.size_lt hnoRel hra (fun _ h => h.1) hevHost'

private theorem x64_vkst_exists_init_4096 (payload : List UInt8)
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

private theorem x64_vkst_sep_replace {P1 P2 A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P1 ⋆ A ⋆ B) m) (hImpl : ∀ mx, P1 mx → P2 mx) : (P2 ⋆ A ⋆ B) m := by
  obtain ⟨m12, mB, hu1, hd1, h12, hmB⟩ := sep_iff.mp h
  obtain ⟨m1, mA, hu2, hd2, hm1, hmA⟩ := sep_iff.mp h12
  exact sep_iff.mpr ⟨m12, mB, hu1, hd1, sep_iff.mpr ⟨m1, mA, hu2, hd2, hImpl m1 hm1, hmA⟩, hmB⟩

private theorem x64_vkst_sep_extract {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B) m) : ∃ mx, P mx := by
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp h
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp h12
  exact ⟨m1, hm1⟩

private theorem x64_vkst_nativeSpec_weaken {fn : Sym} {l : List NativeArg}
    {args : Tup Val (nativeSig l)} {m : Mem 64} {Q Q' : Post [i64]} {X : XPost}
    (h : brepVKernelSsiTraceUnit.nativeSpec fn l args m Q X)
    (himp : ∀ r m', Q r m' → Q' r m') :
    brepVKernelSsiTraceUnit.nativeSpec fn l args m Q' X := by
  obtain ⟨body, hmem, hwp⟩ := h
  exact ⟨body, hmem, wp_mono himp (fun _ _ _ _ hx => hx) _ _ hwp⟩

/-! ## 2. Closed Host-Free SysV x86-64 `ByteSteps` Total Correctness (All 6 Exports) -/

public section

/-- 1. Closed x86-64 `ByteSteps` total correctness & exact `CReal³` value/gradient soundness
for `brep_vkst_eval_surf_grad_q` across ALL 5 analytic surfaces! -/
theorem vkst_x64_eval_surf_grad_q_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSurf pPt pOut : BitVec 64} {surf : VkabSurfModel} {pt : VkstRatPt3Model}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.text.size < 2 ^ 64)
    (hent : brepVkStImg.entry? "brep_vkst_eval_surf_grad_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = pSurf) (ha1 : s.regs.get64 .rsi = pPt)
    (ha2 : s.regs.get64 .rdx = pOut) (hstack : x64BenchAbi.stackPre s ra)
    (hNe : pSurf ≠ 0#64 ∧ pPt ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R_ro mR) (hSRo : VkstSurfRoAt pSurf surf mR) (hPtRo : VkstRatPt3RoAt pPt pt mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 12 ⋆ Eq mR) ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let out := vkstEvalSurfGradOut surf pt
    let pR := vkstRatPt3Real pt
    ∃ st', ByteSteps brepVkStImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ x64BenchAbi.calleeSavedOk s st'.data ∧ x64BenchAbi.spRestored s st'.data ∧
      (VkstSurfEvalQValid surf pt →
        st'.data.regs.get64 .rax = 1#64 ∧
        (st'.data.dmem =⋆
          (VkstSurfGradOutAt pOut out ⋆ R_ro) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        CReal.ofRat (vkabI128Val out.val : Rat) =
          CReal.ofRat ((out.qScale : Int) : Rat) * vkabSurfEvalReal surf pR ∧
        CReal.ofRat (vkabI128Val out.gx : Rat) =
          CReal.ofRat ((out.gScale : Int) : Rat) * (vkstSurfGradReal surf pR).1 ∧
        CReal.ofRat (vkabI128Val out.gy : Rat) =
          CReal.ofRat ((out.gScale : Int) : Rat) * (vkstSurfGradReal surf pR).2.1 ∧
        CReal.ofRat (vkabI128Val out.gz : Rat) =
          CReal.ofRat ((out.gScale : Int) : Rat) * (vkstSurfGradReal surf pR).2.2) ∧
      (¬ VkstSurfEvalQValid surf pt →
        st'.data.regs.get64 .rax = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 12 ⋆ Eq mR) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_eval_surf_grad_q", nativeSig vkstEvalSurfGradQNativeArgs, [i64],
      brep_vkst_eval_surf_grad_q.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_eval_surf_grad_q ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (Q := fun rets m' =>
      (VkstSurfEvalQValid surf pt →
        rets.1 = 1#64 ∧ (VkstSurfGradOutAt pOut (vkstEvalSurfGradOut surf pt) ⋆ R_ro) m') ∧
      (¬ VkstSurfEvalQValid surf pt →
        rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ (VkstWord64Slots pOut 12 ⋆ Eq mR) m'))
    (fun _ hm => x64_vkst_nativeSpec_weaken
      (vkstEvalSurfGradQ_nativeSpec hNe hRmR hSRo hPtRo hm)
      (fun _ _ h => ⟨h.1, fun hN => ⟨(h.2 hN).1, (h.2 hN).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · have hM := vkst_eval_surf_grad_q_exact hV
    exact ⟨(hQ.1 hV).1, x64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2),
      hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1⟩
  · exact ⟨(hQ.2 hN).1, x64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

private theorem x64_vkst_argsIn_4 {s : _root_.MachineData} {a0 a1 a2 a3 : BitVec 64}
    (h0 : s.regs.get64 .rdi = a0) (h1 : s.regs.get64 .rsi = a1)
    (h2 : s.regs.get64 .rdx = a2) (h3 : s.regs.get64 .rcx = a3) :
    x64Target.ArgsIn (as := [i64, i64, i64, i64]) (a0, a1, a2, a3, ()) s :=
  ⟨_, rfl, .cons ⟨by decide, by simpa using h0⟩
    (.cons ⟨by decide, by simpa using h1⟩
      (.cons ⟨by decide, by simpa using h2⟩
        (.cons ⟨by decide, by simpa using h3⟩ .nil)))⟩

/-- 2. Closed x86-64 `ByteSteps` total correctness & exact `CReal³` orthogonality/singularity
soundness for `brep_vkst_ssi_tangent_q`! -/
theorem vkst_x64_ssi_tangent_q_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pPt pOut : BitVec 64} {sa sb : VkabSurfModel} {pt : VkstRatPt3Model}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.text.size < 2 ^ 64)
    (hent : brepVkStImg.entry? "brep_vkst_ssi_tangent_q" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = pSa) (ha1 : s.regs.get64 .rsi = pSb)
    (ha2 : s.regs.get64 .rdx = pPt) (ha3 : s.regs.get64 .rcx = pOut)
    (hstack : x64BenchAbi.stackPre s ra)
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pPt ≠ 0#64 ∧ pOut ≠ 0#64)
    (hOutNw : pOut.toNat + 304 < 2 ^ 64)
    (hRmR : R_ro mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hPtRo : VkstRatPt3RoAt pPt pt mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 38 ⋆ Eq mR) ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, res) := vkstSsiTangentEval sa sb pt
    let pR := vkstRatPt3Real pt
    let gAR := vkstSurfGradReal sa pR
    let gBR := vkstSurfGradReal sb pR
    let tR : Pt3 := (CReal.ofRat (res.tx : Rat), CReal.ofRat (res.ty : Rat),
      CReal.ofRat (res.tz : Rat))
    ∃ st', ByteSteps brepVkStImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ x64BenchAbi.calleeSavedOk s st'.data ∧ x64BenchAbi.spRestored s st'.data ∧
      (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt →
        st'.data.regs.get64 .rax = BitVec.ofNat 64 rc ∧
        (rc = vkstOk →
          (st'.data.dmem =⋆
            (VkstTangentOutAt pOut res ⋆ R_ro) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
          (res.status = vkstTanTransverse →
            tR ≠ (0, 0, 0) ∧ vkstDot3Real tR gAR = 0 ∧ vkstDot3Real tR gBR = 0 ∧
            0 < vkstNormSq3Real gAR * vkstNormSq3Real gBR -
                vkstDot3Real gAR gBR * vkstDot3Real gAR gBR) ∧
          (res.status = vkstTanSingular → vkstCross3Real gAR gBR = (0, 0, 0))) ∧
        (rc ≠ vkstOk →
          (st'.data.dmem =⋆
            (VkstWord64Slots pOut 38 ⋆ R_ro) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c))) ∧
      (¬ (VkstSurfEvalQValid sa pt ∧ VkstSurfEvalQValid sb pt) →
        st'.data.regs.get64 .rax = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 38 ⋆ R_ro) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_ssi_tangent_q", nativeSig vkstSsiTangentQNativeArgs, [i64],
      brep_vkst_ssi_tangent_q.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_ssi_tangent_q ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64_vkst_argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => vkstSsiTangentQ_nativeSpec hNe hOutNw hRmR hSaRo hSbRo hPtRo hm)
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · refine ⟨(hQ.1 hV).1, fun hOk => ?_, fun hNeOk =>
      x64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.2 hNeOk)⟩
    have hM := vkst_ssi_tangent_ortho_and_sing hV.1 hV.2
      (out := (vkstSsiTangentEval sa sb pt).2) (Prod.ext hOk rfl)
    exact ⟨x64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.1 hOk),
      fun hTr => let t := hM.2.2.2.1 hTr; ⟨t.1, hM.2.1, hM.2.2.1, t.2⟩,
      fun hSg => hM.2.2.2.2 hSg⟩
  · exact ⟨(hQ.2 hN).1, x64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

/-- 3. Closed x86-64 `ByteSteps` total correctness & certified `CReal³` residual soundness
for `brep_vkst_newton_project_step`! -/
theorem vkst_x64_newton_project_step_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pP0 pCfg pOut : BitVec 64} {sa sb : VkabSurfModel}
    {p0 : VkstRatPt3Model} {cfg : VkstNewtonCfgModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.text.size < 2 ^ 64)
    (hent : brepVkStImg.entry? "brep_vkst_newton_project_step" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = pSa) (ha1 : s.regs.get64 .rsi = pSb)
    (ha2 : s.regs.get64 .rdx = pP0) (ha3 : s.regs.get64 .rcx = pCfg)
    (ha4 : s.regs.get64 .r8 = pOut) (hstack : x64BenchAbi.stackPre s ra)
    (hNe : pSa ≠ 0#64 ∧ pSb ≠ 0#64 ∧ pP0 ≠ 0#64 ∧ pCfg ≠ 0#64 ∧ pOut ≠ 0#64)
    (hOutNw : pOut.toNat + 368 < 2 ^ 64)
    (hRmR : R_ro mR) (hSaRo : VkstSurfRoAt pSa sa mR) (hSbRo : VkstSurfRoAt pSb sb mR)
    (hP0Ro : VkstRatPt3RoAt pP0 p0 mR) (hCfgRo : VkstNewtonCfgRoAt pCfg cfg mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 46 ⋆ Eq mR) ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
    ∃ st', ByteSteps brepVkStImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ x64BenchAbi.calleeSavedOk s st'.data ∧ x64BenchAbi.spRestored s st'.data ∧
      (VkstNewtonCfgValid sa sb cfg →
        st'.data.regs.get64 .rax = BitVec.ofNat 64 rc ∧
        (rc = vkstOk →
          (st'.data.dmem =⋆
            (VkstNewtonOutAt pOut res ⋆ R_ro) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
          res.certified = 1 ∧ res.pOut.q = cfg.qOut ∧
          let tolA : CReal := CReal.ofRat (cfg.tolANum : Rat) / CReal.ofRat (cfg.tolADen : Rat)
          let tolB : CReal := CReal.ofRat (cfg.tolBNum : Rat) / CReal.ofRat (cfg.tolBDen : Rat)
          (-tolA ≤ vkabSurfEvalReal sa (vkstRatPt3Real res.pOut) ∧
            vkabSurfEvalReal sa (vkstRatPt3Real res.pOut) ≤ tolA) ∧
          (-tolB ≤ vkabSurfEvalReal sb (vkstRatPt3Real res.pOut) ∧
            vkabSurfEvalReal sb (vkstRatPt3Real res.pOut) ≤ tolB)) ∧
        (rc ≠ vkstOk →
          (st'.data.dmem =⋆
            (VkstWord64Slots pOut 46 ⋆ R_ro) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c))) ∧
      (¬ VkstNewtonCfgValid sa sb cfg →
        st'.data.regs.get64 .rax = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 46 ⋆ Eq mR) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_newton_project_step", nativeSig vkstNewtonProjectStepNativeArgs,
      [i64], brep_vkst_newton_project_step.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_newton_project_step ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      (VkstNewtonCfgValid sa sb cfg →
        let (rc, res) := vkstNewtonProjectEval sa sb p0 cfg
        rets.1 = BitVec.ofNat 64 rc ∧
        (rc = vkstOk → (VkstNewtonOutAt pOut res ⋆ R_ro) m') ∧
        (rc ≠ vkstOk → (VkstWord64Slots pOut 46 ⋆ R_ro) m')) ∧
      (¬ VkstNewtonCfgValid sa sb cfg →
        rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ (VkstWord64Slots pOut 46 ⋆ Eq mR) m'))
    (fun _ hm => x64_vkst_nativeSpec_weaken
      (vkstNewtonProjectStep_nativeSpec hNe hOutNw hRmR hSaRo hSbRo hP0Ro hCfgRo hm)
      (fun _ _ h => ⟨h.1, fun hN => ⟨(h.2 hN).1, (h.2 hN).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · refine ⟨(hQ.1 hV).1, fun hOk => ?_, fun hNeOk =>
      x64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.2 hNeOk)⟩
    have hM := vkst_newton_project_certified hV (p0 := p0)
      (out := (vkstNewtonProjectEval sa sb p0 cfg).2) (Prod.ext hOk rfl)
    exact ⟨x64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2.1 hOk),
      hM.1, hM.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2⟩
  · exact ⟨(hQ.2 hN).1, x64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

/-- 4. Closed x86-64 `ByteSteps` total correctness & certified `CReal³` SSI chain soundness
for `brep_vkst_march_ssi_segment`! -/
theorem vkst_x64_march_ssi_segment_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pCfg pPts pInfo : BitVec 64} {sa sb : VkabSurfModel} {cfg : VkstMarchCfgModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.text.size < 2 ^ 64)
    (hent : brepVkStImg.entry? "brep_vkst_march_ssi_segment" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = pSa) (ha1 : s.regs.get64 .rsi = pSb)
    (ha2 : s.regs.get64 .rdx = pCfg) (ha3 : s.regs.get64 .rcx = pPts)
    (ha4 : s.regs.get64 .r8 = pInfo) (hstack : x64BenchAbi.stackPre s ra)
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
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
    ∃ st', ByteSteps brepVkStImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ x64BenchAbi.calleeSavedOk s st'.data ∧ x64BenchAbi.spRestored s st'.data ∧
      st'.data.regs.get64 .rax = BitVec.ofNat 64 rc ∧
      (st'.data.dmem =⋆
        (VkstRatPt3ArrayAt pPts pts ⋆
         VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
         VkstMarchOutAt pInfo info ⋆ R_ro) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
      info.nPts = pts.length ∧ VkstMarchChainProp sa sb cfg pts := by
  have hmemFn : (⟨"brep_vkst_march_ssi_segment", nativeSig vkstMarchSsiSegmentNativeArgs, [i64],
      brep_vkst_march_ssi_segment.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_march_ssi_segment ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      let (rc, pts, info) := vkstMarchSsiEval sa sb cfg
      rets.1 = BitVec.ofNat 64 rc ∧
      (VkstRatPt3ArrayAt pPts pts ⋆
       VkstRatPt3Slots (pPts + BitVec.ofNat 64 (32 * pts.length)) (cfg.outCap - pts.length) ⋆
       VkstMarchOutAt pInfo info ⋆ R_ro) m')
    (fun _ hm => x64_vkst_nativeSpec_weaken
      (vkstMarchSsiSegment_nativeSpec hNe hInfoNw hPtsNw hCfgNw hRmR hSaRo hSbRo hCfgRo hm)
      (fun _ _ h => h.2.2.2 hCapPos hCfgV hStartOk))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  have hM := vkst_march_ssi_chain_certified hCfgV hStartOk rfl
  exact ⟨st', hsteps, hpc, hcal, hsp, hQ.1,
    x64_vkst_sep_replace hMem' (fun _ h => h.2), hM.1, hM.2.1⟩

/-- 5. Closed x86-64 `ByteSteps` total correctness & strict-ascending split soundness
for `brep_vkst_detect_branch_and_split`! -/
theorem vkst_x64_detect_branch_and_split_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pSa pSb pInp pSplits pInfo ptsPtr plPtr : BitVec 64}
    {sa sb : VkabSurfModel} {nPts nPlanes outCap pad : Nat}
    {pts : List VkstRatPt3Model} {planes : List VkstPlaneModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.text.size < 2 ^ 64)
    (hent : brepVkStImg.entry? "brep_vkst_detect_branch_and_split" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = pSa) (ha1 : s.regs.get64 .rsi = pSb)
    (ha2 : s.regs.get64 .rdx = pInp) (ha3 : s.regs.get64 .rcx = pSplits)
    (ha4 : s.regs.get64 .r8 = pInfo) (hstack : x64BenchAbi.stackPre s ra)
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
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
    ∃ st', ByteSteps brepVkStImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ x64BenchAbi.calleeSavedOk s st'.data ∧ x64BenchAbi.spRestored s st'.data ∧
      st'.data.regs.get64 .rax = BitVec.ofNat 64 rc ∧
      (rc = vkstOk →
        (st'.data.dmem =⋆
          (VkstSplitEvtArrayAt pSplits evts ⋆
           VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length)) (outCap - evts.length) ⋆
           VkstSplitOutAt pInfo evts.length ⋆ R_ro) ⋆
          x64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
        (∀ i j, (hi : i < evts.length) → (hj : j < evts.length) → i < j →
          evts[i].sampleIdx < evts[j].sampleIdx)) ∧
      (rc ≠ vkstOk →
        (st'.data.dmem =⋆
          (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R_ro) ⋆
          x64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_detect_branch_and_split",
      nativeSig vkstDetectBranchAndSplitNativeArgs, [i64],
      brep_vkst_detect_branch_and_split.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_detect_branch_and_split ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (Q := fun rets m' =>
      let (rc, evts) := vkstDetectSplitEval sa sb pts planes outCap
      rets.1 = BitVec.ofNat 64 rc ∧
      (rc = vkstOk →
        (VkstSplitEvtArrayAt pSplits evts ⋆
         VkstSplitEvtSlots (pSplits + BitVec.ofNat 64 (32 * evts.length)) (outCap - evts.length) ⋆
         VkstSplitOutAt pInfo evts.length ⋆ R_ro) m') ∧
      (rc ≠ vkstOk → (VkstSplitEvtSlots pSplits outCap ⋆ VkstWord64Slots pInfo 40 ⋆ R_ro) m'))
    (fun _ hm => x64_vkst_nativeSpec_weaken
      (vkstDetectBranchAndSplit_nativeSpec hNe hInfoNw hRmR hSaRo hSbRo hInpRo hPtsArr hPlArr
        hPlZero hm)
      (fun _ _ h => h.2 hValid))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  have hM := vkst_detect_split_strict_asc (sa := sa) (sb := sb) (pts := pts)
    (planes := planes) (outCap := outCap) hValid.2.2.2.2.2.2.2.2 rfl
  exact ⟨st', hsteps, hpc, hcal, hsp, hQ.1,
    fun hOk => ⟨x64_vkst_sep_replace hMem' (fun _ h => h.2.1 hOk), hM.1⟩,
    fun hNeOk => x64_vkst_sep_replace hMem' (fun _ h => h.2.2 hNeOk)⟩

/-- 6. Closed x86-64 `ByteSteps` total correctness & exact `CReal³` Hermite-to-Bezier soundness
for `brep_vkst_fit_hermite_bezier_seg`! -/
theorem vkst_x64_fit_hermite_bezier_seg_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {pInp pOut : BitVec 64} {inp : VkstHermiteInModel}
    {R_ro R_c : Mem 64 → Prop} {mR : Mem 64}
    (hfit : baseAddr.toUInt64.toNat + brepVkStImg.text.size < 2 ^ 64)
    (hent : brepVkStImg.entry? "brep_vkst_fit_hermite_bezier_seg" = some off)
    (hra : RaOutsideImage baseAddr brepVkStImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = pInp) (ha1 : s.regs.get64 .rsi = pOut)
    (hstack : x64BenchAbi.stackPre s ra)
    (hNe : pInp ≠ 0#64 ∧ pOut ≠ 0#64)
    (hRmR : R_ro mR) (hInpRo : VkstHermiteInRoAt pInp inp mR)
    (hmem : s.dmem =⋆
      (VkstWord64Slots pOut 20 ⋆ Eq mR) ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R_c) :
    let b := vkstFitHermiteBezier inp
    let cR : CReal := CReal.ofRat (inp.cNum : Rat) / CReal.ofRat (inp.cDen : Rat)
    ∃ st', ByteSteps brepVkStImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ x64BenchAbi.calleeSavedOk s st'.data ∧ x64BenchAbi.spRestored s st'.data ∧
      (VkstHermiteInValid inp →
        st'.data.regs.get64 .rax = 1#64 ∧
        (st'.data.dmem =⋆
          (VkstBezierOutAt pOut b ⋆ R_ro) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c) ∧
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
        st'.data.regs.get64 .rax = BitVec.ofNat 64 vkstErrDegenerate ∧
        (st'.data.dmem =⋆
          (VkstWord64Slots pOut 20 ⋆ Eq mR) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_c)) := by
  have hmemFn : (⟨"brep_vkst_fit_hermite_bezier_seg",
      nativeSig vkstFitHermiteBezierSegNativeArgs, [i64],
      brep_vkst_fit_hermite_bezier_seg.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_fit_hermite_bezier_seg ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (Q := fun rets m' =>
      (VkstHermiteInValid inp →
        rets.1 = 1#64 ∧ (VkstBezierOutAt pOut (vkstFitHermiteBezier inp) ⋆ R_ro) m') ∧
      (¬ VkstHermiteInValid inp →
        rets.1 = BitVec.ofNat 64 vkstErrDegenerate ∧ (VkstWord64Slots pOut 20 ⋆ Eq mR) m'))
    (fun _ hm => x64_vkst_nativeSpec_weaken
      (vkstFitHermiteBezierSeg_nativeSpec hNe hRmR hInpRo hm)
      (fun _ _ h => ⟨h.1, fun hN => ⟨(h.2 hN).1, (h.2 hN).2 ▸ hm⟩⟩))
  obtain ⟨st', hsteps, hpc, hcal, hsp, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  refine ⟨st', hsteps, hpc, hcal, hsp, fun hV => ?_, fun hN => ?_⟩
  · have hM := vkst_hermite_bezier_endpoints_and_tangents hV
    exact ⟨(hQ.1 hV).1, x64_vkst_sep_replace hMem' (fun _ h => (h.1 hV).2),
      hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  · exact ⟨(hQ.2 hN).1, x64_vkst_sep_replace hMem' (fun _ h => (h.2 hN).2)⟩

/-! ## 3. Concrete `rax = 1#64` Non-Vacuity x86-64 `ByteSteps` Witnesses -/

/-- 7. Concrete `rax = 1#64` Plane∩Cylinder ellipse tangent witness on live x86-64 `brepVkStImg`. -/
theorem vkst_x64_ellipse_tangent_witness :
    let res := (vkstSsiTangentEval witVkstTiltPlane witVkstCylZ5 witVkstEllPt).2
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState) (R_w : Mem 64 → Prop),
      brepVkStImg.entry? "brep_vkst_ssi_tangent_q" = some off ∧
      off < brepVkStImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkStImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      (st'.data.dmem =⋆
        (VkstTangentOutAt (0x20010#64 + 288#64) res ⋆ fun _ => True) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_w) ∧
      res.status = vkstTanTransverse ∧
      res.tx = 0 ∧ res.ty = 40 ∧ res.tz = -30 ∧ vkabI128Val res.normSq = 2500 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkStImg_ok.entry_ok "brep_vkst_ssi_tangent_q" (by decide)
  have hfit := x64_vkst_fit0 brepVkStImg_ok.size_lt
  have hra := x64_vkst_ra_outside brepVkStImg.text.size
  have hplen : witVkstEllipseTangentPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkstEllipseTangentPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, _, _, hm4096⟩ :=
    x64_vkst_exists_init_4096 witVkstEllipseTangentPayload hplen
      0x20010#64 (0x20010#64 + 128#64) (0x20010#64 + 256#64) (0x20010#64 + 288#64) 0#64 0#64
  have hmemFn : (⟨"brep_vkst_ssi_tangent_q", nativeSig vkstSsiTangentQNativeArgs, [i64],
      brep_vkst_ssi_tangent_q.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_ssi_tangent_q ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64_vkst_argsIn_4 ha0 ha1 ha2 ha3) hstack hm4096
    (fun _ hm => hm ▸ witVkstEllipseTangent_nativeSpec_ok 0x20010#64 (by decide) (by decide))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  exact ⟨off, s, st', R', hent, hoff, hstack, hsteps, hpc, hQ.1,
    x64_vkst_sep_replace hMem' (fun _ h => h.2.1),
    hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2⟩

/-- 8. Concrete `rax = 1#64` Steinmetz `CylX10 ∩ CylZ10` 4-step SSI march witness on x86-64. -/
theorem vkst_x64_steinmetz_march_witness :
    let (_, pts, info) := vkstMarchSsiEval witVkstCylX10 witVkstCylZ10 witVkstSteinmetzCfg
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState) (R_w : Mem 64 → Prop),
      brepVkStImg.entry? "brep_vkst_march_ssi_segment" = some off ∧
      off < brepVkStImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkStImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      (st'.data.dmem =⋆
        (VkstRatPt3ArrayAt (0x20010#64 + 432#64) pts ⋆
         VkstRatPt3Slots (0x20010#64 + 432#64 + BitVec.ofNat 64 (32 * pts.length))
           (8 - pts.length) ⋆
         VkstMarchOutAt (0x20010#64 + 688#64) info ⋆ fun _ => True) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_w) ∧
      pts.length = 5 ∧ info.nPts = 5 ∧ info.stopReason = vkstStopMaxSteps := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkStImg_ok.entry_ok "brep_vkst_march_ssi_segment" (by decide)
  have hfit := x64_vkst_fit0 brepVkStImg_ok.size_lt
  have hra := x64_vkst_ra_outside brepVkStImg.text.size
  have hplen : witVkstSteinmetzMarchPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkstSteinmetzMarchPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, ha4, _, hm4096⟩ :=
    x64_vkst_exists_init_4096 witVkstSteinmetzMarchPayload hplen
      0x20010#64 (0x20010#64 + 128#64) (0x20010#64 + 256#64)
      (0x20010#64 + 432#64) (0x20010#64 + 688#64) 0#64
  have hmemFn : (⟨"brep_vkst_march_ssi_segment", nativeSig vkstMarchSsiSegmentNativeArgs, [i64],
      brep_vkst_march_ssi_segment.body⟩ : Fn) ∈ brepVKernelSsiTraceUnit.mod.fns := by
    change brep_vkst_march_ssi_segment ∈ brepVKernelSsiTraceMod.fns
    simp [brepVKernelSsiTraceMod, brepVKernelSsiTrace_fns]
  have hev := x64_vkst_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hm4096
    (fun _ hm => hm ▸ witVkstSteinmetzMarch_nativeSpec_ok 0x20010#64 (by decide) (by decide))
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, hQ⟩ := x64_vkst_sep_extract hMem'
  exact ⟨off, s, st', R', hent, hoff, hstack, hsteps, hpc, hQ.1,
    x64_vkst_sep_replace hMem' (fun _ h => h.2.1),
    hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2⟩

#assert_std3 vkst_x64_eval_surf_grad_q_total
#assert_std3 vkst_x64_ssi_tangent_q_total
#assert_std3 vkst_x64_newton_project_step_total
#assert_std3 vkst_x64_march_ssi_segment_total
#assert_std3 vkst_x64_detect_branch_and_split_total
#assert_std3 vkst_x64_fit_hermite_bezier_seg_total
#assert_std3 vkst_x64_ellipse_tangent_witness
#assert_std3 vkst_x64_steinmetz_march_witness

end

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelSsiTraceSoundness
