/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelHlr
public import LeanQbe.T.Examples.BRep.Proofs.VKernelHlrV2CallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free SysV x86-64 `ByteSteps` Total-Correctness Soundness for `VKernelHlr` v2
  (`Amd64/NativeBRepVKernelHlrV2Soundness.lean`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Intel XED `ByteSteps` theorems for BOTH
   new curved-HLR v2 exports of `brepVKernelHlrImg` — proving termination at `ra` with
   **`rax = 1#64`** (NEVER assumed!) + exact output bytes in `st'.data.dmem` + exact `CReal³`
   silhouette orthogonality & ray-quadric root soundness/completeness:
   * `vkHlrV2_x64_curved_silhouette_total`
   * `vkHlrV2_x64_ray_quadric_occlude_total`
2. Concrete `rax = 1#64` non-vacuity Intel XED `ByteSteps` execution witnesses on a curved Cylinder:
   * `vkHlrV2_x64_curved_silhouette_cyl_witness`
   * `vkHlrV2_x64_ray_quadric_occlude_cyl_witness`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelHlrV2Soundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelHlr
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelHlr

private theorem x64_vkhlr2_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev x64VkHlr2ByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem x64VkHlr2ByteSemBridge : ByteSemBridge x64VkHlr2ByteSemOps where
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => x64_vkhlr2_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

private theorem x64_vkhlr2_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelHlrUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (hfit : baseAddr.toUInt64.toNat + brepVKernelHlrImg.text.size < 2 ^ 64)
    (hent : brepVKernelHlrImg.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVKernelHlrImg.text.size ra)
    (hargs : x64Target.ArgsIn args s) (hstack : x64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepVKernelHlrUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVKernelHlrImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepVKernelHlrImg.loaded baseAddr hfit
  let host := brepVKernelHlrImg.hostOf baseAddr
  have hnoRel := brepVKernelHlr_noBareRelLabel baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelHlrUnit brepVKernelHlrX64Cert
    brepVKernelHlrMod_checkAcyclic rfl host hL.1
    ((x64LoadedOk XedKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepVKernelHlrX64Cert.bound fn
  let rsp := s.regs.get64 .rsp
  let P_lo : Mem 64 → Prop := region (rsp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVKernelHlrX64Cert.bound_le_max fn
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
  have hevHost := abi_of_returns x64BenchAbi host hfnSpec
    (hspec m hm) s ra (P_lo ⋆ R) hargs hstack hmEq
  have hlbl : x64BenchAbi.T.mach.labelAddr host fn = baseAddr + Int64.ofNat off :=
    ((x64LoadedOk XedKrakenDecodeRel).entry_label_eq hL.2 hent).1
  rw [hlbl] at hevHost
  have hevHost' : Eventually (x64Target.mach.step host)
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
  exact x64VkHlr2ByteSemBridge.eventually_byte_of_eventually_host trivial hL.2
    brepVKernelHlrImg_ok.size_lt hnoRel hra (fun st hp => hp.1) hevHost'

private theorem x64_vkhlr2_exists_init_4096 (payload : List UInt8)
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

/-! ## 1. Closed Host-Free SysV x86-64 `ByteSteps` Total-Correctness Theorems (Both V2 Exports) -/

public section

/-- **[V2 EXPORT 18 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination
with `rax = 1#64`, exact `VkHlrCurvedSilhOutAt` in memory, and `CReal³` silhouette orthogonality. -/
theorem vkHlrV2_x64_curved_silhouette_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {dPtr sPtr outPtr : BitVec 64} {d : VkHlrPt3Model} {sf : VkHlrSurfModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVKernelHlrImg.text.size < 2 ^ 64)
    (hent : brepVKernelHlrImg.entry? "brep_vkhlr_curved_silhouette" = some off)
    (hra : RaOutsideImage baseAddr brepVKernelHlrImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = dPtr) (ha1 : s.regs.get64 .rsi = sPtr)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hOk : VkHlrCurvedSilhOk d sf)
    (hRo : ∀ mR, R mR → VkHlrPt3RoAt dPtr d mR ∧ VkHlrSurfRoAt sPtr sf mR)
    (hmem : s.dmem =⋆ (VkHlrCurvedSilhOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVKernelHlrImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let out := vkHlrComputeCurvedSilh d sf
      (st'.data.dmem =⋆ (VkHlrCurvedSilhOutAt outPtr out ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (out.gx * d.x + out.gy * d.y + out.gz * d.z = 0 ∧
       out.gx * sf.wx + out.gy * sf.wy + out.gz * sf.wz = 0) := by
  have hmemFn : (⟨"brep_vkhlr_curved_silhouette", nativeSig vkHlrV2Args3, [i64],
      brep_vkhlr_curved_silhouette.body⟩ : Fn) ∈ brepVKernelHlrUnit.mod.fns := by
    change brep_vkhlr_curved_silhouette ∈ brepVKernelHlrMod.fns
    simp [brepVKernelHlrMod, brepVKernelHlr_fns]
  have hev := x64_vkhlr2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkHlrCurvedSilhouette_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hOrtho, _, _, _⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hOrtho⟩

/-- **[V2 EXPORT 19 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination
with `rax = 1#64`, exact `VkHlrRayOccOutAt` in memory, and exact `CReal` ray-quadric root
soundness & completeness. -/
theorem vkHlrV2_x64_ray_quadric_occlude_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {rPtr sPtr outPtr : BitVec 64} {r : VkHlrRayOccInModel} {sf : VkHlrSurfModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVKernelHlrImg.text.size < 2 ^ 64)
    (hent : brepVKernelHlrImg.entry? "brep_vkhlr_ray_quadric_occlude" = some off)
    (hra : RaOutsideImage baseAddr brepVKernelHlrImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = rPtr) (ha1 : s.regs.get64 .rsi = sPtr)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hOk : VkHlrRayOccOk r sf)
    (hRo : ∀ mR, R mR → VkHlrRayOccInRoAt rPtr r mR ∧ VkHlrSurfRoAt sPtr sf mR)
    (hmem : s.dmem =⋆ (VkHlrRayOccOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVKernelHlrImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let out := vkHlrComputeRayOcc r sf
      (st'.data.dmem =⋆ (VkHlrRayOccOutAt outPtr out ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (sf.kind ≤ vkHlrSurfSphere →
        (out.occluded = 1 ↔
          ∃ t : CReal, VkHlrRayParamInAdmissible r sf t ∧
            vkHlrSurfEvalReal sf (vkHlrRayAtReal r t) = 0)) := by
  have hmemFn : (⟨"brep_vkhlr_ray_quadric_occlude", nativeSig vkHlrV2Args3, [i64],
      brep_vkhlr_ray_quadric_occlude.body⟩ : Fn) ∈ brepVKernelHlrUnit.mod.fns := by
    change brep_vkhlr_ray_quadric_occlude ∈ brepVKernelHlrMod.fns
    simp [brepVKernelHlrMod, brepVKernelHlr_fns]
  have hev := x64_vkhlr2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkHlrRayQuadricOcclude_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hEx⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hEx⟩

/-- **Concrete `rax = 1#64` Non-Vacuity SysV x86-64 `ByteSteps` Witness (`curved_silhouette`):** -/
theorem vkHlrV2_x64_curved_silhouette_cyl_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVKernelHlrImg.entry? "brep_vkhlr_curved_silhouette" = some off ∧
      off < brepVKernelHlrImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVKernelHlrImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 := by
  obtain ⟨off, hent,
    hoff⟩ := brepVKernelHlrImg_ok.entry_ok "brep_vkhlr_curved_silhouette" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVKernelHlrImg.text.size < 2 ^ 64 := by
    have hsz := brepVKernelHlrImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVKernelHlrImg.text.size 0x1234 := Or.inl (by decide)
  have hplen : witVk2SilhPayload.length ≤ maxNativeArenaBytes := by
    rw [witVk2SilhPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    x64_vkhlr2_exists_init_4096 witVk2SilhPayload hplen
      0x20010#64 (0x20010#64 + 32#64) (0x20010#64 + 160#64) 0#64 0#64 0#64
  have hSp := witVk2SilhPayload_split 0x20010#64
  have hmem' : s.dmem =⋆
      (VkHlrCurvedSilhOutSlot (0x20010#64 + 160#64) ⋆
        Eq ((witVk2ViewBytes ++ witVk2CylBytes).At 0x20010#64)) ⋆
      x64BenchAbi.entryFrame s (0x1234 : Int64) 4096 ⋆ R' :=
    sep_mono (fun _ hL => sep_mono (fun _ he => he ▸ hSp.1) hL) hm4096
  obtain ⟨st', hsteps, hpc, hRc1, _, _⟩ :=
    vkHlrV2_x64_curved_silhouette_total hfit hent hra ha0 ha1 ha2 hstack witVk2SilhOk hSp.2 hmem'
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1⟩

/-- **Concrete `rax = 1#64` Non-Vacuity SysV x86-64 `ByteSteps` Witness (`ray_quadric_occlude`):**
-/
theorem vkHlrV2_x64_ray_quadric_occlude_cyl_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVKernelHlrImg.entry? "brep_vkhlr_ray_quadric_occlude" = some off ∧
      off < brepVKernelHlrImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVKernelHlrImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      ∃ t : CReal, VkHlrRayParamInAdmissible witVk2Ray witVk2Cyl t ∧
        vkHlrSurfEvalReal witVk2Cyl (vkHlrRayAtReal witVk2Ray t) = 0 := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVKernelHlrImg_ok.entry_ok "brep_vkhlr_ray_quadric_occlude" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVKernelHlrImg.text.size < 2 ^ 64 := by
    have hsz := brepVKernelHlrImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVKernelHlrImg.text.size 0x1234 := Or.inl (by decide)
  have hplen : witVk2RayPayload.length ≤ maxNativeArenaBytes := by
    rw [witVk2RayPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    x64_vkhlr2_exists_init_4096 witVk2RayPayload hplen
      0x20010#64 (0x20010#64 + 96#64) (0x20010#64 + 224#64) 0#64 0#64 0#64
  have hSp := witVk2RayPayload_split 0x20010#64
  have hmem' : s.dmem =⋆
      (VkHlrRayOccOutSlot (0x20010#64 + 224#64) ⋆
        Eq ((witVk2RayBytes ++ witVk2CylBytes).At 0x20010#64)) ⋆
      x64BenchAbi.entryFrame s (0x1234 : Int64) 4096 ⋆ R' :=
    sep_mono (fun _ hL => sep_mono (fun _ he => he ▸ hSp.1) hL) hm4096
  obtain ⟨st', hsteps, hpc, hRc1, _, hEx⟩ :=
    vkHlrV2_x64_ray_quadric_occlude_total hfit hent hra ha0 ha1 ha2 hstack witVk2RayOk hSp.2 hmem'
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, (hEx (by decide)).mp witVk2Ray_hits⟩

#assert_std3 vkHlrV2_x64_curved_silhouette_total
#assert_std3 vkHlrV2_x64_ray_quadric_occlude_total
#assert_std3 vkHlrV2_x64_curved_silhouette_cyl_witness
#assert_std3 vkHlrV2_x64_ray_quadric_occlude_cyl_witness

end

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelHlrV2Soundness
