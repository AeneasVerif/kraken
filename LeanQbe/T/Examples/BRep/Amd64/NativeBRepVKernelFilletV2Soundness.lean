/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFillet
public import LeanQbe.T.Examples.BRep.Proofs.VKernelFilletV2CallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free SysV x86-64 `ByteSteps` Total-Correctness Soundness for Track B V2
  (`Amd64/NativeBRepVKernelFilletV2Soundness.lean`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Intel XED `ByteSteps` theorems for ALL `5`
   new Track B V2 exports of `brepVkFilletImg` — proving termination at `ra` with **`rax = 1#64`**
   (NEVER assumed as a hypothesis!) + exact output bytes in `st'.data.dmem` + exact `CReal³`
   incidence / `G^1` tangency directly from valid inputs & sufficient caller buffers:
   * `vkFilletV2_x64_chamfer_dihedral_total`
   * `vkFilletV2_x64_countersink_total`
   * `vkFilletV2_x64_dihedral_cyl_total`
   * `vkFilletV2_x64_plane_cyl_torus_total`
   * `vkFilletV2_x64_corner_sphere_general_total`
2. Two concrete `rax = 1#64` non-vacuous Intel XED `ByteSteps` execution witnesses:
   * `vkFilletV2_x64_countersink_witness` (tilted 3D circular-hole conical countersink!)
   * `vkFilletV2_x64_torus_witness` (tilted 3D outer-boss toroidal rolling-ball fillet!)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFilletV2Soundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.VKernelFillet
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFillet

private theorem x64_vkf2_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev x64Vkf2ByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem x64Vkf2ByteSemBridge : ByteSemBridge x64Vkf2ByteSemOps where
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => x64_vkf2_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

private theorem x64_vkf2_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (hfit : baseAddr.toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64)
    (hent : brepVkFilletImg.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepVkFilletImg.text.size ra)
    (hargs : x64Target.ArgsIn args s) (hstack : x64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepVKernelFilletUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepVkFilletImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepVkFilletImg.loaded baseAddr hfit
  let host := brepVkFilletImg.hostOf baseAddr
  have hnoRel := brepVkFillet_noBareRelLabel baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepVKernelFilletUnit brepVkFilletX64Cert
    brepVKernelFilletMod_checkAcyclic rfl host hL.1
    ((x64LoadedOk XedKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepVkFilletX64Cert.bound fn
  let rsp := s.regs.get64 .rsp
  let P_lo : Mem 64 → Prop := region (rsp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepVkFilletX64Cert.bound_le_max fn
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
  exact x64Vkf2ByteSemBridge.eventually_byte_of_eventually_host trivial hL.2
    brepVkFilletImg_ok.size_lt hnoRel hra (fun st hp => hp.1) hevHost'

private theorem x64_vkf2_exists_init_4096 (payload : List UInt8)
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

/-! ## 1. Closed Host-Free SysV x86-64 `ByteSteps` Total Correctness (All `5` V2 Exports) -/

public section

/-- **[V2 EXPORT 13 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination
with `rax = 1#64`, exact bevel plane + trim lines in memory, and exact `CReal³` incidence &
positive clearance! -/
theorem vkFilletV2_x64_chamfer_dihedral_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr outPtr : BitVec 64} {inp : VkFilletDihedralChamferInModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64)
    (hent : brepVkFilletImg.entry? "brep_vkfillet_chamfer_dihedral_plane" = some off)
    (hra : RaOutsideImage baseAddr brepVkFilletImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = inPtr) (ha1 : s.regs.get64 .rsi = outPtr)
    (hstack : x64BenchAbi.stackPre s ra) (hOk : VkFilletDihedralChamferInValid inp)
    (hRo : ∀ mR, R mR → VkFilletDihedralChamferInRoAt inPtr inp mR)
    (hmem : s.dmem =⋆ (VkFilletDihedralChamferOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkFilletImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := vkFilletComputeDihedralChamfer inp
      (st'.data.dmem =⋆ (VkFilletDihedralChamferOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ t : CReal,
        let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
        let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
        let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
        let nb := vkFilletPt3OfInt o.nbx o.nby o.nbz
        let L1 := vkFilletChamferTrim1LineReal o t
        let L2 := vkFilletChamferTrim2LineReal o t
        let dBevel := vkFilletRealOfInt o.dBevelNum / vkFilletRealOfInt o.dBevelDen
        pt3Dot n1 (pt3Sub L1 p0) = 0 ∧ pt3Dot nb L1 = dBevel ∧
        pt3Dot n2 (pt3Sub L2 p0) = 0 ∧ pt3Dot nb L2 = dBevel ∧
        (0 : CReal) < vkFilletRealOfInt inp.convex * (pt3Dot nb p0 - dBevel) := by
  have hmemFn : (⟨"brep_vkfillet_chamfer_dihedral_plane", nativeSig vkf2Args2, [i64],
      brep_vkfillet_chamfer_dihedral_plane.body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns := by
    change brep_vkfillet_chamfer_dihedral_plane ∈ brepVKernelFilletMod.fns
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  have hev := x64_vkf2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => vkFilletChamferDihedral_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hG⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hG⟩

/-- **[V2 EXPORT 14 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination
with `rax = 1#64`, exact conical countersink descriptor in memory, and `F_cone(p) = 0` on BOTH
plane-trim and cylinder-trim circles in `CReal³`! -/
theorem vkFilletV2_x64_countersink_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {frPtr inPtr outPtr : BitVec 64} {fr : VkFilletFrameModel}
    {inp : VkFilletCountersinkInModel} {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64)
    (hent : brepVkFilletImg.entry? "brep_vkfillet_chamfer_cyl_countersink" = some off)
    (hra : RaOutsideImage baseAddr brepVkFilletImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = frPtr) (ha1 : s.regs.get64 .rsi = inPtr)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hOk : VkFilletCountersinkValid fr inp)
    (hRo : ∀ mR, R mR → VkFilletFrameRoAt frPtr fr mR ∧ VkFilletCountersinkInRoAt inPtr inp mR)
    (hmem : s.dmem =⋆ (VkFilletCountersinkOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkFilletImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := vkFilletComputeCountersink fr inp
      (st'.data.dmem =⋆ (VkFilletCountersinkOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (0 : CReal) < vkFilletRealOfInt o.zLoNum / vkFilletRealOfInt o.zDen ∧
      vkFilletRealOfInt o.zLoNum / vkFilletRealOfInt o.zDen <
        vkFilletRealOfInt o.zHiNum / vkFilletRealOfInt o.zDen ∧
      (∀ p : Pt3Real, VkFilletCountersinkOnPlaneCircle fr o p →
        vkFilletCountersinkConePolyReal fr o p = 0) ∧
      (∀ p : Pt3Real, VkFilletCountersinkOnCylCircle fr o p →
        vkFilletCountersinkConePolyReal fr o p = 0) := by
  have hmemFn : (⟨"brep_vkfillet_chamfer_cyl_countersink", nativeSig vkf2Args3, [i64],
      brep_vkfillet_chamfer_cyl_countersink.body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns := by
    change brep_vkfillet_chamfer_cyl_countersink ∈ brepVKernelFilletMod.fns
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  have hev := x64_vkf2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkFilletCountersink_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3, h4⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3, h4⟩

/-- **[V2 EXPORT 15 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination
with `rax = 1#64`, exact general dihedral cylindrical fillet in memory, and exact `CReal³` `G^1`
tangency along both trim lines! -/
theorem vkFilletV2_x64_dihedral_cyl_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr outPtr : BitVec 64} {inp : VkFilletDihedralCylInModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64)
    (hent : brepVkFilletImg.entry? "brep_vkfillet_blend_dihedral_cyl" = some off)
    (hra : RaOutsideImage baseAddr brepVkFilletImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = inPtr) (ha1 : s.regs.get64 .rsi = outPtr)
    (hstack : x64BenchAbi.stackPre s ra) (hOk : VkFilletDihedralCylInValid inp)
    (hRo : ∀ mR, R mR → VkFilletDihedralCylInRoAt inPtr inp mR)
    (hmem : s.dmem =⋆ (VkFilletDihedralCylOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkFilletImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := vkFilletComputeDihedralCyl inp
      (st'.data.dmem =⋆ (VkFilletDihedralCylOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ t : CReal,
        let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
        let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
        let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
        let C := vkFilletDihedralCylSpineReal o t
        let L1 := vkFilletDihedralCylL1Real o t
        let L2 := vkFilletDihedralCylL2Real o t
        let rSq := vkFilletRealOfInt o.rSq
        let cvx := vkFilletRealOfInt inp.convex
        let r := vkFilletRealOfInt inp.radius
        pt3Dot n1 (pt3Sub L1 p0) = 0 ∧ pt3Dot n2 (pt3Sub L2 p0) = 0 ∧
        distSq L1 C = rSq ∧ distSq L2 C = rSq ∧
        pt3Scale cvx (pt3Sub L1 C) = pt3Scale (r / vkFilletRealOfInt inp.s1) n1 ∧
        pt3Scale cvx (pt3Sub L2 C) = pt3Scale (r / vkFilletRealOfInt inp.s2) n2 := by
  have hmemFn : (⟨"brep_vkfillet_blend_dihedral_cyl", nativeSig vkf2Args2, [i64],
      brep_vkfillet_blend_dihedral_cyl.body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns := by
    change brep_vkfillet_blend_dihedral_cyl ∈ brepVKernelFilletMod.fns
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  have hev := x64_vkf2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => vkFilletDihedralCyl_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hG⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hG⟩

/-- **[V2 EXPORT 16 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination
with `rax = 1#64`, exact non-spindle toroidal fillet in memory, and degree-4 `TOROIDAL_SURFACE`
`G^1` tangency along BOTH plane & cylinder rings in `CReal³`! -/
theorem vkFilletV2_x64_plane_cyl_torus_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {frPtr inPtr outPtr : BitVec 64} {fr : VkFilletFrameModel}
    {inp : VkFilletPlaneCylTorusInModel} {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64)
    (hent : brepVkFilletImg.entry? "brep_vkfillet_blend_plane_cyl_torus" = some off)
    (hra : RaOutsideImage baseAddr brepVkFilletImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = frPtr) (ha1 : s.regs.get64 .rsi = inPtr)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hOk : VkFilletPlaneCylTorusValid fr inp)
    (hRo : ∀ mR, R mR → VkFilletFrameRoAt frPtr fr mR ∧
      VkFilletPlaneCylTorusInRoAt inPtr inp mR)
    (hmem : s.dmem =⋆ (VkFilletPlaneCylTorusOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkFilletImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := vkFilletComputePlaneCylTorusV2 fr inp
      let Rm := vkFilletRealOfInt o.rMaj
      let rm := vkFilletRealOfInt o.rMin
      let cvx := vkFilletRealOfInt inp.convex
      let wH := vkFilletFrameWHatReal fr
      let uH := vkFilletFrameUHatReal fr
      let vH := vkFilletFrameVHatReal fr
      let ctor := vkFilletRatPt3Real o.ctorXNum o.ctorYNum o.ctorZNum o.ctorDen
      (st'.data.dmem =⋆ (VkFilletPlaneCylTorusOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (0 : CReal) < rm ∧ rm < Rm ∧
      (∀ p : Pt3Real, VkFilletTorusV2OnPlaneRing fr o p →
        vkFilletTorusV2PolyReal fr o p = 0 ∧
        pt3Scale cvx (vkFilletTorusV2GradReal fr o p) =
          pt3Scale ((8 : CReal) * rm * (Rm * Rm))
            (pt3Scale (vkFilletRealOfInt o.planeSgn) wH)) ∧
      (∀ p : Pt3Real, VkFilletTorusV2OnCylRing fr o p →
        vkFilletTorusV2PolyReal fr o p = 0 ∧
        pt3Scale cvx (vkFilletTorusV2GradReal fr o p) =
          pt3Scale ((8 : CReal) * rm * Rm)
            (pt3Scale (vkFilletRealOfInt o.cylOut)
              (pt3Add (pt3Scale (pt3Dot (pt3Sub p ctor) uH) uH)
                (pt3Scale (pt3Dot (pt3Sub p ctor) vH) vH)))) := by
  have hmemFn : (⟨"brep_vkfillet_blend_plane_cyl_torus", nativeSig vkf2Args3, [i64],
      brep_vkfillet_blend_plane_cyl_torus.body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns := by
    change brep_vkfillet_blend_plane_cyl_torus ∈ brepVKernelFilletMod.fns
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  have hev := x64_vkf2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => vkFilletPlaneCylTorusV2_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3, h4⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3, h4⟩

/-- **[V2 EXPORT 17 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination
with `rax = 1#64`, exact 3-plane corner sphere in memory, and exact `CReal³` `G^1` tangency to
all 3 planes! -/
theorem vkFilletV2_x64_corner_sphere_general_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr outPtr : BitVec 64} {inp : VkFilletCornerSphereInModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64)
    (hent : brepVkFilletImg.entry? "brep_vkfillet_blend_corner_sphere_general" = some off)
    (hra : RaOutsideImage baseAddr brepVkFilletImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = inPtr) (ha1 : s.regs.get64 .rsi = outPtr)
    (hstack : x64BenchAbi.stackPre s ra) (hOk : VkFilletCornerSphereInValid inp)
    (hRo : ∀ mR, R mR → VkFilletCornerSphereInRoAt inPtr inp mR)
    (hmem : s.dmem =⋆ (VkFilletCornerSphereOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepVkFilletImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := vkFilletComputeCornerSphereGeneral inp
      let p0 := vkFilletPt3OfInt inp.p0x inp.p0y inp.p0z
      let n1 := vkFilletPt3OfInt inp.n1x inp.n1y inp.n1z
      let n2 := vkFilletPt3OfInt inp.n2x inp.n2y inp.n2z
      let n3 := vkFilletPt3OfInt inp.n3x inp.n3y inp.n3z
      let C := vkFilletCornerSphereCenterReal o
      let P1 := vkFilletCornerSphereContactReal o 1
      let P2 := vkFilletCornerSphereContactReal o 2
      let P3 := vkFilletCornerSphereContactReal o 3
      let rSq := vkFilletRealOfInt o.rSq
      let cvx := vkFilletRealOfInt inp.convex
      let r := vkFilletRealOfInt inp.radius
      (st'.data.dmem =⋆ (VkFilletCornerSphereOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      pt3Dot n1 (pt3Sub P1 p0) = 0 ∧ distSq P1 C = rSq ∧
      pt3Scale cvx (pt3Sub P1 C) = pt3Scale (r / vkFilletRealOfInt inp.s1) n1 ∧
      pt3Dot n2 (pt3Sub P2 p0) = 0 ∧ distSq P2 C = rSq ∧
      pt3Scale cvx (pt3Sub P2 C) = pt3Scale (r / vkFilletRealOfInt inp.s2) n2 ∧
      pt3Dot n3 (pt3Sub P3 p0) = 0 ∧ distSq P3 C = rSq ∧
      pt3Scale cvx (pt3Sub P3 C) = pt3Scale (r / vkFilletRealOfInt inp.s3) n3 := by
  have hmemFn : (⟨"brep_vkfillet_blend_corner_sphere_general", nativeSig vkf2Args2, [i64],
      brep_vkfillet_blend_corner_sphere_general.body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns := by
    change brep_vkfillet_blend_corner_sphere_general ∈ brepVKernelFilletMod.fns
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  have hev := x64_vkf2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => vkFilletCornerSphereGeneral_nativeSpec hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hmE⟩ :=
    sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## 2. Concrete Non-Vacuous `rax = 1#64` x86-64 `ByteSteps` Witnesses -/

/-- **Concrete x86-64 `ByteSteps` Curved Countersink Witness (`rax = 1#64`):**
Executes `brep_vkfillet_chamfer_cyl_countersink` on a tilted 3D circular-hole countersink from a
concrete x86-64 machine state, proving `rax = 1#64` and `F_cone(p) = 0` on both trim circles! -/
theorem vkFilletV2_x64_countersink_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkFilletImg.entry? "brep_vkfillet_chamfer_cyl_countersink" = some off ∧
      off < brepVkFilletImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkFilletImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := vkFilletComputeCountersink witVkfV2Frame witVkfV2CountersinkIn
      (∀ p : Pt3Real, VkFilletCountersinkOnPlaneCircle witVkfV2Frame o p →
        vkFilletCountersinkConePolyReal witVkfV2Frame o p = 0) ∧
      (∀ p : Pt3Real, VkFilletCountersinkOnCylCircle witVkfV2Frame o p →
        vkFilletCountersinkConePolyReal witVkfV2Frame o p = 0) := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkFilletImg_ok.entry_ok "brep_vkfillet_chamfer_cyl_countersink" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64 := by
    have hsz := brepVkFilletImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVkFilletImg.text.size 0x1234 := Or.inl (by decide)
  have hplen : witVkfV2CountersinkPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkfV2CountersinkPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    x64_vkf2_exists_init_4096 witVkfV2CountersinkPayload hplen
      0x20010#64 (0x20010#64 + 80#64) (0x20010#64 + 192#64) 0#64 0#64 0#64
  have hmemFn : (⟨"brep_vkfillet_chamfer_cyl_countersink", nativeSig vkf2Args3, [i64],
      brep_vkfillet_chamfer_cyl_countersink.body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns := by
    change brep_vkfillet_chamfer_cyl_countersink ∈ brepVKernelFilletMod.fns
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  have hWit := witVkfV2Countersink_nativeSpec_ok 0x20010#64
  have hev := x64_vkf2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, _, _, hP, hC⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hP, hC⟩

/-- **Concrete x86-64 `ByteSteps` Curved Toroidal Fillet Witness (`rax = 1#64`):**
Executes `brep_vkfillet_blend_plane_cyl_torus` on a tilted 3D outer-boss non-spindle torus fillet
from a concrete x86-64 machine state, proving `rax = 1#64` and `F_torus = 0` on both rings! -/
theorem vkFilletV2_x64_torus_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepVkFilletImg.entry? "brep_vkfillet_blend_plane_cyl_torus" = some off ∧
      off < brepVkFilletImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepVkFilletImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := vkFilletComputePlaneCylTorusV2 witVkfV2Frame witVkfV2TorusIn
      (∀ p : Pt3Real, VkFilletTorusV2OnPlaneRing witVkfV2Frame o p →
        vkFilletTorusV2PolyReal witVkfV2Frame o p = 0) ∧
      (∀ p : Pt3Real, VkFilletTorusV2OnCylRing witVkfV2Frame o p →
        vkFilletTorusV2PolyReal witVkfV2Frame o p = 0) := by
  obtain ⟨off, hent, hoff⟩ :=
    brepVkFilletImg_ok.entry_ok "brep_vkfillet_blend_plane_cyl_torus" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepVkFilletImg.text.size < 2 ^ 64 := by
    have hsz := brepVkFilletImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepVkFilletImg.text.size 0x1234 := Or.inl (by decide)
  have hplen : witVkfV2TorusPayload.length ≤ maxNativeArenaBytes := by
    rw [witVkfV2TorusPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    x64_vkf2_exists_init_4096 witVkfV2TorusPayload hplen
      0x20010#64 (0x20010#64 + 80#64) (0x20010#64 + 192#64) 0#64 0#64 0#64
  have hmemFn : (⟨"brep_vkfillet_blend_plane_cyl_torus", nativeSig vkf2Args3, [i64],
      brep_vkfillet_blend_plane_cyl_torus.body⟩ : Fn) ∈ brepVKernelFilletUnit.mod.fns := by
    change brep_vkfillet_blend_plane_cyl_torus ∈ brepVKernelFilletMod.fns
    simp [brepVKernelFilletMod, brepVKernelFillet_fns]
  have hWit := witVkfV2Torus_nativeSpec_ok 0x20010#64
  have hev := x64_vkf2_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, _, _, hP, hC⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1,
    fun p hp => (hP p hp).1, fun p hp => (hC p hp).1⟩

#assert_std3 vkFilletV2_x64_chamfer_dihedral_total
#assert_std3 vkFilletV2_x64_countersink_total
#assert_std3 vkFilletV2_x64_dihedral_cyl_total
#assert_std3 vkFilletV2_x64_plane_cyl_torus_total
#assert_std3 vkFilletV2_x64_corner_sphere_general_total
#assert_std3 vkFilletV2_x64_countersink_witness
#assert_std3 vkFilletV2_x64_torus_witness

end

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepVKernelFilletV2Soundness
