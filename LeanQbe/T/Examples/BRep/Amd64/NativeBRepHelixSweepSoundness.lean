/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepHelixSweep
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepCallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free SysV x86-64 `ByteSteps` Total-Correctness Soundness (`NativeBRepHelixSweep`)
  (`Amd64/NativeBRepHelixSweepSoundness.lean`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Intel XED `ByteSteps` theorems for ALL `5`
   exported symbols of `brepHxsImg` — proving termination at `ra` with **`rax = 1#64`** (NEVER
   assumed as a hypothesis!) + exact output bytes in `st'.data.dmem` + preserved caller frame
   `R_caller` + exact `CReal³` geometry theorems:
   * `hxs_x64_check_helix_params_total`
   * `hxs_x64_gen_helix_quarter_arc_total`
   * `hxs_x64_sweep_thread_patch_total`
   * `hxs_x64_twist_extrude_patch_total`
   * `hxs_x64_eval_helix_aabb_and_seams_total`
2. Two concrete `rax = 1#64` non-vacuity Intel XED `ByteSteps` execution witnesses:
   * `hxs_x64_m8_thread_witness` (ISO metric M8×1.25 V-thread flank sweep)
   * `hxs_x64_gear_twist_witness` (Helical gear tooth flank rational `SO(2)` twist extrusion).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepHelixSweepSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.HelixSweep
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepHelixSweep

private theorem x64_hxs_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev x64HxsByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem x64HxsByteSemBridge : ByteSemBridge x64HxsByteSemOps where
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => x64_hxs_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

private theorem x64_hxs_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (hfit : baseAddr.toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64)
    (hent : brepHxsImg.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepHxsImg.text.size ra)
    (hargs : x64Target.ArgsIn args s) (hstack : x64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepHelixSweepUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepHxsImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepHxsImg.loaded baseAddr hfit
  let host := brepHxsImg.hostOf baseAddr
  have hnoRel := brepHxs_noBareRelLabel baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepHelixSweepUnit brepHxsX64Cert
    brepHelixSweepMod_checkAcyclic rfl host hL.1
    ((x64LoadedOk XedKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepHxsX64Cert.bound fn
  let rsp := s.regs.get64 .rsp
  let P_lo : Mem 64 → Prop := region (rsp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepHxsX64Cert.bound_le_max fn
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
  exact x64HxsByteSemBridge.eventually_byte_of_eventually_host trivial hL.2
    brepHxsImg_ok.size_lt hnoRel hra (fun st hp => hp.1) hevHost'

private theorem x64_hxs_exists_init_4096 (payload : List UInt8)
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

private theorem x64_hxs_argsIn_4 {s : _root_.MachineData} {a0 a1 a2 a3 : BitVec 64}
    (h0 : s.regs.get64 .rdi = a0) (h1 : s.regs.get64 .rsi = a1)
    (h2 : s.regs.get64 .rdx = a2) (h3 : s.regs.get64 .rcx = a3) :
    x64Target.ArgsIn (as := [i64, i64, i64, i64]) (a0, a1, a2, a3, ()) s :=
  ⟨_, rfl, .cons ⟨by decide, by simpa using h0⟩
    (.cons ⟨by decide, by simpa using h1⟩
      (.cons ⟨by decide, by simpa using h2⟩
        (.cons ⟨by decide, by simpa using h3⟩ .nil)))⟩

/-! ## 1. Closed Host-Free SysV x86-64 `ByteSteps` Total-Correctness Theorems (All `5` Exports) -/

public section

/-- **[EXPORT 1 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact `HxsCertAt` in memory, and strict positive radial/pitch clearances. -/
theorem hxs_x64_check_helix_params_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {sPtr outPtr : BitVec 64} {sp : HxsSpecModel} {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64)
    (hent : brepHxsImg.entry? "brep_hxs_check_helix_params" = some off)
    (hra : RaOutsideImage baseAddr brepHxsImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = sPtr) (ha1 : s.regs.get64 .rsi = outPtr)
    (hstack : x64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hONe : outPtr ≠ 0#64) (hOk : HxsSpecValid sp)
    (hRo : ∀ mR, R mR → HxsSpecRoAt sPtr sp mR)
    (hmem : s.dmem =⋆ (HxsWord64Slots outPtr 4 ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepHxsImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let c := hxsCertOfSpec sp
      (st'.data.dmem =⋆
        (HxsCertAt outPtr c ⋆ R) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      0 < c.rInner ∧ c.rInner ≤ c.rOuter ∧ 0 < c.pitchClearance ∧ 0 < c.totalAxial4 := by
  have hmemFn : (⟨"brep_hxs_check_helix_params", nativeSig hxsArgs2, [i64],
      brep_hxs_check_helix_params.body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns := by
    change brep_hxs_check_helix_params ∈ brepHelixSweepMod.fns
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  have hev := x64_hxs_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_2 ha0 ha1) hstack hmem
    (fun _ hm => hxsCheckHelixParams_nativeSpec hSNe hONe hOk hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3, h4⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3, h4⟩

/-- **[EXPORT 2 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact `HxsQuarterArcAt` in memory, exact cylinder membership, strict axial
monotonicity, convex-hull AABB, and exact `C⁰`/`C¹` quarter-turn seam continuity in `CReal³`! -/
theorem hxs_x64_gen_helix_quarter_arc_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {sPtr qBv outPtr : BitVec 64} {sp : HxsSpecModel} {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64)
    (hent : brepHxsImg.entry? "brep_hxs_gen_helix_quarter_arc" = some off)
    (hra : RaOutsideImage baseAddr brepHxsImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = sPtr) (ha1 : s.regs.get64 .rsi = qBv)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hONe : outPtr ≠ 0#64) (hOk : HxsSpecValid sp)
    (hqLt : (qBv.toNat : Int) < sp.nQuarters)
    (hRo : ∀ mR, R mR → HxsSpecRoAt sPtr sp mR)
    (hmem : s.dmem =⋆ (HxsWord64Slots outPtr 26 ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepHxsImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let arc := hxsGenQuarterArc sp qBv.toNat
      (st'.data.dmem =⋆
        (HxsQuarterArcAt outPtr arc ⋆ R) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ t : CReal, hxsUnit01 t →
        (0 : CReal) < hxsEvalCubicDenom arc.pts t ∧
        hxsDistAxisSq sp.frame (hxsEvalCubicReal arc.pts t) =
          hxsOfInt sp.radius * hxsOfInt sp.radius ∧
        hxsAxialCoord sp.frame (hxsEvalCubicReal arc.pts t) =
          ((hxsOfInt (qBv.toNat : Int) + t) * hxsOfInt sp.pitch) / (4 : CReal) ∧
        HxsInBox3Real (hxsEvalCubicReal arc.pts t) arc.aabb) ∧
      (∀ t1 t2 : CReal, t1 < t2 →
        hxsAxialCoord sp.frame (hxsEvalCubicReal arc.pts t1) <
        hxsAxialCoord sp.frame (hxsEvalCubicReal arc.pts t2)) ∧
      hxsEvalCubicReal arc.pts 1 = hxsEvalCubicReal (hxsGenQuarterArc sp (qBv.toNat + 1)).pts 0 ∧
      hxsCubicDeriv1Real arc.pts =
        hxsCubicDeriv0Real (hxsGenQuarterArc sp (qBv.toNat + 1)).pts := by
  have hmemFn : (⟨"brep_hxs_gen_helix_quarter_arc", nativeSig hxsArgs3, [i64],
      brep_hxs_gen_helix_quarter_arc.body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns := by
    change brep_hxs_gen_helix_quarter_arc ∈ brepHelixSweepMod.fns
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  have hev := x64_hxs_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => hxsGenHelixQuarterArc_nativeSpec hSNe hONe hOk hqLt hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3, h4⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3, h4⟩

/-- **[EXPORT 3 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact `HxsThreadPatchAt` in memory, exact radial/axial sweep, convex-hull AABB,
strict turn-to-turn separation, and exact `C⁰` quarter-turn seam in `CReal³`! -/
theorem hxs_x64_sweep_thread_patch_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {sPtr qBv prPtr outPtr : BitVec 64} {sp : HxsSpecModel} {pr : HxsProfileModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64)
    (hent : brepHxsImg.entry? "brep_hxs_sweep_thread_patch" = some off)
    (hra : RaOutsideImage baseAddr brepHxsImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = sPtr) (ha1 : s.regs.get64 .rsi = qBv)
    (ha2 : s.regs.get64 .rdx = prPtr) (ha3 : s.regs.get64 .rcx = outPtr)
    (hstack : x64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hPNe : prPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hOk : HxsSpecValid sp) (hqLt : (qBv.toNat : Int) < sp.nQuarters) (hPr : HxsProfileValid sp pr)
    (hRo : ∀ mR, R mR → HxsSpecRoAt sPtr sp mR ∧ HxsProfileRoAt prPtr pr mR)
    (hmem : s.dmem =⋆ (HxsWord64Slots outPtr 60 ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepHxsImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let tp := hxsSweepThreadPatch sp qBv.toNat pr
      let tpNext := hxsSweepThreadPatch sp (qBv.toNat + 1) pr
      let tpTurn := hxsSweepThreadPatch sp (qBv.toNat + 4) pr
      (st'.data.dmem =⋆
        (HxsThreadPatchAt outPtr tp ⋆ R) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
        (0 : CReal) < hxsEvalThreadPatchDenom tp.pts u v ∧
        hxsDistAxisSq sp.frame (hxsEvalThreadPatchReal tp.pts u v) =
          hxsEvalProfileRReal pr v * hxsEvalProfileRReal pr v ∧
        hxsAxialCoord sp.frame (hxsEvalThreadPatchReal tp.pts u v) =
          hxsEvalProfileZReal pr v +
            ((hxsOfInt (qBv.toNat : Int) + u) * hxsOfInt sp.pitch) / (4 : CReal) ∧
        HxsInBox3Real (hxsEvalThreadPatchReal tp.pts u v) tp.aabb) ∧
      (∀ u v1 v2 : CReal, hxsUnit01 u → hxsUnit01 v1 → hxsUnit01 v2 →
        hxsAxialCoord sp.frame (hxsEvalThreadPatchReal tp.pts u v1) <
        hxsAxialCoord sp.frame (hxsEvalThreadPatchReal tpTurn.pts u v2)) ∧
      HxsSeamEq tp tpNext ∧
      (∀ v : CReal, hxsUnit01 v →
        hxsEvalThreadPatchReal tp.pts 1 v = hxsEvalThreadPatchReal tpNext.pts 0 v) := by
  have hmemFn : (⟨"brep_hxs_sweep_thread_patch", nativeSig hxsArgs4, [i64],
      brep_hxs_sweep_thread_patch.body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns := by
    change brep_hxs_sweep_thread_patch ∈ brepHelixSweepMod.fns
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  have hev := x64_hxs_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64_hxs_argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => hxsSweepThreadPatch_nativeSpec hSNe hPNe hONe hOk hqLt hPr hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3, h4⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3, h4⟩

/-- **[EXPORT 4 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact `HxsTwistPatchAt` in memory, exact radial preservation, exact bottom/top caps,
strict axial monotonicity, convex-hull AABB, and watertight profile seams in `CReal³`! -/
theorem hxs_x64_twist_extrude_patch_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {tPtr gPtr outPtr : BitVec 64} {t : HxsTwistSpecModel} {g : HxsSeg2Model}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64)
    (hent : brepHxsImg.entry? "brep_hxs_twist_extrude_patch" = some off)
    (hra : RaOutsideImage baseAddr brepHxsImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = tPtr) (ha1 : s.regs.get64 .rsi = gPtr)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hTNe : tPtr ≠ 0#64) (hGNe : gPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hTw : HxsTwistSpecValid t) (hG : HxsSeg2Valid g)
    (hRo : ∀ mR, R mR → HxsTwistSpecRoAt tPtr t mR ∧ HxsSeg2RoAt gPtr g mR)
    (hmem : s.dmem =⋆ (HxsWord64Slots outPtr 34 ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepHxsImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let tp := hxsTwistExtrudePatch t g
      (st'.data.dmem =⋆
        (HxsTwistPatchAt outPtr tp ⋆ R) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
        (0 : CReal) < hxsEvalTwistPatchDenom tp.pts u v ∧
        hxsDistAxisSq t.frame (hxsEvalTwistPatchReal tp.pts u v) =
          hxsSeg2XReal g v * hxsSeg2XReal g v + hxsSeg2YReal g v * hxsSeg2YReal g v ∧
        HxsInBox3Real (hxsEvalTwistPatchReal tp.pts u v) tp.aabb) ∧
      (∀ v : CReal,
        hxsEvalTwistPatchReal tp.pts 0 v =
          hxsWorldPt t.frame (hxsSeg2XReal g v) (hxsSeg2YReal g v) (hxsOfInt t.zBase) ∧
        hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts 1 v) =
          hxsOfInt (t.zBase + t.height)) ∧
      (∀ u1 u2 v : CReal, hxsUnit01 u1 → hxsUnit01 u2 → u1 < u2 →
        hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts u1 v) <
        hxsAxialCoord t.frame (hxsEvalTwistPatchReal tp.pts u2 v)) ∧
      (∀ g2 : HxsSeg2Model, g.x1 = g2.x0 → g.y1 = g2.y0 → ∀ u : CReal,
        hxsEvalTwistPatchReal tp.pts u 1 =
        hxsEvalTwistPatchReal (hxsTwistExtrudePatch t g2).pts u 0) := by
  have hmemFn : (⟨"brep_hxs_twist_extrude_patch", nativeSig hxsArgs3, [i64],
      brep_hxs_twist_extrude_patch.body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns := by
    change brep_hxs_twist_extrude_patch ∈ brepHelixSweepMod.fns
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  have hev := x64_hxs_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => hxsTwistExtrudePatch_nativeSpec hTNe hGNe hONe hTw hG hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3, h4⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3, h4⟩

/-- **[EXPORT 5 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact `HxsAssemblyCertAt` in memory, watertight `C⁰` seams, strict axial ordering,
strict turn-to-turn separation, and global 3D AABB enclosure in `CReal³`! -/
theorem hxs_x64_eval_helix_aabb_and_seams_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {psPtr nBv outPtr : BitVec 64} {ps : List HxsThreadPatchModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64)
    (hent : brepHxsImg.entry? "brep_hxs_eval_helix_aabb_and_seams" = some off)
    (hra : RaOutsideImage baseAddr brepHxsImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = psPtr) (ha1 : s.regs.get64 .rsi = nBv)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hPNe : psPtr ≠ 0#64) (hONe : outPtr ≠ 0#64)
    (hLen1 : 1 ≤ ps.length) (hLen128 : ps.length ≤ 128)
    (hnEq : nBv = BitVec.ofNat 64 ps.length) (hAsm : HxsAssemblyValid ps)
    (hRo : ∀ mR, R mR → HxsPatchArrayRoAt psPtr ps mR)
    (hmem : s.dmem =⋆ (HxsWord64Slots outPtr 10 ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepHxsImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let cert := hxsEvalAssemblyCert ps
      (st'.data.dmem =⋆
        (HxsAssemblyCertAt outPtr cert ⋆ R) ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ (q : Nat) (hq : q + 1 < ps.length),
        (ps[q]'(by omega)).zStart48 < (ps[q + 1]'hq).zStart48 ∧
        ∀ v : CReal,
          hxsEvalThreadPatchReal (ps[q]'(by omega)).pts 1 v =
          hxsEvalThreadPatchReal (ps[q + 1]'hq).pts 0 v) ∧
      (∀ (q : Nat) (hq : q + 4 < ps.length),
        (ps[q]'(by omega)).zMax48 < (ps[q + 4]'hq).zMin48) ∧
      (∀ (q : Nat) (hq : q < ps.length) (u v : CReal), hxsUnit01 u → hxsUnit01 v →
        HxsInBox3Real (hxsEvalThreadPatchReal (ps[q]'hq).pts u v) cert.globalAabb) := by
  have hmemFn : (⟨"brep_hxs_eval_helix_aabb_and_seams", nativeSig hxsArgs3, [i64],
      brep_hxs_eval_helix_aabb_and_seams.body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns := by
    change brep_hxs_eval_helix_aabb_and_seams ∈ brepHelixSweepMod.fns
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  have hev := x64_hxs_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => hxsEvalHelixAabbAndSeams_nativeSpec hPNe hONe hLen1 hLen128 hnEq hAsm hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, h1, h2, h3⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    h1, h2, h3⟩

/-! ## 2. Concrete `rax = 1#64` Non-Vacuity SysV x86-64 `ByteSteps` Witnesses -/

/-- **Concrete `rax = 1#64` Witness 1 (ISO Metric M8×1.25 V-Thread Flank):**
Executes `brep_hxs_sweep_thread_patch` on a concrete SysV x86-64 machine state for ISO M8
(`R = 4000`, `P = 1250`, 2 turns), proving termination at `0x1234`, `rax = 1#64`, strict
turn-to-turn separation, and exact `C⁰` seam matching in `CReal³`! -/
theorem hxs_x64_m8_thread_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepHxsImg.entry? "brep_hxs_sweep_thread_patch" = some off ∧
      off < brepHxsImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepHxsImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let tp := hxsSweepThreadPatch witHxsM8Spec 0 witHxsM8Prof
      let tpTurn := hxsSweepThreadPatch witHxsM8Spec 4 witHxsM8Prof
      (∀ u v1 v2 : CReal, hxsUnit01 u → hxsUnit01 v1 → hxsUnit01 v2 →
        hxsAxialCoord witHxsM8Spec.frame (hxsEvalThreadPatchReal tp.pts u v1) <
        hxsAxialCoord witHxsM8Spec.frame (hxsEvalThreadPatchReal tpTurn.pts u v2)) ∧
      HxsSeamEq tp (hxsSweepThreadPatch witHxsM8Spec 1 witHxsM8Prof) := by
  obtain ⟨off, hent, hoff⟩ := brepHxsImg_ok.entry_ok "brep_hxs_sweep_thread_patch" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64 := by
    have hsz := brepHxsImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepHxsImg.text.size 0x1234 := Or.inl (by decide)
  have hplen : witHxsM8ThreadPayload.length ≤ maxNativeArenaBytes := by
    rw [witHxsM8ThreadPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, ha3, _, _, hm4096⟩ :=
    x64_hxs_exists_init_4096 witHxsM8ThreadPayload hplen
      0x20010#64 0#64 (0x20010#64 + 160#64) (0x20010#64 + 240#64) 0#64 0#64
  have hmemFn : (⟨"brep_hxs_sweep_thread_patch", nativeSig hxsArgs4, [i64],
      brep_hxs_sweep_thread_patch.body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns := by
    change brep_hxs_sweep_thread_patch ∈ brepHelixSweepMod.fns
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  have hWit := witHxsM8Thread_nativeSpec_ok 0x20010#64 (Or.inl rfl)
  have hev := x64_hxs_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64_hxs_argsIn_4 ha0 ha1 ha2 ha3) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, _, hDisj, hSeam, _⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hDisj, hSeam⟩

/-- **Concrete `rax = 1#64` Witness 2 (Helical Gear Tooth Flank Twist Extrusion):**
Executes `brep_hxs_twist_extrude_patch` on a concrete SysV x86-64 machine state for helical gear
flank `(2000,0) → (2400,200)` with rational `SO(2)` twist `1/4`, proving termination at `0x1234`,
`rax = 1#64`, exact radial preservation, and exact bottom/top cap interpolation in `CReal³`! -/
theorem hxs_x64_gear_twist_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepHxsImg.entry? "brep_hxs_twist_extrude_patch" = some off ∧
      off < brepHxsImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepHxsImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let tp := hxsTwistExtrudePatch witHxsGearTwistSpec witHxsGearSeg
      (∀ u v : CReal, hxsUnit01 u → hxsUnit01 v →
        hxsDistAxisSq witHxsGearTwistSpec.frame (hxsEvalTwistPatchReal tp.pts u v) =
          hxsSeg2XReal witHxsGearSeg v * hxsSeg2XReal witHxsGearSeg v +
          hxsSeg2YReal witHxsGearSeg v * hxsSeg2YReal witHxsGearSeg v) ∧
      (∀ v : CReal,
        hxsAxialCoord witHxsGearTwistSpec.frame (hxsEvalTwistPatchReal tp.pts 1 v) =
          hxsOfInt (witHxsGearTwistSpec.zBase + witHxsGearTwistSpec.height)) := by
  obtain ⟨off, hent, hoff⟩ := brepHxsImg_ok.entry_ok "brep_hxs_twist_extrude_patch" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepHxsImg.text.size < 2 ^ 64 := by
    have hsz := brepHxsImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepHxsImg.text.size 0x1234 := Or.inl (by decide)
  have hplen : witHxsGearTwistPayload.length ≤ maxNativeArenaBytes := by
    rw [witHxsGearTwistPayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    x64_hxs_exists_init_4096 witHxsGearTwistPayload hplen
      0x20010#64 (0x20010#64 + 144#64) (0x20010#64 + 176#64) 0#64 0#64 0#64
  have hmemFn : (⟨"brep_hxs_twist_extrude_patch", nativeSig hxsArgs3, [i64],
      brep_hxs_twist_extrude_patch.body⟩ : Fn) ∈ brepHelixSweepUnit.mod.fns := by
    change brep_hxs_twist_extrude_patch ∈ brepHelixSweepMod.fns
    simp [brepHelixSweepMod, brepHelixSweep_fns]
  have hWit := witHxsGearTwist_nativeSpec_ok 0x20010#64 (Or.inl rfl)
  have hev := x64_hxs_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, hRad, hCaps, _, _⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1,
    fun u v hu hv => (hRad u v hu hv).2.1, fun v => (hCaps v).2⟩

#assert_std3 hxs_x64_check_helix_params_total
#assert_std3 hxs_x64_gen_helix_quarter_arc_total
#assert_std3 hxs_x64_sweep_thread_patch_total
#assert_std3 hxs_x64_twist_extrude_patch_total
#assert_std3 hxs_x64_eval_helix_aabb_and_seams_total
#assert_std3 hxs_x64_m8_thread_witness
#assert_std3 hxs_x64_gear_twist_witness

end

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepHelixSweepSoundness
