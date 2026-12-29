/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Amd64.NativeBRepNurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiCallSpecs
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed Host-Free SysV x86-64 `ByteSteps` Total-Correctness Soundness for `NativeBRepNurbsSsi`
  (`Amd64/NativeBRepNurbsSsiSoundness.lean`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`, `0 sorry`, `0 unsafe`, `100% #assert_std3`:
1. Unconditional **TOTAL CORRECTNESS** closed host-free Intel XED `ByteSteps` theorems for ALL `7`
   exported symbols of `brepNurbsSsiImg` — proving termination at `ra` with **`rax = 1#64`** (NEVER
   assumed as a hypothesis!) + exact output bytes in `st'.data.dmem` + exact `CReal³` NURBS / SSI /
   Krawczyk theorems directly from valid inputs & sufficient caller buffers:
   * `nurbsSsi_x64_eval_rat_curve_total`
   * `nurbsSsi_x64_knot_insert_curve_total`
   * `nurbsSsi_x64_subdivide_patch_uv_total`
   * `nurbsSsi_x64_revolve_curve_patch_total`
   * `nurbsSsi_x64_analytic_hull_prune_total`
   * `nurbsSsi_x64_patch_pair_prune_and_cone_total`
   * `nurbsSsi_x64_ray_patch_krawczyk_cert_total`
2. Concrete `rax = 1#64` non-vacuity Intel XED `ByteSteps` execution witness on a curved Cylinder
   pruning a rational NURBS patch: `nurbsSsi_x64_analytic_hull_prune_cyl_witness`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Amd64.NativeBRepNurbsSsiSoundness

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Amd64.NativeBRepNurbsSsi

private theorem x64_ns_stepB_done_of_ra_outside {img : CodeImage} {baseAddr ra : Int64}
    (hra : RaOutsideImage baseAddr img.text.size ra) {st : _root_.MachineState} (hpc : st.pc = ra) :
    stepB img baseAddr st .done = .done st := by
  have hnot : ¬(baseAddr.toUInt64.toNat ≤ st.pc.toUInt64.toNat ∧
      st.pc.toUInt64.toNat < baseAddr.toUInt64.toNat + img.text.size) := by
    rw [hpc]; rcases hra with hlt | hgt <;> omega
  unfold stepB; dsimp only; exact dite_eq_right hnot

private noncomputable abbrev x64NsByteSemOps : ByteSemOps _root_.Instr ConstExpr Effects where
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

private theorem x64NsByteSemBridge : ByteSemBridge x64NsByteSemOps where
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
  hStepBDoneRa := @fun _ _ _ hra _ hpc => x64_ns_stepB_done_of_ra_outside hra hpc
  hStepInstr := fun _ hload _ hno hpk hpc => by
    dsimp only [ByteSemOps.stepOne, _root_.Directives.interp, _root_.Directive.interp]
    exact (stepB_eq_instr_interp_of_loaded_core hload hno hpk hpc).symm
  hByteMayReturn := byteSem_mayReturn_iff
  hByteWp := fun _ _ _ _ _ =>
    ⟨fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base _ => hw base⟩,
     fun ⟨hsz, b, hle, hM, hc, hw⟩ => ⟨hsz, b, hle, hM, hc, fun base => hw base trivial⟩⟩
  hByteArch := rfl

private theorem x64_ns_byteStep_of_nativeSpec
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns)
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData} {P R : Mem 64 → Prop}
    {args : Tup Val (nativeSig l)} {Q : Post [i64]}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? fn = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (hargs : x64Target.ArgsIn args s) (hstack : x64BenchAbi.stackPre s ra)
    (hmemSep : s.dmem =⋆ P ⋆ x64BenchAbi.entryFrame s ra 4096 ⋆ R)
    (hspec : ∀ m, P m →
      brepNurbsSsiUnit.nativeSpec fn l args m Q (fun _ _ _ _ => False)) :
    Eventually (byteStep1 brepNurbsSsiImg baseAddr)
      (fun st =>
        st.pc = ra ∧ x64BenchAbi.calleeSavedOk s st.data ∧ x64BenchAbi.spRestored s st.data ∧
        (st.data.dmem =⋆
          (fun m' => Q (st.data.regs.get64 .rax, ()) m') ⋆ x64BenchAbi.exitFrame s 4096 ⋆ R))
      ⟨s, baseAddr + Int64.ofNat off⟩ := by
  let hL := brepNurbsSsiImg.loaded baseAddr hfit
  let host := brepNurbsSsiImg.hostOf baseAddr
  have hnoRel := brepNurbsSsi_noBareRelLabel baseAddr hfit
  have hfnSpec := fnSpec_native_of_linkedCert brepNurbsSsiUnit brepNurbsSsiX64Cert
    brepNurbsSsiMod_checkAcyclic rfl host hL.1
    ((x64LoadedOk XedKrakenDecodeRel).labels_unique hL.2) hmem
  let b := brepNurbsSsiX64Cert.bound fn
  let rsp := s.regs.get64 .rsp
  let P_lo : Mem 64 → Prop := region (rsp - BitVec.ofNat 64 4096) (4096 - b)
  have hble : b ≤ 4096 := brepNurbsSsiX64Cert.bound_le_max fn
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
  exact x64NsByteSemBridge.eventually_byte_of_eventually_host trivial hL.2
    brepNurbsSsiImg_ok.size_lt hnoRel hra (fun st hp => hp.1) hevHost'

private theorem x64_ns_exists_init_4096 (payload : List UInt8)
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

/-! ## 1. Closed Host-Free SysV x86-64 `ByteSteps` Total-Correctness Theorems (All `7` Exports) -/

private theorem x64_ns_argsIn_4 {s : _root_.MachineData} {a0 a1 a2 a3 : BitVec 64}
    (h0 : s.regs.get64 .rdi = a0) (h1 : s.regs.get64 .rsi = a1)
    (h2 : s.regs.get64 .rdx = a2) (h3 : s.regs.get64 .rcx = a3) :
    x64Target.ArgsIn (as := [i64, i64, i64, i64]) (a0, a1, a2, a3, ()) s :=
  ⟨_, rfl, .cons ⟨by decide, by simpa using h0⟩
    (.cons ⟨by decide, by simpa using h1⟩
      (.cons ⟨by decide, by simpa using h2⟩
        (.cons ⟨by decide, by simpa using h3⟩ .nil)))⟩

public section

/-- **[EXPORT 1 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact homogeneous `(X, Y, Z, W)` & hodograph tangent in memory, `W > 0`, and exact
Cox-de Boor equality in `CReal³`! -/
theorem nurbsSsi_x64_eval_rat_curve_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {cPtr outPtr : BitVec 64} {c : NurbsSsiCurveModel} {tNum tDen : Int}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? "brep_nurbs_eval_rat_curve" = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = cPtr) (ha1 : s.regs.get64 .rsi = BitVec.ofInt 64 tNum)
    (ha2 : s.regs.get64 .rdx = BitVec.ofInt 64 tDen) (ha3 : s.regs.get64 .rcx = outPtr)
    (hstack : x64BenchAbi.stackPre s ra)
    (hCNe : cPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hValid : NurbsSsiCurveValid c 16 65536 2048)
    (htD1 : 1 ≤ tDen) (htD10 : tDen ≤ 10) (htN0 : 0 ≤ tNum) (htNLe : tNum ≤ tDen)
    (hRo : ∀ mR, R mR → NurbsSsiCurveRoAt cPtr c mR)
    (hmem : s.dmem =⋆ (NurbsSsiEvalOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepNurbsSsiImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := nurbsSsiEvalCurve c tNum tDen
      (st'.data.dmem =⋆
        (NurbsSsiEvalOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      0 < o.w ∧
      (nurbsSsiCRealOfInt o.x / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.y / nurbsSsiCRealOfInt o.w,
       nurbsSsiCRealOfInt o.z / nurbsSsiCRealOfInt o.w) =
      nurbsSsiCurveEvalCReal c (nurbsSsiCRealOfInt tNum / nurbsSsiCRealOfInt tDen) := by
  have hmemFn : (⟨"brep_nurbs_eval_rat_curve", nativeSig nsArgsCurveEval, [i64],
      brep_nurbs_eval_rat_curve.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_eval_rat_curve ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64_ns_argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => nurbsSsiEvalRatCurve_nativeSpec hCNe hOutNe hValid htD1 htD10 htN0 htNLe hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hW, hEq⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hW, hEq⟩

/-- **[EXPORT 2 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact Böhm-inserted curve in memory, and exact `CReal³` geometric invariance! -/
theorem nurbsSsi_x64_knot_insert_curve_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr outPtr : BitVec 64} {c : NurbsSsiCurveModel} {tNum tDen : Int}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? "brep_nurbs_knot_insert_curve" = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = inPtr) (ha1 : s.regs.get64 .rsi = BitVec.ofInt 64 tNum)
    (ha2 : s.regs.get64 .rdx = BitVec.ofInt 64 tDen) (ha3 : s.regs.get64 .rcx = outPtr)
    (hstack : x64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hValid : NurbsSsiCurveValid c 15 4096 256)
    (htD1 : 1 ≤ tDen) (htD8 : tDen ≤ 8) (htN0 : 0 < tNum) (htNLt : tNum < tDen)
    (hRo : ∀ mR, R mR → NurbsSsiCurveRoAt inPtr c mR)
    (hmem : s.dmem =⋆ (NurbsSsiCurveSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepNurbsSsiImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let cNew := nurbsSsiKnotInsert c tNum tDen
      (st'.data.dmem =⋆
        (NurbsSsiCurveWrittenAt outPtr cNew ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ t : CReal, (0 : CReal) ≤ t → t ≤ 1 →
        nurbsSsiCurveEvalCReal cNew t = nurbsSsiCurveEvalCReal c t := by
  have hmemFn : (⟨"brep_nurbs_knot_insert_curve", nativeSig nsArgsCurveEval, [i64],
      brep_nurbs_knot_insert_curve.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_knot_insert_curve ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64_ns_argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => nurbsSsiKnotInsertCurve_nativeSpec hInNe hOutNe hValid htD1 htD8 htN0 htNLt hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hInv⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hInv⟩

/-- **[EXPORT 3 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact midpoint-subdivided halves + tight convex-hull AABBs in memory, and exact
`CReal³` reproduction + AABB enclosure! -/
theorem nurbsSsi_x64_subdivide_patch_uv_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {inPtr loPtr hiPtr boxPtr : BitVec 64} {pm : NurbsSsiPatchModel} {splitDir : Nat}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? "brep_nurbs_subdivide_patch_uv" = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = inPtr) (ha1 : s.regs.get64 .rsi = BitVec.ofNat 64 splitDir)
    (ha2 : s.regs.get64 .rdx = loPtr) (ha3 : s.regs.get64 .rcx = hiPtr)
    (ha4 : s.regs.get64 .r8 = boxPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hInNe : inPtr ≠ 0#64) (hLoNe : loPtr ≠ 0#64) (hHiNe : hiPtr ≠ 0#64) (hBoxNe : boxPtr ≠ 0#64)
    (hDir : splitDir ≤ 1) (hValid : NurbsSsiPatchValid pm 1048576 65536)
    (hRo : ∀ mR, R mR → NurbsSsiPatchRoAt inPtr pm mR)
    (hmem : s.dmem =⋆
      ((NurbsSsiPatchSlot loPtr ⋆ NurbsSsiPatchSlot hiPtr ⋆
        NurbsSsiBox3Slot boxPtr ⋆ NurbsSsiBox3Slot (boxPtr + 64#64)) ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepNurbsSsiImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let loP := nurbsSsiSubdivideHalf pm splitDir false
      let hiP := nurbsSsiSubdivideHalf pm splitDir true
      (st'.data.dmem =⋆
        ((NurbsSsiPatchWrittenAt loPtr loP ⋆ NurbsSsiPatchWrittenAt hiPtr hiP ⋆
          NurbsSsiBox3At boxPtr (nurbsSsiPatchAABB loP) ⋆
          NurbsSsiBox3At (boxPtr + 64#64) (nurbsSsiPatchAABB hiP)) ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
        nurbsSsiPatchEvalCReal loP u v =
          (if splitDir = 0 then nurbsSsiPatchEvalCReal pm (u / 2) v
           else nurbsSsiPatchEvalCReal pm u (v / 2)) ∧
        nurbsSsiPatchEvalCReal hiP u v =
          (if splitDir = 0 then nurbsSsiPatchEvalCReal pm ((1 + u) / 2) v
           else nurbsSsiPatchEvalCReal pm u ((1 + v) / 2)) ∧
        InBox3 (nurbsSsiPatchEvalCReal loP u v) (nurbsSsiBoxToRat (nurbsSsiPatchAABB loP)) ∧
        InBox3 (nurbsSsiPatchEvalCReal hiP u v) (nurbsSsiBoxToRat (nurbsSsiPatchAABB hiP)) := by
  have hmemFn : (⟨"brep_nurbs_subdivide_patch_uv", nativeSig nsArgsSubdiv, [i64],
      brep_nurbs_subdivide_patch_uv.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_subdivide_patch_uv ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => nurbsSsiSubdividePatchUv_nativeSpec hInNe hLoNe hHiNe hBoxNe hDir hValid hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hMath⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hMath⟩

/-- **[EXPORT 4 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact 4-quadrant rational NURBS revolution patches in memory, exact radial distance
`r(v)²`, and watertight seam sharing across all 4 quadrants in `CReal³`! -/
theorem nurbsSsi_x64_revolve_curve_patch_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {fPtr profPtr outPtr : BitVec 64} {frame : VkabSurfModel}
    {prof : List NurbsSsiCtrlPtModel} {degV : Nat} {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? "brep_nurbs_revolve_curve_patch" = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = fPtr) (ha1 : s.regs.get64 .rsi = profPtr)
    (ha2 : s.regs.get64 .rdx = BitVec.ofNat 64 degV) (ha3 : s.regs.get64 .rcx = outPtr)
    (hstack : x64BenchAbi.stackPre s ra)
    (hFNe : fPtr ≠ 0#64) (hPNe : profPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hFr : NurbsSsiFrameValid frame 1024 16384) (hPr : NurbsSsiProfileValid prof degV)
    (hRo : ∀ mR, R mR → NurbsSsiSurfRoAt fPtr frame mR ∧ NurbsSsiProfileRoAt profPtr prof degV mR)
    (hmem : s.dmem =⋆
      (NurbsSsiSlotArray 528 NurbsSsiPatchSlot outPtr 4 ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepNurbsSsiImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      (st'.data.dmem =⋆
        ((NurbsSsiPatchWrittenAt outPtr (nurbsSsiRevolveQuad frame prof degV 0) ⋆
          NurbsSsiPatchWrittenAt (outPtr + 528#64) (nurbsSsiRevolveQuad frame prof degV 1) ⋆
          NurbsSsiPatchWrittenAt (outPtr + 1056#64) (nurbsSsiRevolveQuad frame prof degV 2) ⋆
          NurbsSsiPatchWrittenAt (outPtr + 1584#64) (nurbsSsiRevolveQuad frame prof degV 3)) ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (∀ q, q < 4 → ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
        let Q := nurbsSsiRevolveQuad frame prof degV q
        let (r, _) := nurbsSsiProfileEvalCReal prof degV v
        nurbsSsiAxisRadialDistSq frame (nurbsSsiPatchEvalCReal Q u v) = r * r) ∧
      (∀ q, q < 4 → ∀ v : CReal, (0 : CReal) ≤ v → v ≤ 1 →
        nurbsSsiPatchEvalCReal (nurbsSsiRevolveQuad frame prof degV q) 1 v =
        nurbsSsiPatchEvalCReal (nurbsSsiRevolveQuad frame prof degV ((q + 1) % 4)) 0 v) := by
  have hmemFn : (⟨"brep_nurbs_revolve_curve_patch", nativeSig nsArgsRevolve, [i64],
      brep_nurbs_revolve_curve_patch.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_revolve_curve_patch ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64_ns_argsIn_4 ha0 ha1 ha2 ha3) hstack hmem
    (fun _ hm => nurbsSsiRevolveCurvePatch_nativeSpec hFNe hPNe hOutNe hFr hPr hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hRad, hSeam⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hRad, hSeam⟩

/-- **[EXPORT 5 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact classification code in memory, and zero-false-pruning soundness in `CReal³`! -/
theorem nurbsSsi_x64_analytic_hull_prune_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {sPtr pPtr outPtr : BitVec 64} {sf : VkabSurfModel} {pm : NurbsSsiPatchModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? "brep_nurbs_analytic_hull_prune" = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = sPtr) (ha1 : s.regs.get64 .rsi = pPtr)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hSNe : sPtr ≠ 0#64) (hPNe : pPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hS : NurbsSsiAnalyticSurfValid sf) (hP : NurbsSsiPatchValid pm 4096 64)
    (hRo : ∀ mR, R mR → NurbsSsiSurfRoAt sPtr sf mR ∧ NurbsSsiPatchRoAt pPtr pm mR)
    (hmem : s.dmem =⋆ (NurbsSsiWord64Slots outPtr 1 ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepNurbsSsiImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      (st'.data.dmem =⋆
        (cell64 outPtr (BitVec.ofInt 64 (nurbsSsiAnalyticPrune sf pm)) ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
        (nurbsSsiAnalyticPrune sf pm = nurbsSsiPrunePos →
          (0 : CReal) < nurbsSsiSurfEvalCReal sf (nurbsSsiPatchEvalCReal pm u v)) ∧
        (nurbsSsiAnalyticPrune sf pm = nurbsSsiPruneNeg →
          nurbsSsiSurfEvalCReal sf (nurbsSsiPatchEvalCReal pm u v) < (0 : CReal)) := by
  have hmemFn : (⟨"brep_nurbs_analytic_hull_prune", nativeSig nsArgs3, [i64],
      brep_nurbs_analytic_hull_prune.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_analytic_hull_prune ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => nurbsSsiAnalyticHullPrune_nativeSpec hSNe hPNe hOutNe hS hP hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hSound⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩, hSound⟩

/-- **[EXPORT 6 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact pair status & axis in memory, AND `DISJOINT` / `TRANSVERSE` `CReal³` proofs! -/
theorem nurbsSsi_x64_patch_pair_prune_and_cone_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {p1Ptr p2Ptr outPtr : BitVec 64} {p1 p2 : NurbsSsiPatchModel}
    {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? "brep_nurbs_patch_pair_prune_and_cone" = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = p1Ptr) (ha1 : s.regs.get64 .rsi = p2Ptr)
    (ha2 : s.regs.get64 .rdx = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (h1Ne : p1Ptr ≠ 0#64) (h2Ne : p2Ptr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (h1 : NurbsSsiPatchValid p1 4096 64) (h2 : NurbsSsiPatchValid p2 4096 64)
    (hRo : ∀ mR, R mR → NurbsSsiPatchRoAt p1Ptr p1 mR ∧ NurbsSsiPatchRoAt p2Ptr p2 mR)
    (hmem : s.dmem =⋆ (NurbsSsiPairOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepNurbsSsiImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := nurbsSsiPatchPairGate p1 p2
      (st'.data.dmem =⋆
        (NurbsSsiPairOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (o.status = nurbsSsiPairDisjoint →
        ∀ u1 v1 u2 v2 : CReal, (0 : CReal) ≤ u1 → u1 ≤ 1 → (0 : CReal) ≤ v1 → v1 ≤ 1 →
          (0 : CReal) ≤ u2 → u2 ≤ 1 → (0 : CReal) ≤ v2 → v2 ≤ 1 →
          nurbsSsiPatchEvalCReal p1 u1 v1 ≠ nurbsSsiPatchEvalCReal p2 u2 v2) ∧
      (o.status = nurbsSsiPairTransverse →
        ∀ u1 v1 u2 v2 : CReal, (0 : CReal) ≤ u1 → u1 ≤ 1 → (0 : CReal) ≤ v1 → v1 ≤ 1 →
          (0 : CReal) ≤ u2 → u2 ≤ 1 → (0 : CReal) ≤ v2 → v2 ≤ 1 →
          let n1 := nurbsSsiPatchNormalCReal p1 u1 v1
          let n2 := nurbsSsiPatchNormalCReal p2 u2 v2
          (n1.2.1 * n2.2.2 - n1.2.2 * n2.2.1,
           n1.2.2 * n2.1 - n1.1 * n2.2.2,
           n1.1 * n2.2.1 - n1.2.1 * n2.1) ≠ (0, 0, 0)) := by
  have hmemFn : (⟨"brep_nurbs_patch_pair_prune_and_cone", nativeSig nsArgs3, [i64],
      brep_nurbs_patch_pair_prune_and_cone.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_patch_pair_prune_and_cone ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hmem
    (fun _ hm => nurbsSsiPatchPairPruneAndCone_nativeSpec h1Ne h2Ne hOutNe h1 h2 hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hDisj, hTrans⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hDisj, hTrans⟩

/-- **[EXPORT 7 x86-64 Total Correctness]** Unconditional Intel XED `ByteSteps` termination with
`rax = 1#64`, exact Krawczyk certification output in memory, `NO_HIT` sound for all `t > 0`, and
`UNIQUE_HIT` certifying a **UNIQUE** transverse intersection `(u*, v*, t*) ∈ box` in `CReal³`! -/
theorem nurbsSsi_x64_ray_patch_krawczyk_cert_total
    {baseAddr ra : Int64} {off : Nat} {s : _root_.MachineData}
    {rPtr pPtr bPtr hPtr outPtr : BitVec 64} {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {R R_caller : Mem 64 → Prop}
    (hfit : baseAddr.toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64)
    (hent : brepNurbsSsiImg.entry? "brep_nurbs_ray_patch_krawczyk_cert" = some off)
    (hra : RaOutsideImage baseAddr brepNurbsSsiImg.text.size ra)
    (ha0 : s.regs.get64 .rdi = rPtr) (ha1 : s.regs.get64 .rsi = pPtr)
    (ha2 : s.regs.get64 .rdx = bPtr) (ha3 : s.regs.get64 .rcx = hPtr)
    (ha4 : s.regs.get64 .r8 = outPtr) (hstack : x64BenchAbi.stackPre s ra)
    (hRNe : rPtr ≠ 0#64) (hPNe : pPtr ≠ 0#64) (hBNe : bPtr ≠ 0#64)
    (hHNe : hPtr ≠ 0#64) (hOutNe : outPtr ≠ 0#64)
    (hP : NurbsSsiPatchValid pm 256 16) (hIn : NurbsSsiRayInputsValid ray box hint)
    (hRo : ∀ mR, R mR → NurbsSsiRayRoAt rPtr ray mR ∧ NurbsSsiPatchRoAt pPtr pm mR ∧
      NurbsSsiRayBoxRoAt bPtr box mR ∧ NurbsSsiHintRoAt hPtr hint mR)
    (hmem : s.dmem =⋆ (NurbsSsiRayOutSlot outPtr ⋆ R) ⋆
      x64BenchAbi.entryFrame s ra 4096 ⋆ R_caller) :
    ∃ st' : _root_.MachineState,
      ByteSteps brepNurbsSsiImg baseAddr ⟨s, baseAddr + Int64.ofNat off⟩ st' ∧
      st'.pc = ra ∧ st'.data.regs.get64 .rax = 1#64 ∧
      let o := nurbsSsiRayKrawczyk ray pm box hint
      (st'.data.dmem =⋆
        (NurbsSsiRayOutAt outPtr o ⋆ R) ⋆
        x64BenchAbi.exitFrame s 4096 ⋆ R_caller) ∧
      (o.status = nurbsSsiRayNoHit →
        ∀ u v t : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 → (0 : CReal) < t →
          nurbsSsiPatchEvalCReal pm u v ≠ nurbsSsiRayEvalCReal ray t) ∧
      (o.status = nurbsSsiRayUniqueHit →
        ∃ u v t : CReal,
          NurbsSsiInRayBoxCReal box u v t ∧ (0 : CReal) < t ∧
          nurbsSsiPatchEvalCReal pm u v = nurbsSsiRayEvalCReal ray t ∧
          nurbsSsiRayJacDetCReal ray pm u v t ≠ 0 ∧
          ∀ u' v' t' : CReal,
            NurbsSsiInRayBoxCReal box u' v' t' →
            nurbsSsiPatchEvalCReal pm u' v' = nurbsSsiRayEvalCReal ray t' →
            u' = u ∧ v' = v ∧ t' = t) := by
  have hmemFn : (⟨"brep_nurbs_ray_patch_krawczyk_cert", nativeSig nsArgs5, [i64],
      brep_nurbs_ray_patch_krawczyk_cert.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_ray_patch_krawczyk_cert ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_5 ha0 ha1 ha2 ha3 ha4) hstack hmem
    (fun _ hm => nurbsSsiRayPatchKrawczykCert_nativeSpec
      hRNe hPNe hBNe hHNe hOutNe hP hIn hm hRo)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp hMem'
  obtain ⟨m1, mE, huE, hdjE, ⟨hRc1, hOut, hNoHit, hUniq⟩, hmE⟩ := sep_iff.mp h12
  exact ⟨st', hsteps, hpc, hRc1,
    sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mE, huE, hdjE, hOut, hmE⟩, hmR⟩,
    hNoHit, hUniq⟩

/-- **Concrete `rax = 1#64` Non-Vacuity SysV x86-64 `ByteSteps` Witness (`brepNurbsSsiImg`):**
Executes `brep_nurbs_analytic_hull_prune` on concrete Cylinder `witNsCyl` (`r1 = 10`) × rational
NURBS patch `witNsPatch` (`x ∈ [12, 16]`, weights `1,1,1,2`) from a concrete x86-64 machine state,
proving termination at `0x1234`, `rax = 1#64`, and strict positivity everywhere in `CReal³`! -/
theorem nurbsSsi_x64_analytic_hull_prune_cyl_witness :
    ∃ (off : Nat) (s : _root_.MachineData) (st' : _root_.MachineState),
      brepNurbsSsiImg.entry? "brep_nurbs_analytic_hull_prune" = some off ∧
      off < brepNurbsSsiImg.text.size ∧
      x64BenchAbi.stackPre s (0x1234 : Int64) ∧
      ByteSteps brepNurbsSsiImg 0x400000 ⟨s, (0x400000 : Int64) + Int64.ofNat off⟩ st' ∧
      st'.pc = (0x1234 : Int64) ∧ st'.data.regs.get64 .rax = 1#64 ∧
      ∀ u v : CReal, (0 : CReal) ≤ u → u ≤ 1 → (0 : CReal) ≤ v → v ≤ 1 →
        (0 : CReal) < nurbsSsiSurfEvalCReal witNsCyl (nurbsSsiPatchEvalCReal witNsPatch u v) := by
  obtain ⟨off, hent, hoff⟩ :=
    brepNurbsSsiImg_ok.entry_ok "brep_nurbs_analytic_hull_prune" (by decide)
  have hfit : (0x400000 : Int64).toUInt64.toNat + brepNurbsSsiImg.text.size < 2 ^ 64 := by
    have hsz := brepNurbsSsiImg_ok.size_lt
    rw [show (0x400000 : Int64).toUInt64.toNat = 0x400000 from rfl]; omega
  have hra : RaOutsideImage 0x400000 brepNurbsSsiImg.text.size 0x1234 := Or.inl (by decide)
  have hplen : witNsPrunePayload.length ≤ maxNativeArenaBytes := by
    rw [witNsPrunePayload_length]; unfold maxNativeArenaBytes; decide
  obtain ⟨s, R', hstack, ha0, ha1, ha2, _, _, _, hm4096⟩ :=
    x64_ns_exists_init_4096 witNsPrunePayload hplen
      0x20010#64 (0x20010#64 + 128#64) (0x20010#64 + 656#64) 0#64 0#64 0#64
  have hmemFn : (⟨"brep_nurbs_analytic_hull_prune", nativeSig nsArgs3, [i64],
      brep_nurbs_analytic_hull_prune.body⟩ : Fn) ∈ brepNurbsSsiUnit.mod.fns := by
    change brep_nurbs_analytic_hull_prune ∈ brepNurbsSsiMod.fns
    simp [brepNurbsSsiMod, brepNurbsSsi_fns]
  have hWit := witNsPrune_nativeSpec_ok 0x20010#64 (Or.inl rfl)
  have hev := x64_ns_byteStep_of_nativeSpec hmemFn hfit hent hra
    (x64BenchAbi.argsIn_3 ha0 ha1 ha2) hstack hm4096
    (fun m hm => by rw [← hm]; exact hWit)
  obtain ⟨st', hsteps, hpc, _, _, hMem'⟩ := byte_eventually_exists_steps hev
  obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp hMem'
  obtain ⟨_, _, _, _, ⟨hRc1, _, hPos⟩, _⟩ := sep_iff.mp h12
  exact ⟨off, s, st', hent, hoff, hstack, hsteps, hpc, hRc1, hPos⟩

#assert_std3 nurbsSsi_x64_eval_rat_curve_total
#assert_std3 nurbsSsi_x64_knot_insert_curve_total
#assert_std3 nurbsSsi_x64_subdivide_patch_uv_total
#assert_std3 nurbsSsi_x64_revolve_curve_patch_total
#assert_std3 nurbsSsi_x64_analytic_hull_prune_total
#assert_std3 nurbsSsi_x64_patch_pair_prune_and_cone_total
#assert_std3 nurbsSsi_x64_ray_patch_krawczyk_cert_total
#assert_std3 nurbsSsi_x64_analytic_hull_prune_cyl_witness

end

end LeanQbe.T.Examples.BRep.Amd64.NativeBRepNurbsSsiSoundness
