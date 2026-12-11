/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Examples.Cec.KissatLink
public import LeanQbe.T.Examples.Cec.Proofs.FullNv
public import LeanQbe.T.Examples.Cec.Seq.AigerMiter
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Det.InlineDet

/-!
# Arch-Free Verified CEC v2 Combinational Checker (`LeanQbe.T.Examples.Native.CecProc`)

Portable, ISA-free (`0` Amd64 / Arm64 imports, `0` Build cert imports, `<= std3`) QBE-IR
`CEC2`/`CEH2` combinational equivalence checker (`cec_check_bytes`) packaged once as a `QbeUnit`,
`InterpRealization`, and `NativeProc`, plus a pure-Lean combinational circuit equivalence API:

- `cecUnit`: verified `520`-function `QbeUnit` over `cecPlanLinkedMod` (`0` externs, `0` exits),
  ready for `byte-cec` native `Realization byteSem cecUnit` snapping with zero API changes.
- `cecInterpRealization`: `@[interp_realization]` certified `InterpRealization cecUnit`, plus
  sharded constructor `cecInterpRealizationOfChunks`.
- `cecAbi`, `cecDom`, `cecPost`: single arch-free 6-arg C ABI (`prob`, `hints`, mutable `work`),
  length-only domain (`nativeArenaDom`), and dual-verdict postcondition (`20#64 → MiterEquiv`,
  `10#64 → MiterNonEquiv`, `rc ∈ {20, 10, 0}`).
- `cec_callSpec`, `cecProc_sound`, `cecProc`, `cecProcKitten`: proved once at the QBE-IR level
  from `cecPlanLinked_moduleOk` + `cecLinkedEnvOf_cecCheckBytesSpec` (`0` new C0 proofs).
- Interpreter & `NativeProc.Returns` bridges (`cec_interp_returns`, `cec_interpBA_returns`,
  `cec_interpKernel_returns`, `cec_interpReal_returns`, `cecProc_consistent`,
  `cecProc_exists_returns`).
- Combinational AIG equivalence API (`combMiterAig`, `combMiterProb`, `checkProbWf`,
  `checkCombPairWf`, `aig_equiv_of_cec_returns`, `aig_litEquiv_of_cec_returns`, `cecProveEquiv`,
  `cecProveEquivOfPost`, `cecProveEquivOfSized`, `cecProveEquivOfInterpBA`, `cecProveNonEquiv`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.CecProc

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Seq

/-! ## 1. Verified `QbeUnit`, `InterpRealization`, ABI, Domain & Postcondition -/

/-- Verified QBE unit for closed plan-inlined CEC v2 (`520` fns, `0` externs, `0` exits). -/
@[expose] public def cecUnit : QbeUnit where
  mod := cecPlanLinkedMod
  env := cecPlanLinkedEnv
  modOk := cecPlanLinked_moduleOk

/-- `cecUnit` has zero externs (definitionally closed). -/
public theorem cecUnit_externs : cecUnit.mod.externs = [] := rfl

/-- `cecUnit` has zero abnormal exits. -/
public theorem cecUnit_exits : cecUnit.mod.exits = [] := rfl

private theorem cecPlanLinkedMod_noStackAlloc : cecPlanLinkedMod.noStackAlloc = true := by
  have hKwf : ∀ fn ∈ kissatModule.fns, fn.Wf := fun fn hfn =>
    cecLinked_uninl_moduleOk.wf_mem (List.mem_append_left _ (List.mem_append_left _ hfn))
  have hKDet : kissatModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet hKwf (by t_kernel_rfl)
  have hKPlan : (kissatModule.inlinePlan fullPlan).noStackAlloc = true :=
    (ModuleNoStackAlloc.of_opsDet (Module.inlinePlan_opsDet fullPlan hKwf hKDet)).noStackAlloc
  have hBb : LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.noStackAlloc = true :=
    (ModuleNoStackAlloc.of_opsDet (Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecPlanLinked_moduleOk.wf_mem
        (List.mem_append_left _ (List.mem_append_right _ hfn))) (by t_kernel_rfl))).noStackAlloc
  have hCec : LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.noStackAlloc = true :=
    (ModuleNoStackAlloc.of_opsDet (Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecPlanLinked_moduleOk.wf_mem
        (List.mem_append_right _ hfn)) (by t_kernel_rfl))).noStackAlloc
  simp only [cecPlanLinkedMod, cecLinkedModOf, cecKbCoreModOf, Module.link,
    Module.noStackAlloc, List.all_append, Bool.and_eq_true]
  exact ⟨⟨hKPlan, hBb⟩, hCec⟩

/-- `cecPlanLinkedMod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance : ModuleNoStackAlloc cecPlanLinkedMod := ⟨cecPlanLinkedMod_noStackAlloc⟩

/-- `cecUnit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance : ModuleNoStackAlloc cecUnit.mod := ⟨cecPlanLinkedMod_noStackAlloc⟩

/-- Certified interpreter realization of `cecUnit` (`0` externs, `<= std3`), registered for
automatic `runExec` discovery via `@[interp_realization]`. -/
@[expose, interp_realization] public def cecInterpRealization : InterpRealization cecUnit :=
  InterpRealization.ofUnit cecUnit cecUnit_externs

/-- Sharded `InterpRealization.ofFnChunks` constructor for pre-materialized `cecUnit` slices. -/
@[expose] public def cecInterpRealizationOfChunks (flatNat : Nat)
    (chunks : List (List Fn × ByteChunk))
    (hpart : (chunks.map Prod.fst).flatten = cecUnit.mod.fns)
    (hslices : ∀ p ∈ chunks, encodeFnSliceChunk p.1 = p.2)
    (hflat : flatNat = combineFnSliceChunks cecUnit.mod.fns.length (chunks.map Prod.snd)) :
    InterpRealization cecUnit :=
  InterpRealization.ofFnChunks cecUnit flatNat cecUnit_externs chunks hpart hslices hflat

/-- Small scratch workspace preset (`640` B, Tier-0 strash / `CEX_PI` smoke checks). -/
@[expose] public def cecWorkCapSmoke : Nat := 640

/-- Default scratch workspace preset (`16 KiB`). -/
@[expose] public def cecWorkCapDefault : Nat := 16384

/-- Tier-1 Kitten scratch workspace preset (`1 MiB`, `≥ CEC_KITTEN_MIN_AVAIL = 512 KiB`). -/
@[expose] public def cecWorkCapKitten : Nat := 0x100000

/-- Full Tier-2 Kissat scratch workspace preset (`64 MiB`). -/
@[expose] public def cecWorkCapSolver : Nat := 0x4000000

/-- Byte-buffer C ABI for `cec_check_bytes(prob_ptr, prob_len, hints_ptr, hints_len, work_ptr,
work_cap)` with zero-initialized mutable scratch `#[workCap]` and `outs := #[]`. -/
@[expose] public def cecAbi (workCap : Nat := cecWorkCapDefault) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[workCap]

/-- Decidable length-only input domain for `cec_check_bytes` (`prob`, `hints`, total arena
`≤ maxNativeArenaBytes`). Definitionally `nativeArenaDom` for kernel-fast `runExec`. -/
@[expose] public def cecDom (workCap : Nat := cecWorkCapDefault) : NativeDom :=
  nativeArenaDom (cecAbi workCap) maxNativeArenaBytes

/-- Dual-verdict soundness postcondition: return code lies in `{20, 10, 0}`, `20#64` certifies
`MiterEquiv` on the parsed `CEC2` input `ins[0]`, and `10#64` certifies `MiterNonEquiv`. -/
@[expose] public def cecPost : NativePost := fun ins obs =>
  (obs.rc = cecAccept64 ∨ obs.rc = cecSat64 ∨ obs.rc = cecReject64) ∧
  (obs.rc = cecAccept64 → (h : 0 < ins.size) →
    ∃ p : CecProb, parseCecProb ins[0] = some p ∧ MiterEquiv p.toMiter) ∧
  (obs.rc = cecSat64 → (h : 0 < ins.size) →
    ∃ p : CecProb, parseCecProb ins[0] = some p ∧ MiterNonEquiv p.toMiter)

/-! ## 2. Arch-Free `QbeCallSpec`, `NativeProc`, Consistency & Totality -/

private theorem bv64_ofNat_toNat_cec {n : Nat} (hn : n < 2 ^ 64) :
    n = (BitVec.ofNat 64 n).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem cec_sizedInputs_pair (a b : SizedBytes) :
    sizedInputs #[a, b] = #[a.toList, b.toList] := by
  apply Array.ext'
  simp only [sizedInputs, Array.toList_map, List.map_cons, List.map_nil]

/-- Arch-free `QbeCallSpec` proof for `cec_check_bytes` at any scratch length `workCap`,
derived directly from `cecPlanLinked_moduleOk` and `cecLinkedEnvOf_cecCheckBytesSpec` (`0` new C0
proofs). -/
public theorem cec_callSpec (workCap : Nat := cecWorkCapDefault) :
    QbeCallSpec cecUnit "cec_check_bytes" (cecAbi workCap) (cecDom workCap) cecPost := by
  refine ⟨LeanQbe.T.Examples.Cec.Src.Driver.cec_check_bytes_body, ?_, rfl, fun _ h => h, ?_⟩
  · dsimp only [cecUnit, nativeSig, cecAbi, NativeAbi.ofArgs, List.toList_toArray, List.map]
    exact cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (cecAbi workCap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (cecAbi workCap).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hwfAbi : (cecAbi workCap).wellFormed ins.size = true :=
    NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp only [NativeAbi.wellFormed, cecAbi, NativeAbi.ofArgs, List.toList_toArray,
      List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hwfAbi
    omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, _⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by
    change scrBufs.length = #[workCap].size at hscrLen; exact hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · cases hinLen2
  · cases hinLen2; contradiction
  · rcases scrBufs with _ | ⟨⟨p2, b2⟩, scrRest⟩
    · cases hscrLen1
    · rcases scrRest with _ | ⟨_, _⟩
      · have hnw0 : p0.toNat + b0.length < 2 ^ 64 := hnwi (p0, b0) List.mem_cons_self
        have hnw1 : p1.toNat + b1.length < 2 ^ 64 :=
          hnwi (p1, b1) (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnw2 : p2.toNat + b2.length < 2 ^ 64 := hnws (p2, b2) List.mem_cons_self
        have hplen : b0.length = (BitVec.ofNat 64 b0.length).toNat :=
          bv64_ofNat_toNat_cec (by omega)
        have hhlen : b1.length = (BitVec.ofNat 64 b1.length).toNat :=
          bv64_ofNat_toNat_cec (by omega)
        have hwlen : b2.length = (BitVec.ofNat 64 b2.length).toNat :=
          bv64_ofNat_toNat_cec (by omega)
        have hm' : (bytesMem p0 b0 ⋆ bytesMem p1 b1 ⋆ bytesMem p2 b2 ⋆ arenaMem inRest) m := by
          dsimp only [arenaMem] at hm; rw [Std.ExtHashMap.sep_emp] at hm
          have hassoc :
              ((Eq (b0.At p0) ⋆ (Eq (b1.At p1) ⋆ arenaMem inRest)) ⋆ Eq (b2.At p2)) =
              (bytesMem p0 b0 ⋆ bytesMem p1 b1 ⋆ bytesMem p2 b2 ⋆ arenaMem inRest) := by
            rw [← bytesMem_eq_At p0 b0 (by omega), ← bytesMem_eq_At p1 b1 (by omega),
              ← bytesMem_eq_At p2 b2 (by omega)]
            rw [sep_assoc (bytesMem p0 b0), sep_assoc (bytesMem p1 b1),
              sep_comm (arenaMem inRest) (bytesMem p2 b2)]
            simp only [sep_assoc]
          exact sep_cast hm hassoc
        obtain ⟨pre, post, hsplit⟩ :=
          List.append_of_mem (cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan))
        exact (cecUnit.modOk.fnsOk pre cecCheckBytesFn post hsplit).2.2 _ m _ _
          (cecLinkedEnvOf_cecCheckBytesSpec (kissatModule.inlinePlan fullPlan)
            ⟨b0, b1, b2, arenaMem inRest, hplen, hhlen, hwlen, hm',
              fun res _ _ _ hrc h20 h10 _ =>
                ⟨#[], ArenaReadsOuts.empty, hrc,
                  fun hacc hpos => by
                    have hb0 : b0 = ins[0] := hinEq 0 hpos
                    rw [← hb0]; exact h20 hacc,
                  fun hsat hpos => by
                    have hb0 : b0 = ins[0] := hinEq 0 hpos
                    rw [← hb0]; exact h10 hsat⟩⟩)
      · simp only [List.length_cons] at hscrLen1; omega

/-- Alias for `cec_callSpec`: QBE-level soundness contract of `cecProc`. -/
public theorem cecProc_sound (workCap : Nat := cecWorkCapDefault) :
    QbeCallSpec cecUnit "cec_check_bytes" (cecAbi workCap) (cecDom workCap) cecPost :=
  cec_callSpec workCap

/-- Arch-free `NativeProc` for `cec_check_bytes` with scratch capacity `workCap`. -/
@[expose] public def cecProc (workCap : Nat := cecWorkCapDefault) : NativeProc where
  unit := cecUnit
  fn := "cec_check_bytes"
  abi := cecAbi workCap
  dom := cecDom workCap
  post := cecPost
  spec := cec_callSpec workCap

/-- `(cecProc workCap).unit.mod` contains no `Expr.stackalloc` nodes (`<= std3`). -/
public instance (workCap : Nat) : ModuleNoStackAlloc (cecProc workCap).unit.mod :=
  ⟨cecPlanLinkedMod_noStackAlloc⟩

/-- Convenience `NativeProc` pre-configured with `1 MiB` Kitten-enabled scratch capacity. -/
@[expose] public def cecProcKitten : NativeProc :=
  cecProc cecWorkCapKitten

/-- Domain validity helper for any `(probBs, hintsBs)` pair fitting inside `maxNativeArenaBytes`. -/
public theorem cecDom_of_len_le {w : Nat} {probBs hintsBs : List UInt8}
    (hle : probBs.length + hintsBs.length + w ≤ maxNativeArenaBytes) :
    cecDom w #[probBs, hintsBs] = true := by
  simp only [cecDom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp only [NativeAbi.wellFormed, NativeAbi.outsWellFormed, cecAbi, NativeAbi.ofArgs,
      List.toList_toArray, List.size_toArray, List.all_cons, List.all_nil,
      List.length_cons, List.length_nil, Bool.and_eq_true, decide_eq_true_eq]
    decide
  · simp only [cecAbi, NativeAbi.ofArgs, List.toList_toArray, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

private theorem u32sLE_length_cec (xs : List Nat) : (u32sLE xs).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold u32sLE at ih ⊢
    rw [List.flatMap_cons, List.length_append, show (u32LE x).length = 4 from rfl, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm 4]

private theorem flatMap_pair_length (xs : List (Nat × Nat)) :
    (xs.flatMap fun p => [p.1, p.2]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil, Nat.mul_succ, Nat.add_comm 2]

/-- Exact byte length of `encodeCecProbOf p` (`20 + 8 * nGates + 8 * nOut`), avoiding list
reduction when discharging arena domain bounds in Lean proofs. -/
public theorem encodeCecProbOf_length (p : CecProb) :
    (encodeCecProbOf p).length = 20 + 8 * p.orig.nodes.size + 8 * p.outs.length := by
  unfold encodeCecProbOf encodeCecProb
  simp only [List.length_append, u32sLE_length_cec, flatMap_pair_length, List.length_map,
    Array.length_toList, List.length_cons, List.length_nil]
  omega

/-- O(1) domain validity helper for canonically encoded `encodeCecProbOf p` inputs. -/
public theorem cecDom_encode_of_le {w : Nat} {p : CecProb} {hintsBs : List UInt8}
    (hle : 20 + 8 * p.orig.nodes.size + 8 * p.outs.length + hintsBs.length + w ≤
      maxNativeArenaBytes) :
    cecDom w #[encodeCecProbOf p, hintsBs] = true :=
  cecDom_of_len_le (by rw [encodeCecProbOf_length]; exact hle)

/-- Domain validity of the concrete NV-1 accepting input pair (`nvProbBs`, `[]`). -/
public theorem cecDom_nvAccept : cecDom cecWorkCapSmoke #[nvProbBs, []] = true :=
  cecDom_of_len_le (by simp only [nvProbBs, cecWorkCapSmoke, maxNativeArenaBytes,
    List.length_cons, List.length_nil]; omega)

/-- Domain validity of the concrete NV-1 counterexample pair (`nvBadProbBs`, `nvCexHintsBs`). -/
public theorem cecDom_nvCex : cecDom cecWorkCapSmoke #[nvBadProbBs, nvCexHintsBs] = true :=
  cecDom_of_len_le (by simp only [nvBadProbBs, nvCexHintsBs, cecWorkCapSmoke, maxNativeArenaBytes,
    List.length_cons, List.length_nil]; omega)

/-- Machine-free consistency of `cecProc`: no contract on an admitted input is vacuous. -/
public theorem cecProc_consistent {workCap : Nat} {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ¬ QbeCallSpec cecUnit "cec_check_bytes" (cecAbi workCap) (cecDom workCap) (fun _ _ => False) ∧
    ¬ QbeCallSpec cecUnit "cec_check_bytes" (cecAbi workCap) (cecDom workCap)
      (fun ins' _ => ins' ≠ ins) :=
  nativeProc_consistent_closed (P := cecProc workCap) cecUnit_externs hdom

/-- Machine-free totality of `cecProc`: every admitted input admits a `Returns` observation
satisfying `cecPost`. -/
public theorem cecProc_exists_returns {workCap : Nat} {ins : NativeInputs}
    (hdom : cecDom workCap ins = true) :
    ∃ obs, (cecProc workCap).Returns ins obs ∧ cecPost ins obs :=
  interpModule_exists_returns (P := cecProc workCap) cecUnit_externs hdom

/-! ## 3. Verified Interpreter Bridges (`Interp` / `InterpRealization` → `NativeProc.Returns`) -/

/-- Lift a spec-level `interpFlatCall` run of any `fm` refining `cecUnit.mod` to
`(cecProc workCap).Returns`. -/
public theorem cec_interp_returns {workCap fuel : Nat} {fm : FlatModule}
    (href : fm.Refines cecUnit.mod) {probBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecDom workCap #[probBs, hintsBs] = true)
    (hrun : interpFlatCall fm "cec_check_bytes" (cecAbi workCap) #[probBs, hintsBs] fuel =
      .ok obs) :
    (cecProc workCap).Returns #[probBs, hintsBs] obs :=
  interpFlatCall_returns (P := cecProc workCap) cecUnit_externs hdom hrun href

/-- Lift a compiled fast-VM `interpFlatCallBA` run of any `fm` refining `cecUnit.mod` to
`(cecProc workCap).Returns`. -/
public theorem cec_interpBA_returns {workCap fuel : Nat} {fm : FlatModule}
    (href : fm.Refines cecUnit.mod) {probBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecDom workCap #[probBs, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap)
      (inputsToByteArrays #[probBs, hintsBs]) fuel).toCallResult = .ok obs) :
    (cecProc workCap).Returns #[probBs, hintsBs] obs := by
  rw [interpFlatCallBA_eq_interpFlatCall] at hrun
  exact cec_interp_returns href hdom hrun

/-- Lift a kernel-reducible `interpFlatCallKernel` run of `fm` refining `cecUnit.mod` to
`(cecProc workCap).Returns`. -/
public theorem cec_interpKernel_returns {workCap fuel : Nat} {fm : FlatModule}
    (href : fm.Refines cecUnit.mod) {probBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecDom workCap #[probBs, hintsBs] = true)
    (hrun : interpFlatCallKernel fm "cec_check_bytes" (cecAbi workCap) #[probBs, hintsBs] fuel =
      .ok obs) :
    (cecProc workCap).Returns #[probBs, hintsBs] obs := by
  rw [interpFlatCallKernel_eq_interpFlatCall] at hrun
  exact cec_interp_returns href hdom hrun

/-- Lift a compiled `interpFlatCallBA` run over a decoded `InterpRealization cecUnit` directly
into `(cecProc workCap).Returns`. -/
public theorem cec_interpReal_returns {workCap fuel : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm)
    {probBs hintsBs : List UInt8} {obs : NativeObs}
    (hdom : cecDom workCap #[probBs, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap)
      (inputsToByteArrays #[probBs, hintsBs]) fuel).toCallResult = .ok obs) :
    (cecProc workCap).Returns #[probBs, hintsBs] obs := by
  rcases r.refines with ⟨fm', hdec', href'⟩
  rw [hdec] at hdec'
  cases hdec'
  exact cec_interpBA_returns href' hdom hrun

/-! ## 4. Direct `CecProb` / `SizedBytes` / Single-AIG Combinational Equivalence Bridges -/

/-- Extract `MiterEquiv p.toMiter` from `cecPost` returning `20#64` on parsed `CEC2` bytes. -/
public theorem miterEquiv_of_cecPost {probBs hintsBs : List UInt8} {outs : NativeOutputs}
    {p : CecProb} (hpost : cecPost #[probBs, hintsBs] ⟨cecAccept64, outs⟩)
    (hparse : parseCecProb probBs = some p) :
    MiterEquiv p.toMiter := by
  obtain ⟨p', hp', heq⟩ := hpost.2.1 rfl (Nat.zero_lt_succ 1)
  change parseCecProb probBs = some p' at hp'
  rw [hparse] at hp'
  cases hp'
  exact heq

/-- Extract `MiterNonEquiv p.toMiter` from `cecPost` returning `10#64` on parsed `CEC2` bytes. -/
public theorem miterNonEquiv_of_cecPost {probBs hintsBs : List UInt8} {outs : NativeOutputs}
    {p : CecProb} (hpost : cecPost #[probBs, hintsBs] ⟨cecSat64, outs⟩)
    (hparse : parseCecProb probBs = some p) :
    MiterNonEquiv p.toMiter := by
  obtain ⟨p', hp', hne⟩ := hpost.2.2 rfl (Nat.zero_lt_succ 1)
  change parseCecProb probBs = some p' at hp'
  rw [hparse] at hp'
  cases hp'
  exact hne

/-- Extract `MiterEquiv p.toMiter` from `(cecProc workCap).Returns` at `20#64`. -/
public theorem miterEquiv_of_cec_returns {workCap : Nat} {probBs hintsBs : List UInt8}
    {outs : NativeOutputs} {p : CecProb}
    (hret : (cecProc workCap).Returns #[probBs, hintsBs] ⟨cecAccept64, outs⟩)
    (hparse : parseCecProb probBs = some p) :
    MiterEquiv p.toMiter :=
  miterEquiv_of_cecPost (NativeProc.post_of_returns hret) hparse

/-- Extract `MiterNonEquiv p.toMiter` from `(cecProc workCap).Returns` at `10#64`. -/
public theorem miterNonEquiv_of_cec_returns {workCap : Nat} {probBs hintsBs : List UInt8}
    {outs : NativeOutputs} {p : CecProb}
    (hret : (cecProc workCap).Returns #[probBs, hintsBs] ⟨cecSat64, outs⟩)
    (hparse : parseCecProb probBs = some p) :
    MiterNonEquiv p.toMiter :=
  miterNonEquiv_of_cecPost (NativeProc.post_of_returns hret) hparse

/-- Extract `MiterEquiv p.toMiter` from `cecPost` on canonically encoded `encodeCecProbOf p`. -/
public theorem miterEquiv_of_cecPost_encode {p : CecProb} (hp : ProbWf p)
    {hintsBs : List UInt8} {outs : NativeOutputs}
    (hpost : cecPost #[encodeCecProbOf p, hintsBs] ⟨cecAccept64, outs⟩) :
    MiterEquiv p.toMiter :=
  miterEquiv_of_cecPost hpost (parseCecProb_encodeCecProbOf hp)

/-- Extract `MiterNonEquiv p.toMiter` from `cecPost` on canonically encoded `encodeCecProbOf p`. -/
public theorem miterNonEquiv_of_cecPost_encode {p : CecProb} (hp : ProbWf p)
    {hintsBs : List UInt8} {outs : NativeOutputs}
    (hpost : cecPost #[encodeCecProbOf p, hintsBs] ⟨cecSat64, outs⟩) :
    MiterNonEquiv p.toMiter :=
  miterNonEquiv_of_cecPost hpost (parseCecProb_encodeCecProbOf hp)

/-- `runExec`-facing `SizedBytes` bridge: `cecPost (sizedInputs #[sb0, sb1]) ⟨20#64, outs⟩`
closes `MiterEquiv p.toMiter` whenever `sb0.toList = encodeCecProbOf p`. -/
public theorem miterEquiv_of_cecPost_sized {p : CecProb} (hp : ProbWf p)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0.toList = encodeCecProbOf p)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, outs⟩) :
    MiterEquiv p.toMiter := by
  rw [cec_sizedInputs_pair, hsb0] at hpost
  exact miterEquiv_of_cecPost_encode hp hpost

/-- `runExec`-facing `SizedBytes` bridge directly from `(cecProc workCap).Returns` at `20#64`. -/
public theorem miterEquiv_of_cec_returns_sized {workCap : Nat} {p : CecProb} (hp : ProbWf p)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0.toList = encodeCecProbOf p)
    (hret : (cecProc workCap).Returns (sizedInputs #[sb0, sb1]) ⟨cecAccept64, outs⟩) :
    MiterEquiv p.toMiter :=
  miterEquiv_of_cecPost_sized hp hsb0 (NativeProc.post_of_returns hret)

/-- `runExec`-facing `SizedBytes` bridge for counterexamples (`10#64 → MiterNonEquiv`). -/
public theorem miterNonEquiv_of_cecPost_sized {p : CecProb} (hp : ProbWf p)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0.toList = encodeCecProbOf p)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecSat64, outs⟩) :
    MiterNonEquiv p.toMiter := by
  rw [cec_sizedInputs_pair, hsb0] at hpost
  exact miterNonEquiv_of_cecPost_encode hp hpost

/-- `runExec`-facing `SizedBytes` bridge directly from `(cecProc workCap).Returns` at `10#64`. -/
public theorem miterNonEquiv_of_cec_returns_sized {workCap : Nat} {p : CecProb} (hp : ProbWf p)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hsb0 : sb0.toList = encodeCecProbOf p)
    (hret : (cecProc workCap).Returns (sizedInputs #[sb0, sb1]) ⟨cecSat64, outs⟩) :
    MiterNonEquiv p.toMiter :=
  miterNonEquiv_of_cecPost_sized hp hsb0 (NativeProc.post_of_returns hret)

/-- Single-AIG multi-output equivalence directly from `(cecProc workCap).Returns` at `20#64`. -/
public theorem aig_equiv_of_cec_returns {workCap : Nat} {g : Aig}
    {outs : List (UInt32 × UInt32)} (hp : ProbWf ⟨g, outs⟩)
    {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns #[encodeCecProbOf ⟨g, outs⟩, hintsBs]
      ⟨cecAccept64, resOuts⟩) :
    ∀ ρ : Nat → Bool, ∀ q ∈ outs, g.evalLit ρ q.1 = g.evalLit ρ q.2 :=
  miterEquiv_of_cecPost_encode hp (NativeProc.post_of_returns hret)

/-- Single-AIG single-pair literal equivalence directly from `(cecProc workCap).Returns` at
`20#64`. -/
public theorem aig_litEquiv_of_cec_returns {workCap : Nat} {g : Aig} {lhs rhs : UInt32}
    (hp : ProbWf ⟨g, [(lhs, rhs)]⟩) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns #[encodeCecProbOf ⟨g, [(lhs, rhs)]⟩, hintsBs]
      ⟨cecAccept64, resOuts⟩) :
    ∀ ρ : Nat → Bool, g.evalLit ρ lhs = g.evalLit ρ rhs := fun ρ =>
  aig_equiv_of_cec_returns hp hret ρ (lhs, rhs) List.mem_cons_self

/-- Single-AIG single-pair literal equivalence from `runExec` `SizedBytes` `cecPost` at `20#64`. -/
public theorem aig_litEquiv_of_cecPost_sized {g : Aig} {lhs rhs : UInt32}
    (hp : ProbWf ⟨g, [(lhs, rhs)]⟩) {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (hsb0 : sb0.toList = encodeCecProbOf ⟨g, [(lhs, rhs)]⟩)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, resOuts⟩) :
    ∀ ρ : Nat → Bool, g.evalLit ρ lhs = g.evalLit ρ rhs := fun ρ =>
  miterEquiv_of_cecPost_sized hp hsb0 hpost ρ (lhs, rhs) List.mem_cons_self

/-- Single-AIG single-pair literal counterexample from `(cecProc workCap).Returns` at `10#64`. -/
public theorem aig_litNonEquiv_of_cec_returns {workCap : Nat} {g : Aig} {lhs rhs : UInt32}
    (hp : ProbWf ⟨g, [(lhs, rhs)]⟩) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns #[encodeCecProbOf ⟨g, [(lhs, rhs)]⟩, hintsBs]
      ⟨cecSat64, resOuts⟩) :
    ∃ ρ : Nat → Bool, g.evalLit ρ lhs ≠ g.evalLit ρ rhs := by
  obtain ⟨ρ, q, hq, hne⟩ := miterNonEquiv_of_cecPost_encode hp (NativeProc.post_of_returns hret)
  simp only [CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  exact ⟨ρ, hne⟩

/-! ## 5. Decidable `ProbWf` & Two-Circuit Combinational Miter Builder -/

/-- Structurally recursive topological well-formedness check over gate list `gs` starting at
gate index `idx` (reduces cleanly under kernel `decide`). -/
@[expose] public def checkAigWfList (nPi idx : Nat) : List (UInt32 × UInt32) → Bool
  | [] => true
  | gate :: rest =>
    let lim := nPi + 1 + idx
    decide ((gate.1 >>> 1).toNat < lim) && decide ((gate.2 >>> 1).toNat < lim) &&
      checkAigWfList nPi (idx + 1) rest

/-- Decidable topological well-formedness check for an `Aig`. -/
@[expose] public def checkAigWf (g : Aig) : Bool :=
  checkAigWfList g.A 0 g.nodes.toList

private theorem checkAigWfList_sound (nPi : Nat) :
    ∀ (idx : Nat) (gs : List (UInt32 × UInt32)),
      checkAigWfList nPi idx gs = true →
      ∀ k (hk : k < gs.length),
        (gs[k].1 >>> 1).toNat < nPi + 1 + (idx + k) ∧
        (gs[k].2 >>> 1).toNat < nPi + 1 + (idx + k)
  | _, [], _, _, hk => nomatch hk
  | idx, gate :: rest, h, 0, _ => by
    simp only [checkAigWfList, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | idx, gate :: rest, h, k + 1, hk => by
    simp only [checkAigWfList, Bool.and_eq_true, decide_eq_true_eq] at h
    have hrec := checkAigWfList_sound nPi (idx + 1) rest h.2 k (Nat.lt_of_succ_lt_succ hk)
    rw [Nat.add_right_comm idx 1 k] at hrec
    exact hrec

/-- Soundness of `checkAigWf`. -/
public theorem aigWf_of_checkAigWf {g : Aig} (h : checkAigWf g = true) : g.Wf := by
  intro i hi
  have h1 := checkAigWfList_sound g.A 0 g.nodes.toList h i (by rw [Array.length_toList]; exact hi)
  rw [Array.getElem_toList, Nat.zero_add] at h1
  exact h1

/-- Decidable well-formedness check for a `CecProb`. -/
@[expose] public def checkProbWf (p : CecProb) : Bool :=
  let origLen := p.orig.A + 1 + p.orig.nodes.size
  checkAigWf p.orig &&
  decide (origLen < cecMaxNodes) &&
  decide (1 ≤ p.outs.length) &&
  decide (p.outs.length ≤ cecMaxOut) &&
  p.outs.all fun q =>
    decide ((q.1 >>> 1).toNat < origLen) && decide ((q.2 >>> 1).toNat < origLen)

/-- Soundness of `checkProbWf` (`by decide` discharges `ProbWf p` on concrete circuits). -/
public theorem probWf_of_checkProbWf {p : CecProb} (h : checkProbWf p = true) : ProbWf p := by
  simp only [checkProbWf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hwf, hbd⟩, hne⟩, hle⟩, houts⟩
  exact ⟨aigWf_of_checkAigWf hwf, hbd, hne, hle, fun q hq => houts q hq⟩

/-- Shift an AIG literal's internal gate index (`> nPi`) by `+ shift`, leaving constant `0` and
primary inputs `1..nPi` unchanged. -/
@[expose] public def shiftAigLit (nPi shift : Nat) (l : UInt32) : UInt32 :=
  if (l >>> 1).toNat ≤ nPi then l
  else UInt32.ofNat (2 * ((l >>> 1).toNat + shift) + (l &&& 1).toNat)

/-- Merge two combinational AIGs `(g0, g1)` sharing primary inputs `1..g0.A` into one combined
AIG with `g0`'s gates followed by shifted copies of `g1`'s gates. -/
@[expose] public def combMiterAig (g0 g1 : Aig) : Aig where
  A := g0.A
  nodes := g0.nodes ++ g1.nodes.map fun gate =>
    (shiftAigLit g0.A g0.nodes.size gate.1, shiftAigLit g0.A g0.nodes.size gate.2)

/-- Build the `CEC2` combinational miter problem pairing `outs0` of `g0` against `outs1` of `g1`. -/
@[expose] public def combMiterProb (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : CecProb where
  orig := combMiterAig g0 g1
  outs := outs0.zip (outs1.map (shiftAigLit g0.A g0.nodes.size))

/-- Decidable well-formedness and bounds check for a two-AIG combinational equivalence pair. -/
@[expose] public def checkCombPairWf (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : Bool :=
  checkAigWf g0 && checkAigWf g1 &&
  (g0.A == g1.A) &&
  decide (g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes) &&
  decide (1 ≤ outs0.length) && decide (outs0.length ≤ cecMaxOut) &&
  (outs0.length == outs1.length) &&
  outs0.all (fun l => decide ((l >>> 1).toNat < g0.A + 1 + g0.nodes.size)) &&
  outs1.all (fun l => decide ((l >>> 1).toNat < g1.A + 1 + g1.nodes.size))

private theorem u32_and1_toNat_lt (l : UInt32) : (l &&& 1).toNat < 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  exact Nat.mod_lt _ (by decide)

private theorem u32_lsr1_ofNat_two_mul_add (n b : Nat) (hb : b < 2)
    (hfit : 2 * n + b < 2 ^ 32) :
    ((UInt32.ofNat (2 * n + b)) >>> 1).toNat = n := by
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfit,
    show (1 : UInt32).toNat = 1 from rfl, show 1 % 32 = 1 from rfl,
    Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

private theorem u32_and1_ofNat_two_mul_add (n b : Nat) (hb : b < 2)
    (hfit : 2 * n + b < 2 ^ 32) :
    ((UInt32.ofNat (2 * n + b)) &&& 1).toNat = b := by
  rw [UInt32.toNat_and, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hfit,
    show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

private theorem shiftAigLit_node (nPi shift : Nat) (l : UInt32)
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 2 ^ 32) :
    ((shiftAigLit nPi shift l) >>> 1).toNat =
      if (l >>> 1).toNat ≤ nPi then (l >>> 1).toNat else (l >>> 1).toNat + shift := by
  unfold shiftAigLit
  split
  · rfl
  · exact u32_lsr1_ofNat_two_mul_add ((l >>> 1).toNat + shift) (l &&& 1).toNat
      (u32_and1_toNat_lt l) (by have := u32_and1_toNat_lt l; omega)

private theorem shiftAigLit_pol (nPi shift : Nat) (l : UInt32)
    (hfit : 2 * ((l >>> 1).toNat + shift) + 1 < 2 ^ 32) :
    ((shiftAigLit nPi shift l) &&& 1) = (l &&& 1) := by
  unfold shiftAigLit
  split
  · rfl
  · apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((UInt32.ofNat (2 * ((l >>> 1).toNat + shift) + (l &&& 1).toNat)) &&& 1).toNat =
      (l &&& 1).toNat
    exact u32_and1_ofNat_two_mul_add ((l >>> 1).toNat + shift) (l &&& 1).toNat
      (u32_and1_toNat_lt l) (by have := u32_and1_toNat_lt l; omega)

private theorem combMiterAig_extends_left (g0 g1 : Aig) : g0 ≤ combMiterAig g0 g1 := by
  refine ⟨rfl, by simp only [combMiterAig, Array.size_append]; exact Nat.le_add_right _ _,
    fun i hi => ?_⟩
  have hi' : i < (combMiterAig g0 g1).nodes.size := by
    simp only [combMiterAig, Array.size_append]; omega
  rw [Array.getElem?_eq_getElem hi']
  simp only [combMiterAig, Array.getElem_append_left hi]

/-- Combined miter AIG is topologically well-formed whenever `g0`, `g1` are well-formed and fit. -/
public theorem combMiterAig_wf {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes) :
    (combMiterAig g0 g1).Wf := by
  intro i hi
  simp only [combMiterAig, Array.size_append, Array.size_map] at hi
  by_cases hlt : i < g0.nodes.size
  · simp only [combMiterAig, Array.getElem_append_left hlt]
    exact hwf0 i hlt
  · have hge : g0.nodes.size ≤ i := Nat.le_of_not_lt hlt
    have hk : i - g0.nodes.size < g1.nodes.size := by omega
    simp only [combMiterAig, Array.getElem_append_right hge, Array.getElem_map]
    have hgate := hwf1 (i - g0.nodes.size) hk
    have hmax : cecMaxNodes = 0x04000000 := rfl
    have hfit1 :
        2 * ((g1.nodes[i - g0.nodes.size].1 >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by
      omega
    have hfit2 :
        2 * ((g1.nodes[i - g0.nodes.size].2 >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by
      omega
    rw [shiftAigLit_node g0.A g0.nodes.size _ hfit1, shiftAigLit_node g0.A g0.nodes.size _ hfit2]
    constructor <;> split <;> omega

/-- `combMiterProb` produces a `ProbWf` `CEC2` problem. -/
public theorem combMiterProb_wf {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (hne : 1 ≤ outs0.length) (hle : outs0.length ≤ cecMaxOut) (hlen : outs0.length = outs1.length)
    (ho0 : ∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ho1 : ∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) :
    ProbWf (combMiterProb g0 outs0 g1 outs1) := by
  have hzipLen : (combMiterProb g0 outs0 g1 outs1).outs.length = outs0.length := by
    simp only [combMiterProb, List.length_zip, List.length_map, hlen, Nat.min_self]
  refine ⟨combMiterAig_wf hwf0 hwf1 hA hbd, ?_, by omega, by omega, ?_⟩
  · simp only [combMiterProb, combMiterAig, Array.size_append, Array.size_map]; omega
  · intro q hq
    simp only [combMiterProb, List.mem_iff_getElem] at hq
    rcases hq with ⟨k, hk, rfl⟩
    simp only [List.length_zip, List.length_map, hlen, Nat.min_self] at hk
    have hk0 : k < outs0.length := by omega
    have hk1 : k < outs1.length := by omega
    simp only [List.getElem_zip, List.getElem_map]
    have h0 := ho0 outs0[k] (List.getElem_mem hk0)
    have h1 := ho1 outs1[k] (List.getElem_mem hk1)
    have hmax : cecMaxNodes = 0x04000000 := rfl
    have hfit1 : 2 * ((outs1[k] >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by omega
    simp only [combMiterProb, combMiterAig, Array.size_append, Array.size_map]
    rw [shiftAigLit_node g0.A g0.nodes.size outs1[k] hfit1]
    refine ⟨by omega, ?_⟩
    split <;> omega

/-- Left circuit literals evaluate identically in `combMiterAig g0 g1` and `g0`. -/
public theorem combMiterAig_evalLit_left {g0 g1 : Aig} (ρ : Nat → Bool) {l : UInt32}
    (hl : (l >>> 1).toNat < g0.A + 1 + g0.nodes.size) :
    (combMiterAig g0 g1).evalLit ρ l = g0.evalLit ρ l :=
  Aig.evalLit_extend_node (combMiterAig_extends_left g0 g1) hl

private theorem combMiterAig_evalNode_right {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (ρ : Nat → Bool) :
    ∀ n, n < g1.A + 1 + g1.nodes.size →
      (combMiterAig g0 g1).evalNode ρ (if n ≤ g0.A then n else n + g0.nodes.size) =
        g1.evalNode ρ n := by
  have hwfM := combMiterAig_wf hwf0 hwf1 hA hbd
  have hmax : cecMaxNodes = 0x04000000 := rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst h0
      simp only [Nat.zero_le, ↓reduceIte, Aig.evalNode_zero]
    · by_cases hpi : n ≤ g0.A
      · simp only [hpi, ↓reduceIte]
        rw [Aig.evalNode_atom (combMiterAig g0 g1) ρ (by omega) hpi,
          Aig.evalNode_atom g1 ρ (by omega) (by omega)]
      · simp only [hpi, ↓reduceIte]
        let idx := n - (g0.A + 1)
        have hidx : idx < g1.nodes.size := by omega
        have hn_eq : n = g1.A + 1 + idx := by omega
        have hshift_eq :
            n + g0.nodes.size = (combMiterAig g0 g1).A + 1 + (g0.nodes.size + idx) := by
          simp only [combMiterAig]; omega
        have hgateIdx : g0.nodes.size + idx < (combMiterAig g0 g1).nodes.size := by
          simp only [combMiterAig, Array.size_append, Array.size_map]; omega
        rw [hshift_eq, Aig.evalNode_gate hwfM ρ hgateIdx]
        conv => rhs; rw [hn_eq, Aig.evalNode_gate hwf1 ρ hidx]
        have hnodeEq :
            (combMiterAig g0 g1).nodes[g0.nodes.size + idx]'hgateIdx =
              (shiftAigLit g0.A g0.nodes.size (g1.nodes[idx]'hidx).1,
               shiftAigLit g0.A g0.nodes.size (g1.nodes[idx]'hidx).2) := by
          simp only [combMiterAig, Array.getElem_append_right (Nat.le_add_right _ _),
            Array.getElem_map, Nat.add_sub_cancel_left]
        rw [hnodeEq]
        have hfan := hwf1 idx hidx
        have hlt1 : ((g1.nodes[idx]'hidx).1 >>> 1).toNat < n := by omega
        have hlt2 : ((g1.nodes[idx]'hidx).2 >>> 1).toNat < n := by omega
        have hfit1 : 2 * (((g1.nodes[idx]'hidx).1 >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by
          omega
        have hfit2 : 2 * (((g1.nodes[idx]'hidx).2 >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by
          omega
        simp only [Aig.evalLit, shiftAigLit_node g0.A g0.nodes.size _ hfit1,
          shiftAigLit_pol g0.A g0.nodes.size _ hfit1,
          shiftAigLit_node g0.A g0.nodes.size _ hfit2,
          shiftAigLit_pol g0.A g0.nodes.size _ hfit2]
        rw [ih _ hlt1 (by omega), ih _ hlt2 (by omega)]

/-- Right circuit literals (shifted by `shiftAigLit`) evaluate identically in
`combMiterAig g0 g1` and `g1`. -/
public theorem combMiterAig_evalLit_right {g0 g1 : Aig} (hwf0 : g0.Wf) (hwf1 : g1.Wf)
    (hA : g0.A = g1.A) (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (ρ : Nat → Bool) {l : UInt32} (hl : (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) :
    (combMiterAig g0 g1).evalLit ρ (shiftAigLit g0.A g0.nodes.size l) = g1.evalLit ρ l := by
  have hmax : cecMaxNodes = 0x04000000 := rfl
  have hfit : 2 * ((l >>> 1).toNat + g0.nodes.size) + 1 < 2 ^ 32 := by omega
  simp only [Aig.evalLit, shiftAigLit_node g0.A g0.nodes.size l hfit,
    shiftAigLit_pol g0.A g0.nodes.size l hfit]
  rw [combMiterAig_evalNode_right hwf0 hwf1 hA hbd ρ (l >>> 1).toNat hl]

/-- Semantic equivalence of two independent combinational AIGs from `MiterEquiv` on
`combMiterProb`. -/
public theorem combMiter_equiv {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (hlen : outs0.length = outs1.length)
    (ho0 : ∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ho1 : ∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size)
    (hm : MiterEquiv (combMiterProb g0 outs0 g1 outs1).toMiter) :
    ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) := by
  intro ρ i hi
  have hi1 : i < outs1.length := hlen ▸ hi
  have hmem : (outs0[i], shiftAigLit g0.A g0.nodes.size outs1[i]) ∈
      (combMiterProb g0 outs0 g1 outs1).toMiter.outs := by
    simp only [combMiterProb, CecProb.toMiter, List.mem_iff_getElem]
    refine ⟨i, by simp only [List.length_zip, List.length_map, hlen, Nat.min_self]; exact hi1,
      by simp only [List.getElem_zip, List.getElem_map]⟩
  have heq := hm ρ _ hmem
  dsimp only [combMiterProb, CecProb.toMiter] at heq
  rw [combMiterAig_evalLit_left ρ (ho0 outs0[i] (List.getElem_mem hi)),
    combMiterAig_evalLit_right hwf0 hwf1 hA hbd ρ (ho1 outs1[i] (List.getElem_mem hi1))] at heq
  exact heq

/-- Semantic non-equivalence (counterexample) of two independent combinational AIGs from
`MiterNonEquiv` on `combMiterProb`. -/
public theorem combMiter_nonequiv {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hA : g0.A = g1.A)
    (hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
    (hlen : outs0.length = outs1.length)
    (ho0 : ∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size)
    (ho1 : ∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size)
    (hm : MiterNonEquiv (combMiterProb g0 outs0 g1 outs1).toMiter) :
    ∃ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] ≠ g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) := by
  obtain ⟨ρ, q, hq, hne⟩ := hm
  simp only [combMiterProb, CecProb.toMiter, List.mem_iff_getElem] at hq
  rcases hq with ⟨i, hi, rfl⟩
  simp only [List.length_zip, List.length_map, hlen, Nat.min_self] at hi
  have hi0 : i < outs0.length := hlen.symm ▸ hi
  simp only [List.getElem_zip, List.getElem_map] at hne
  dsimp only [combMiterProb, CecProb.toMiter] at hne
  rw [combMiterAig_evalLit_left ρ (ho0 outs0[i] (List.getElem_mem hi0)),
    combMiterAig_evalLit_right hwf0 hwf1 hA hbd ρ (ho1 outs1[i] (List.getElem_mem hi))] at hne
  exact ⟨ρ, i, hi0, hne⟩

private theorem elim_checkCombPairWf {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (h : checkCombPairWf g0 outs0 g1 outs1 = true) :
    g0.Wf ∧ g1.Wf ∧ g0.A = g1.A ∧
      g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes ∧
      1 ≤ outs0.length ∧ outs0.length ≤ cecMaxOut ∧ outs0.length = outs1.length ∧
      (∀ l ∈ outs0, (l >>> 1).toNat < g0.A + 1 + g0.nodes.size) ∧
      (∀ l ∈ outs1, (l >>> 1).toNat < g1.A + 1 + g1.nodes.size) := by
  simp only [checkCombPairWf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hA⟩, hbd⟩, hne⟩, hle⟩, hlen⟩, ho0⟩, ho1⟩
  exact ⟨aigWf_of_checkAigWf h0, aigWf_of_checkAigWf h1, hA, hbd, hne, hle, hlen, ho0, ho1⟩

/-- Soundness of `checkCombPairWf`: yields `ProbWf (combMiterProb g0 outs0 g1 outs1)` without
reducing `Array.map` inside `decide`. -/
public theorem probWf_of_checkCombPairWf {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (h : checkCombPairWf g0 outs0 g1 outs1 = true) :
    ProbWf (combMiterProb g0 outs0 g1 outs1) := by
  obtain ⟨hwf0, hwf1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkCombPairWf h
  exact combMiterProb_wf hwf0 hwf1 hA hbd hne hle hlen ho0 ho1

/-- O(1) domain validity helper for encoded two-circuit combinational miters (avoids `Array.map`
and `encodeCecProbOf` reduction inside `decide`). -/
public theorem cecDom_combMiter_of_le {w : Nat} {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    {hintsBs : List UInt8}
    (hle : 20 + 8 * (g0.nodes.size + g1.nodes.size) + 8 * outs0.length + hintsBs.length + w ≤
      maxNativeArenaBytes) :
    cecDom w #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs] = true := by
  refine cecDom_encode_of_le ?_
  simp only [combMiterProb, combMiterAig, Array.size_append, Array.size_map, List.length_zip,
    List.length_map]
  omega

/-! ## 6. Ergonomic One-Shot Combinational Equivalence Theorem Combinators -/

/-- One-shot combinational circuit equivalence from `cecPost` returning `20#64` on
`encodeCecProbOf (combMiterProb g0 outs0 g1 outs1)` (discharge `hcheck` via `by decide`). -/
public theorem cecProveEquivOfPost {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hcheck : checkCombPairWf g0 outs0 g1 outs1 = true)
    {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs]
      ⟨cecAccept64, resOuts⟩) :
    ∃ hlen : outs0.length = outs1.length,
      ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
        g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) := by
  obtain ⟨hwf0, hwf1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkCombPairWf hcheck
  have hpwf := combMiterProb_wf hwf0 hwf1 hA hbd hne hle hlen ho0 ho1
  have hm := miterEquiv_of_cecPost_encode hpwf hpost
  exact ⟨hlen, combMiter_equiv hwf0 hwf1 hA hbd hlen ho0 ho1 hm⟩

/-- One-shot combinational circuit equivalence from `(cecProc workCap).Returns` at `20#64`. -/
public theorem cecProveEquiv {workCap : Nat} {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hcheck : checkCombPairWf g0 outs0 g1 outs1 = true)
    {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns
      #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs]
      ⟨cecAccept64, resOuts⟩) :
    ∃ hlen : outs0.length = outs1.length,
      ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
        g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) :=
  cecProveEquivOfPost hcheck (NativeProc.post_of_returns hret)

/-- One-shot `runExec`-facing `SizedBytes` combinational circuit equivalence from `cecPost`
returning `20#64`. -/
public theorem cecProveEquivOfSized {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hcheck : checkCombPairWf g0 outs0 g1 outs1 = true)
    {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (hsb0 : sb0.toList = encodeCecProbOf (combMiterProb g0 outs0 g1 outs1))
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, resOuts⟩) :
    ∃ hlen : outs0.length = outs1.length,
      ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
        g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) := by
  rw [cec_sizedInputs_pair, hsb0] at hpost
  exact cecProveEquivOfPost hcheck hpost

/-- One-shot combinational circuit equivalence directly from a verified `.interp`
(`interpFlatCallBA`) execution over any decoded `InterpRealization cecUnit`. -/
public theorem cecProveEquivOfInterpBA {workCap fuel : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm)
    {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hcheck : checkCombPairWf g0 outs0 g1 outs1 = true)
    {hintsBs : List UInt8}
    (hdom : cecDom workCap #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap)
      (inputsToByteArrays #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs])
      fuel).toCallResult = .ok ⟨cecAccept64, #[]⟩) :
    ∃ hlen : outs0.length = outs1.length,
      ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
        g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) :=
  cecProveEquiv hcheck (cec_interpReal_returns r hdec hdom hrun)

/-- One-shot combinational circuit non-equivalence (counterexample) from
`(cecProc workCap).Returns` at `10#64`. -/
public theorem cecProveNonEquiv {workCap : Nat} {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hcheck : checkCombPairWf g0 outs0 g1 outs1 = true)
    {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns
      #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs]
      ⟨cecSat64, resOuts⟩) :
    ∃ (hlen : outs0.length = outs1.length) (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] ≠ g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) := by
  obtain ⟨hwf0, hwf1, hA, hbd, hne, hle, hlen, ho0, ho1⟩ := elim_checkCombPairWf hcheck
  have hpwf := combMiterProb_wf hwf0 hwf1 hA hbd hne hle hlen ho0 ho1
  have hm := miterNonEquiv_of_cecPost_encode hpwf (NativeProc.post_of_returns hret)
  obtain ⟨ρ, i, hi, hneOut⟩ := combMiter_nonequiv hwf0 hwf1 hA hbd hlen ho0 ho1 hm
  exact ⟨hlen, ρ, i, hi, hneOut⟩

/-- One-shot combinational circuit non-equivalence directly from a verified `.interp`
(`interpFlatCallBA`) execution over any decoded `InterpRealization cecUnit`. -/
public theorem cecProveNonEquivOfInterpBA {workCap fuel : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm)
    {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (hcheck : checkCombPairWf g0 outs0 g1 outs1 = true)
    {hintsBs : List UInt8}
    (hdom : cecDom workCap #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap)
      (inputsToByteArrays #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs])
      fuel).toCallResult = .ok ⟨cecSat64, #[]⟩) :
    ∃ (hlen : outs0.length = outs1.length) (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] ≠ g1.evalLit ρ (outs1[i]'(hlen ▸ hi)) :=
  cecProveNonEquiv hcheck (cec_interpReal_returns r hdec hdom hrun)

end LeanQbe.T.Examples.Native.CecProc
