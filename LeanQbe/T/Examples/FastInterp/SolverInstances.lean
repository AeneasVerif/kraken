/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.DetBridgeLemmas
public import LeanQbe.T.Examples.FastInterp.LratFiLemmas
public import LeanQbe.T.Examples.FastInterp.AriscaFiLemmas
public import LeanQbe.T.Examples.FastInterp.CecFiLemmas
public import LeanQbe.T.Examples.FastInterp.KissatFiLemmas
public import LeanQbe.T.Examples.FastInterp.BvFiLemmas
public import LeanQbe.T.Examples.FastInterp.BvAriscaFiLemmas
public import LeanQbe.T.Examples.FastInterp.CecHybridFiLemmas
import LeanQbe.T.FlatLemmas

/-!
# Verified Base-0 FastInterp Solver Instances & Soundness Theorems (`FastInterp.SolverInstances`)

Wires all seven landed base-0 solver suites into `FastInterp.Entry` (`Spec6At` + `Verified6.ofSpec`)
with runtime compilation (`hc : FastInterp.compile M = .ok P`, zero kernel evaluation of
`compile`) and end-to-end `runFastInterpRc` / `runFastInterpWith` / `detOutcome` headline
theorems (`<= std3`):

1. **LratBytes** (`lratBytes_spec6At`, `lratBytes_verified6`): exact functional equality
   `rc = if runLratCheckBytes cnf prf n then 1 else 0` + DIMACS UNSAT soundness.
2. **Arisca** (`ariscaFi_spec6At`, `ariscaFi_verified6`): `rc ∈ {0, 20}` and
   `rc = 20 → ariscaCircuitProp` on the decoded AIGER payload + ART certificate.
3. **CEC v2 & Front-Door** (`cecFi_verified6`, `cecFdFi_verified6`): `rc ∈ {20, 10, 0}`,
   `20 → MiterEquiv` / `FdStepEquiv`, `10 → MiterNonEquiv` / `FdStepSat`.
4. **Kissat** (`kissatFi_verified6`, `kissatFiDual_verified6`, `kissatFiDual_full_verified6`):
   parametric over any closed `KissatUnsatPkg` / `KissatDualPkg` plus concrete `455`-fn
   `kissatFiMod`; `rc = 20 → CNF.Unsat`, `10 → CNF.Sat` (dual), zero-copy `runFastInterpWith`,
   and `detOutcome` equivalence.
5. **Bitblast** (`bvFi_verified6`, `bvFi_verified6_pkg`): parametric & concrete `519`-fn
   `kbPlanLinkedMod kissatUnsatPkg`; `rc = 20 → BVProg.Unsat` + trivial-UNSAT liveness.
6. **Bitblast+Arisca** (`bvAriscaFi_verified6`): parametric over any validated
   `pkg : AriscaWasmGuestPkg`; `rc = 20 → BVProg.Unsat`.
7. **CEC v2 Hybrid + ARiSCA Wasm** (`cecHybFi_spec6At`, `cecHybFi_verified6`): parametric over any
   validated `pkg : AriscaWasmGuestPkg`; `rc ∈ {20, 10, 0}`, `20 → MiterEquiv`,
   `10 → MiterNonEquiv`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Sat
open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Src.HybModule
open LeanQbe.T.Examples.Cec.HybLink
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb

private theorem u64_eq_of_bv64 {x : UInt64} {y : BitVec 64} (h : x.toBitVec = y) :
    x = UInt64.ofBitVec y :=
  congrArg UInt64.ofBitVec h

/-! ## 1. LratBytes (`lratBytesModule`) -/

/-- Canonical entry `Fn` of `lratBytesModule`. -/
@[expose] public def lratCheckBytesFn : Fn :=
  ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩

/-- Canonical base-0 postcondition for `lrat_check_bytes`. -/
@[expose] public def LratFiBase0Post (cnf prf : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  r = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
  (r = 1#64 → ∃ f : CNF Nat, parseDimacs cnf = some f ∧ f.Unsat) ∧
  (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
    region (fiPtrOut cnf.length prf.length) n) m'

/-- `Spec6At` contract for `lratBytesModule` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem lratBytes_spec6At :
    Spec6At lratBytesExactEnv lratBytesModule lratCheckBytesFn
      (fun _ _ _ => True) LratFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact lrat_check_bytes_base0_unsat_wp bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `lratBytesModule`. -/
@[expose] public def lratBytes_verified6 {P : Prog}
    (hc : FastInterp.compile lratBytesModule = .ok P) : Verified6 :=
  Verified6.ofSpec lratBytesExactEnv_moduleOk lratBytesModule_externs
    lratCheckBytes_mem_module lratBytes_spec6At hc

/-- Exact functional correctness of `runFastInterpRc` on `lratBytesModule`:
`rc = if runLratCheckBytes cnf prf n then 1 else 0`. -/
public theorem lratBytes_runFastInterpRc_exact {P : Prog}
    (hc : FastInterp.compile lratBytesModule = .ok P)
    (cnf prf : ByteArray) (n : Nat) (hFit : cnf.size + prf.size + n < USize.size) :
    runFastInterpRc (lratBytes_verified6 hc) cnf prf n trivial hFit =
      if runLratCheckBytes cnf.data.toList prf.data.toList n then 1 else 0 := by
  obtain ⟨_, _, _, _, hrc, _, _⟩ :=
    runFastInterpRc_post (lratBytes_verified6 hc) cnf prf n trivial hFit
  have hb := u64_eq_of_bv64 hrc
  cases hrun : runLratCheckBytes cnf.data.toList prf.data.toList n <;>
    simp only [hrun, ↓reduceIte] at hb ⊢ <;> exact hb

/-- End-to-end DIMACS UNSAT soundness of `runFastInterpRc` on `lratBytesModule`. -/
public theorem lratBytes_runFastInterpRc_unsat {P : Prog}
    (hc : FastInterp.compile lratBytesModule = .ok P)
    (cnf prf : ByteArray) (n : Nat) (hFit : cnf.size + prf.size + n < USize.size)
    (h1 : runFastInterpRc (lratBytes_verified6 hc) cnf prf n trivial hFit = 1) :
    ∃ f : CNF Nat, parseDimacs cnf.data.toList = some f ∧ f.Unsat := by
  obtain ⟨_, _, _, _, _, hunsat, _⟩ :=
    runFastInterpRc_post (lratBytes_verified6 hc) cnf prf n trivial hFit
  exact hunsat (congrArg UInt64.toBitVec h1)

/-- Direct encoded-CNF UNSAT corollary for `runFastInterpRc` on `lratBytesModule`. -/
public theorem lratBytes_runFastInterpRc_encoded_unsat {P : Prog}
    (hc : FastInterp.compile lratBytesModule = .ok P) {f : CNF Nat} (hv : ValidDimacsCnf f)
    (cnf prf : ByteArray) (n : Nat) (hEnc : cnf.data.toList = encodeDimacs f)
    (hFit : cnf.size + prf.size + n < USize.size)
    (h1 : runFastInterpRc (lratBytes_verified6 hc) cnf prf n trivial hFit = 1) :
    f.Unsat := by
  obtain ⟨f', hparse, hunsat⟩ := lratBytes_runFastInterpRc_unsat hc cnf prf n hFit h1
  rw [hEnc, parseDimacs_encodeDimacs hv, Option.some.injEq] at hparse
  exact hparse ▸ hunsat

/-- Exact return-code agreement with `detOutcome` for `lratBytesModule`. -/
public theorem lratBytes_runFastInterpRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile lratBytesModule = .ok P)
    (cnf prf : ByteArray) (n : Nat) (hFit : cnf.size + prf.size + n < USize.size) :
    (runFastInterpRc (lratBytes_verified6 hc) cnf prf n trivial hFit).toBitVec =
      (detOutcome lratBytesModule lratCheckBytesFn
        (canonArgs cnf.size prf.size n)
        ((cnf.data.toList ++ prf.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec lratBytesExactEnv_moduleOk lratBytesModule_externs
    lratCheckBytes_mem_module lratBytes_spec6At hc cnf prf n trivial hFit

/-! ## 2. Arisca (`ariscaFiMod`) -/

/-- `Spec6At` contract for `ariscaFiMod` at base-0 `(0, len1, len1, len2, len1+len2, n)`. -/
public theorem ariscaFi_spec6At :
    Spec6At (ariscaFiEnvOf ariscaModule ariscaEnv) ariscaFiMod arisca_check_fi
      (fun _ _ _ => True) AriscaFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact arisca_check_fi_base0_wp bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `ariscaFiMod`. -/
@[expose] public def ariscaFi_verified6 {P : Prog}
    (hc : FastInterp.compile ariscaFiMod = .ok P) : Verified6 :=
  Verified6.ofSpec ariscaFiMod_moduleOk ariscaFiMod_externs
    ariscaFiMod_entry_mem ariscaFi_spec6At hc

/-- End-to-end soundness of `runFastInterpRc` on `ariscaFiMod`: `rc ∈ {0, 20}`, and
`rc = 20` certifies `ariscaCircuitProp` on the decoded AIGER payload and ART certificate. -/
public theorem ariscaFi_runFastInterpRc_sound {P : Prog}
    (hc : FastInterp.compile ariscaFiMod = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (ariscaFi_verified6 hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 20) ∧
    (rc = 20 → ∃ g : Arisca.Aig,
      parseAig (toNatBytes (FiHdr.payload bs1.data.toList)) = some g ∧
      ariscaCircuitProp (BitVec.ofNat 32 (wordAt bs2.data.toList 2)) g) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨hrcDom, h20⟩, _⟩ :=
    runFastInterpRc_post (ariscaFi_verified6 hc) bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0 | h20'
  · exact Or.inl (u64_eq_of_bv64 h0)
  · exact Or.inr (u64_eq_of_bv64 h20')

/-- Return-code agreement with `detOutcome` for `ariscaFiMod`. -/
public theorem ariscaFi_runFastInterpRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile ariscaFiMod = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc (ariscaFi_verified6 hc) bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome ariscaFiMod arisca_check_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec ariscaFiMod_moduleOk ariscaFiMod_externs
    ariscaFiMod_entry_mem ariscaFi_spec6At hc bs1 bs2 n trivial hFit

/-! ## 3. CEC v2 (`cecFiModOf cecPlanLinkedMod`) & Front-Door (`cecFdFiModOf cecFdMod`) -/

/-- `Spec6At` contract for `cecFiModOf cecPlanLinkedMod` (`524` fns, opaque). -/
public theorem cecFi_spec6At :
    Spec6At (cecFiEnvOf cecPlanLinkedMod cecPlanLinkedEnv) (cecFiModOf cecPlanLinkedMod)
      cec_check_fi (fun _ _ _ => True) CecFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact cec_check_fi_base0_wp bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `cecFiModOf cecPlanLinkedMod`. -/
@[expose] public def cecFi_verified6 {P : Prog}
    (hc : FastInterp.compile (cecFiModOf cecPlanLinkedMod) = .ok P) : Verified6 :=
  Verified6.ofSpec cecPlanFiMod_moduleOk rfl
    (cecFiModOf_entry_mem cecPlanLinkedMod) cecFi_spec6At hc

/-- End-to-end soundness of `runFastInterpRc` on `cecFiModOf cecPlanLinkedMod`:
`rc ∈ {20, 10, 0}`, `rc = 20 → MiterEquiv`, and `rc = 10 → MiterNonEquiv`. -/
public theorem cecFi_runFastInterpRc_sound {P : Prog}
    (hc : FastInterp.compile (cecFiModOf cecPlanLinkedMod) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (cecFi_verified6 hc) bs1 bs2 n trivial hFit
    (rc = 20 ∨ rc = 10 ∨ rc = 0) ∧
    (rc = 20 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterEquiv p.toMiter) ∧
    (rc = 10 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterNonEquiv p.toMiter) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨hrcDom, h20, h10⟩, _⟩ :=
    runFastInterpRc_post (cecFi_verified6 hc) bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h20' | h10' | h0'
  · exact Or.inl (u64_eq_of_bv64 h20')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h0'))

/-- Return-code agreement with `detOutcome` for `cecFiModOf cecPlanLinkedMod`. -/
public theorem cecFi_runFastInterpRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile (cecFiModOf cecPlanLinkedMod) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc (cecFi_verified6 hc) bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (cecFiModOf cecPlanLinkedMod) cec_check_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec cecPlanFiMod_moduleOk rfl
    (cecFiModOf_entry_mem cecPlanLinkedMod) cecFi_spec6At hc bs1 bs2 n trivial hFit

/-- Canonical `FI6` postcondition for `cec_fd_check_fi` over `cecFdMod`. -/
@[expose] public def CecFdFiBase0Post (bs1 _bs2 : List UInt8) (_n : Nat)
    (r : BitVec 64) (_m' : Mem 64) : Prop :=
  CecFdFiPostOf
    (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
      FdStepEquiv a0 a1 rmBs)
    (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
      FdStepSat a0 a1 rmBs)
    bs1 r

/-- `Spec6At` contract for `cecFdFiModOf cecFdMod` (`545` fns, opaque). -/
public theorem cecFdFi_spec6At :
    Spec6At
      (cecFdFiEnvOf cecFdMod cecFdEnv
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepEquiv a0 a1 rmBs)
        (fun packBs => ∃ a0 a1 rmBs, parseFdPairPack packBs = some (a0, a1, rmBs) ∧
          FdStepSat a0 a1 rmBs))
      (cecFdFiModOf cecFdMod) cec_fd_check_fi (fun _ _ _ => True) CecFdFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact cec_fd_check_fi_base0_wp bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `cecFdFiModOf cecFdMod`. -/
@[expose] public def cecFdFi_verified6 {P : Prog}
    (hc : FastInterp.compile (cecFdFiModOf cecFdMod) = .ok P) : Verified6 :=
  Verified6.ofSpec cecFdFiMod_moduleOk rfl (cecFdFiModOf_entry_mem cecFdMod) cecFdFi_spec6At hc

/-- End-to-end soundness of `runFastInterpRc` on `cecFdFiModOf cecFdMod`:
`rc ∈ {20, 10, 0}`, `rc = 20 → FdStepEquiv`, and `rc = 10 → FdStepSat`. -/
public theorem cecFdFi_runFastInterpRc_sound {P : Prog}
    (hc : FastInterp.compile (cecFdFiModOf cecFdMod) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (cecFdFi_verified6 hc) bs1 bs2 n trivial hFit
    (rc = 20 ∨ rc = 10 ∨ rc = 0) ∧
    (rc = 20 → ∃ a0 a1 rmBs,
      parseFdPairPack (FiHdr.payload bs1.data.toList) = some (a0, a1, rmBs) ∧
      FdStepEquiv a0 a1 rmBs) ∧
    (rc = 10 → ∃ a0 a1 rmBs,
      parseFdPairPack (FiHdr.payload bs1.data.toList) = some (a0, a1, rmBs) ∧
      FdStepSat a0 a1 rmBs) := by
  intro rc
  obtain ⟨_, _, _, _, hrcDom, h20, h10⟩ :=
    runFastInterpRc_post (cecFdFi_verified6 hc) bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h20' | h10' | h0'
  · exact Or.inl (u64_eq_of_bv64 h20')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h0'))

/-- Return-code agreement with `detOutcome` for `cecFdFiModOf cecFdMod`. -/
public theorem cecFdFi_runFastInterpRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile (cecFdFiModOf cecFdMod) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc (cecFdFi_verified6 hc) bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (cecFdFiModOf cecFdMod) cec_fd_check_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec cecFdFiMod_moduleOk rfl
    (cecFdFiModOf_entry_mem cecFdMod) cecFdFi_spec6At hc bs1 bs2 n trivial hFit

/-! ## 4. Kissat (`kissatFiModOf P`, Parametric Over `KissatUnsatPkg` & `KissatDualPkg`) -/

/-- `Spec6At` contract for `kissatFiModOf P` (parametric over any `P : KissatUnsatPkg`). -/
public theorem kissatFi_spec6At (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "kissat_solve_fi" ∉ P.mod.names) :
    Spec6At (kissatFiEnvOf P) (kissatFiModOf P) kissat_solve_fi
      (fun _ _ _ => True) KissatFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact kissat_solve_fi_base0_wp P hEntry hEx hFresh bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `kissatFiModOf P`. -/
@[expose] public def kissatFi_verified6 (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf P) = .ok prog) : Verified6 :=
  Verified6.ofSpec (kissatFiModOf_moduleOk P hEntry hEx hFresh)
    ((kissatFiModOf_externs P).trans hExt) (kissatFiModOf_entry_mem P)
    (kissatFi_spec6At P hEntry hEx hFresh) hc

/-- End-to-end soundness of `runFastInterpRc` on `kissatFiModOf P`: `rc ∈ {0, 10, 20}` and
`rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1) = some cnf ∧ cnf.Unsat`. -/
public theorem kissatFi_runFastInterpRc_unsat (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf P) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFi_verified6 P hEntry hExt hEx hFresh hc) bs1 bs2 n
      trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨hrcDom, h20, _⟩, _⟩ :=
    runFastInterpRc_post (kissatFi_verified6 P hEntry hExt hEx hFresh hc) bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (u64_eq_of_bv64 h0')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h20'))

/-- Zero-copy `runFastInterpWith` UNSAT soundness on `kissatFiModOf P` (for `256 MiB` Kissat
workspaces). -/
public theorem kissatFi_runFastInterpWith_unsat (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf P) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    runFastInterpWith (kissatFi_verified6 P hEntry hExt hEx hFresh hc) bs1 bs2 n trivial hFit
      (fun rc _ => rc = 20 →
        ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) := by
  obtain ⟨rc, mem', m', heq, _, _, ⟨_, h20, _⟩, _⟩ :=
    runFastInterpWith_sound (kissatFi_verified6 P hEntry hExt hEx hFresh hc) bs1 bs2 n
      trivial hFit
      (fun rc _ => rc = 20 →
        ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat)
  rw [heq]
  intro hrc20
  exact h20 (congrArg UInt64.toBitVec hrc20)

/-- Return-code agreement with `detOutcome` for `kissatFiModOf P`. -/
public theorem kissatFi_runFastInterpRc_eq_detOutcome (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf P) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc (kissatFi_verified6 P hEntry hExt hEx hFresh hc)
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (kissatFiModOf P) kissat_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec (kissatFiModOf_moduleOk P hEntry hEx hFresh)
    ((kissatFiModOf_externs P).trans hExt) (kissatFiModOf_entry_mem P)
    (kissatFi_spec6At P hEntry hEx hFresh) hc bs1 bs2 n trivial hFit

/-- `Spec6At` contract for `kissatFiModOfDual P` (dual SAT+UNSAT over `P : KissatDualPkg`). -/
public theorem kissatFiDual_spec6At (P : KissatDualPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hEx : P.mod.exits = [])
    (hFresh : "kissat_solve_fi" ∉ P.mod.names) :
    Spec6At (kissatFiDualEnvOf P) (kissatFiModOfDual P) kissat_solve_fi
      (fun _ _ _ => True) KissatFiBase0DualPost := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact kissat_solve_fi_base0_dual_wp P hEntry hEx hFresh bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `kissatFiModOfDual P`. -/
@[expose] public def kissatFiDual_verified6 (P : KissatDualPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOfDual P) = .ok prog) : Verified6 :=
  Verified6.ofSpec (kissatFiModOfDual_moduleOk P hEntry hEx hFresh)
    ((kissatFiModOf_externs P.toKissatUnsatPkg).trans hExt)
    (kissatFiModOf_entry_mem P.toKissatUnsatPkg)
    (kissatFiDual_spec6At P hEntry hEx hFresh) hc

/-- Dual SAT+UNSAT soundness of `runFastInterpRc` on `kissatFiModOfDual P`:
`rc ∈ {0, 10, 20}`, `rc = 20 → CNF.Unsat`, and `rc = 10 → CNF.Sat`. -/
public theorem kissatFiDual_runFastInterpRc_sound (P : KissatDualPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOfDual P) = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiDual_verified6 P hEntry hExt hEx hFresh hc) bs1 bs2 n
      trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨⟨hrcDom, h20, _⟩, h10⟩, _⟩ :=
    runFastInterpRc_post (kissatFiDual_verified6 P hEntry hExt hEx hFresh hc) bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h0' | h10' | h20'
  · exact Or.inl (u64_eq_of_bv64 h0')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h20'))

private theorem fullSpecs_no_kissat_solve_fi :
    !(fullSpecs.map SpecEntry.name).elem "kissat_solve_fi" = true := by
  t_kernel_rfl

/-- Freshness of `"kissat_solve_fi"` in the `454`-function `kissatDualPkg` (without unfolding
`kissatModule`). -/
public theorem kissatDualPkg_fresh_fi : "kissat_solve_fi" ∉ kissatDualPkg.mod.names := by
  intro hm
  change "kissat_solve_fi" ∈ kissatModule.fns.map Fn.name ++ kissatModule.externs.map Extern.name
    at hm
  rw [kissatModule_noExterns, List.map_nil, List.append_nil, ← fullSpecs_names] at hm
  have h := fullSpecs_no_kissat_solve_fi
  rw [List.elem_eq_true_of_mem hm] at h
  cases h

/-- Concrete `455`-function base-0 Kissat FastInterp module (`454`-fn `kissatModule` +
`kissat_solve_fi`). -/
@[expose] public def kissatFiMod : Module :=
  kissatFiModOfDual kissatDualPkg

/-- Concrete runtime-compiled dual SAT+UNSAT `Verified6` bundle for `455`-fn `kissatFiMod`. -/
@[expose] public def kissatFiDual_full_verified6 {prog : Prog}
    (hc : FastInterp.compile kissatFiMod = .ok prog) : Verified6 :=
  kissatFiDual_verified6 kissatDualPkg rfl rfl rfl kissatDualPkg_fresh_fi hc

/-- Concrete dual SAT+UNSAT soundness of `runFastInterpRc` on `455`-fn `kissatFiMod`. -/
public theorem kissatFiDual_full_runFastInterpRc_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiMod = .ok prog)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (kissatFiDual_full_verified6 hc) bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) :=
  kissatFiDual_runFastInterpRc_sound kissatDualPkg rfl rfl rfl kissatDualPkg_fresh_fi hc
    bs1 bs2 n hFit

/-! ## 5. Bitblast (`bvFiModOf (kbPlanLinkedMod pkg)`) -/

/-- `Spec6At` contract for `bvFiModOf (kbPlanLinkedMod pkg)` (`519` fns, parametric in `pkg`). -/
public theorem bvFi_spec6At_pkg (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule) :
    Spec6At (bvFiEnvOf (kbPlanLinkedMod pkg) (kbPlanLinkedEnv pkg))
      (bvFiModOf (kbPlanLinkedMod pkg)) bv_solve_fi (fun _ _ _ => True) BvFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact bv_solve_fi_base0_wp_pkg pkg hEntry hmod bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `bvFiModOf (kbPlanLinkedMod pkg)`. -/
@[expose] public def bvFi_verified6_pkg (pkg : KissatUnsatPkg)
    (hEntry : pkg.entryFn = "kissat_solve_bytes") (hmod : pkg.mod = kissatModule)
    {P : Prog} (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod pkg)) = .ok P) : Verified6 :=
  Verified6.ofSpec (kbPlanFiMod_moduleOk pkg hEntry hmod) rfl
    (bvFiModOf_entry_mem (kbPlanLinkedMod pkg)) (bvFi_spec6At_pkg pkg hEntry hmod) hc

/-- Concrete `Spec6At` contract for `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)`. -/
public theorem bvFi_spec6At :
    Spec6At (bvFiEnvOf (kbPlanLinkedMod kissatUnsatPkg) (kbPlanLinkedEnv kissatUnsatPkg))
      (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) bv_solve_fi
      (fun _ _ _ => True) BvFiBase0Post :=
  bvFi_spec6At_pkg kissatUnsatPkg rfl rfl

/-- Concrete runtime-compiled `Verified6` bundle for
`bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)`. -/
@[expose] public def bvFi_verified6
    {P : Prog} (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok P) :
    Verified6 :=
  bvFi_verified6_pkg kissatUnsatPkg rfl rfl hc

/-- End-to-end `BVProg.Unsat` soundness of `runFastInterpRc` on
`bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` (`rc = 20 → ∀ prog, BVProg.parse ... → prog.Unsat`). -/
public theorem bvFi_runFastInterpRc_unsat {P : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size)
    (h20 : runFastInterpRc (bvFi_verified6 hc) bs1 bs2 n trivial hFit = 20) :
    ∀ prog : BVLogicalExpr,
      BVProg.parse (FiHdr.payload bs1.data.toList) = some prog → prog.Unsat := by
  obtain ⟨_, _, _, _, ⟨hunsat, _⟩, _⟩ :=
    runFastInterpRc_post (bvFi_verified6 hc) bs1 bs2 n trivial hFit
  exact hunsat (congrArg UInt64.toBitVec h20)

/-- Return-code agreement with `detOutcome` for `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)`. -/
public theorem bvFi_runFastInterpRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc (bvFi_verified6 hc) bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) bv_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec kbFiMod_moduleOk rfl
    (bvFiModOf_entry_mem (kbPlanLinkedMod kissatUnsatPkg)) bvFi_spec6At hc bs1 bs2 n trivial hFit

/-! ## 6. Bitblast+Arisca (`bvAriscaFiModOf (baClosedMod pkg)`) -/

/-- `Spec6At` contract for `bvAriscaFiModOf (baClosedMod pkg)`, parametric over any validated
`pkg : AriscaWasmGuestPkg`. -/
public theorem bvAriscaFi_spec6At (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names) :
    Spec6At (bvAriscaFiEnvOf (baClosedMod pkg) (baClosedEnv pkg))
      (bvAriscaFiModOf (baClosedMod pkg)) bv_arisca_solve_fi
      (fun _ _ _ => True) BvAriscaFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact bv_arisca_solve_fi_base0_wp pkg hFreshGuest bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for `bvAriscaFiModOf (baClosedMod pkg)`. -/
@[expose] public def bvAriscaFi_verified6 (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (bvAriscaFiModOf (baClosedMod pkg)) = .ok P) :
    Verified6 :=
  Verified6.ofSpec (baClosedFiMod_moduleOk pkg hFreshGuest)
    ((bvAriscaFiModOf_externs (baClosedMod pkg)).trans (baClosedMod_externs pkg))
    (bvAriscaFiModOf_entry_mem (baClosedMod pkg)) (bvAriscaFi_spec6At pkg hFreshGuest) hc

/-- End-to-end `BVProg.Unsat` soundness of `runFastInterpRc` on `bvAriscaFiModOf (baClosedMod pkg)`:
`rc = 20 → ∀ prog, BVProg.parse (FiHdr.payload bs1) = some prog → prog.Unsat`. -/
public theorem bvAriscaFi_runFastInterpRc_unsat (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (bvAriscaFiModOf (baClosedMod pkg)) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size)
    (h20 : runFastInterpRc (bvAriscaFi_verified6 pkg hFreshGuest hc) bs1 bs2 n trivial hFit = 20) :
    ∀ prog : BVLogicalExpr,
      BVProg.parse (FiHdr.payload bs1.data.toList) = some prog → prog.Unsat := by
  obtain ⟨_, _, _, _, hunsat, _⟩ :=
    runFastInterpRc_post (bvAriscaFi_verified6 pkg hFreshGuest hc) bs1 bs2 n trivial hFit
  exact hunsat (congrArg UInt64.toBitVec h20)

/-- Return-code agreement with `detOutcome` for `bvAriscaFiModOf (baClosedMod pkg)`. -/
public theorem bvAriscaFi_runFastInterpRc_eq_detOutcome (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (bvAriscaFiModOf (baClosedMod pkg)) = .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc (bvAriscaFi_verified6 pkg hFreshGuest hc)
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (bvAriscaFiModOf (baClosedMod pkg)) bv_arisca_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec (baClosedFiMod_moduleOk pkg hFreshGuest)
    ((bvAriscaFiModOf_externs (baClosedMod pkg)).trans (baClosedMod_externs pkg))
    (bvAriscaFiModOf_entry_mem (baClosedMod pkg))
    (bvAriscaFi_spec6At pkg hFreshGuest) hc bs1 bs2 n trivial hFit

/-! ## 7. CEC v2 Hybrid + ARiSCA Wasm (`cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`) -/

/-- `Spec6At` contract for `cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`, parametric over
any validated `pkg : AriscaWasmGuestPkg` with disjoint guest names. -/
public theorem cecHybFi_spec6At (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names) :
    Spec6At
      (cecHybFiClosedEnvOf pkg.topoMod (Wasm.WasmSandboxEnvAny pkg.wm)
        cecHybPlanLinkedMod cecHybPlanLinkedEnv)
      (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod)
      cec_hyb_check_fi (fun _ _ _ => True) CecHybFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact cec_hyb_check_fi_base0_wp pkg hDisjK hDisjCec hFreshGuest bs1 bs2 n hfit

/-- Runtime-compiled `Verified6` bundle for
`cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`. -/
@[expose] public def cecHybFi_verified6 (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) =
      .ok P) : Verified6 :=
  Verified6.ofSpec (cecHybFiMod_moduleOk pkg hDisjK hDisjCec hFreshGuest)
    ((cecHybFiClosedModOf_externs pkg.topoMod cecHybPlanLinkedMod).trans pkg.externs_nil)
    (cecHybFiClosedModOf_entry_mem pkg.topoMod cecHybPlanLinkedMod)
    (cecHybFi_spec6At pkg hDisjK hDisjCec hFreshGuest) hc

/-- End-to-end soundness of `runFastInterpRc` on
`cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`: `rc ∈ {20, 10, 0}`, `20 → MiterEquiv`,
and `10 → MiterNonEquiv`. -/
public theorem cecHybFi_runFastInterpRc_sound (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) =
      .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpRc (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc)
      bs1 bs2 n trivial hFit
    (rc = 20 ∨ rc = 10 ∨ rc = 0) ∧
    (rc = 20 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterEquiv p.toMiter) ∧
    (rc = 10 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterNonEquiv p.toMiter) := by
  intro rc
  obtain ⟨_, _, _, _, ⟨hrcDom, h20, h10⟩, _⟩ :=
    runFastInterpRc_post (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc)
      bs1 bs2 n trivial hFit
  refine ⟨?_, fun h => h20 (congrArg UInt64.toBitVec h),
    fun h => h10 (congrArg UInt64.toBitVec h)⟩
  rcases hrcDom with h20' | h10' | h0'
  · exact Or.inl (u64_eq_of_bv64 h20')
  · exact Or.inr (Or.inl (u64_eq_of_bv64 h10'))
  · exact Or.inr (Or.inr (u64_eq_of_bv64 h0'))

/-- Return-code agreement with `detOutcome` for
`cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`. -/
public theorem cecHybFi_runFastInterpRc_eq_detOutcome (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) =
      .ok P)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpRc (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc)
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) cec_hyb_check_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 :=
  runFastInterp_eq_detOutcome_of_spec (cecHybFiMod_moduleOk pkg hDisjK hDisjCec hFreshGuest)
    ((cecHybFiClosedModOf_externs pkg.topoMod cecHybPlanLinkedMod).trans pkg.externs_nil)
    (cecHybFiClosedModOf_entry_mem pkg.topoMod cecHybPlanLinkedMod)
    (cecHybFi_spec6At pkg hDisjK hDisjCec hFreshGuest) hc bs1 bs2 n trivial hFit

/-! ## 8. Unified `Pack64` Solver Soundness & `detOutcome` Corollaries -/

/-- `Pack64` exact functional correctness on `lratBytesModule`. -/
public theorem lratBytes_runFastInterpPackedRc_exact {P : Prog}
    (hc : FastInterp.compile lratBytesModule = .ok P)
    (pp : PackedProg := (lratBytes_verified6 hc).pack64)
    (cnf prf : ByteArray) (n : Nat) (hFit : cnf.size + prf.size + n < USize.size) :
    runFastInterpPackedRc (lratBytes_verified6 hc) pp cnf prf n trivial hFit =
      if runLratCheckBytes cnf.data.toList prf.data.toList n then 1 else 0 := by
  have heq := runFastInterpPackedRc_eq (lratBytes_verified6 hc) pp cnf prf n trivial hFit
  rw [heq]
  exact lratBytes_runFastInterpRc_exact hc cnf prf n hFit

/-- `Pack64` return-code agreement with `detOutcome` on `lratBytesModule`. -/
public theorem lratBytes_runFastInterpPackedRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile lratBytesModule = .ok P)
    (pp : PackedProg := (lratBytes_verified6 hc).pack64)
    (cnf prf : ByteArray) (n : Nat) (hFit : cnf.size + prf.size + n < USize.size) :
    (runFastInterpPackedRc (lratBytes_verified6 hc) pp cnf prf n trivial hFit).toBitVec =
      (detOutcome lratBytesModule lratCheckBytesFn (canonArgs cnf.size prf.size n)
        ((cnf.data.toList ++ prf.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq (lratBytes_verified6 hc) pp cnf prf n trivial hFit
  rw [heq]
  exact lratBytes_runFastInterpRc_eq_detOutcome hc cnf prf n hFit

/-- `Pack64` soundness on `ariscaFiMod`. -/
public theorem ariscaFi_runFastInterpPackedRc_sound {P : Prog}
    (hc : FastInterp.compile ariscaFiMod = .ok P)
    (pp : PackedProg := (ariscaFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc (ariscaFi_verified6 hc) pp bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 20) ∧
    (rc = 20 → ∃ g : Arisca.Aig,
      parseAig (toNatBytes (FiHdr.payload bs1.data.toList)) = some g ∧
      ariscaCircuitProp (BitVec.ofNat 32 (wordAt bs2.data.toList 2)) g) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq (ariscaFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact ariscaFi_runFastInterpRc_sound hc bs1 bs2 n hFit

/-- `Pack64` return-code agreement with `detOutcome` on `ariscaFiMod`. -/
public theorem ariscaFi_runFastInterpPackedRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile ariscaFiMod = .ok P)
    (pp : PackedProg := (ariscaFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc (ariscaFi_verified6 hc) pp bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome ariscaFiMod arisca_check_fi (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq (ariscaFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact ariscaFi_runFastInterpRc_eq_detOutcome hc bs1 bs2 n hFit

/-- `Pack64` soundness on `cecFiModOf cecPlanLinkedMod`. -/
public theorem cecFi_runFastInterpPackedRc_sound {P : Prog}
    (hc : FastInterp.compile (cecFiModOf cecPlanLinkedMod) = .ok P)
    (pp : PackedProg := (cecFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc (cecFi_verified6 hc) pp bs1 bs2 n trivial hFit
    (rc = 20 ∨ rc = 10 ∨ rc = 0) ∧
    (rc = 20 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterEquiv p.toMiter) ∧
    (rc = 10 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterNonEquiv p.toMiter) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq (cecFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact cecFi_runFastInterpRc_sound hc bs1 bs2 n hFit

/-- `Pack64` return-code agreement with `detOutcome` on `cecFiModOf cecPlanLinkedMod`. -/
public theorem cecFi_runFastInterpPackedRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile (cecFiModOf cecPlanLinkedMod) = .ok P)
    (pp : PackedProg := (cecFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc (cecFi_verified6 hc) pp bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (cecFiModOf cecPlanLinkedMod) cec_check_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq (cecFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact cecFi_runFastInterpRc_eq_detOutcome hc bs1 bs2 n hFit

/-- `Pack64` soundness on `cecFdFiModOf cecFdMod`. -/
public theorem cecFdFi_runFastInterpPackedRc_sound {P : Prog}
    (hc : FastInterp.compile (cecFdFiModOf cecFdMod) = .ok P)
    (pp : PackedProg := (cecFdFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc (cecFdFi_verified6 hc) pp bs1 bs2 n trivial hFit
    (rc = 20 ∨ rc = 10 ∨ rc = 0) ∧
    (rc = 20 → ∃ a0 a1 rmBs,
      parseFdPairPack (FiHdr.payload bs1.data.toList) = some (a0, a1, rmBs) ∧
      FdStepEquiv a0 a1 rmBs) ∧
    (rc = 10 → ∃ a0 a1 rmBs,
      parseFdPairPack (FiHdr.payload bs1.data.toList) = some (a0, a1, rmBs) ∧
      FdStepSat a0 a1 rmBs) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq (cecFdFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact cecFdFi_runFastInterpRc_sound hc bs1 bs2 n hFit

/-- `Pack64` return-code agreement with `detOutcome` on `cecFdFiModOf cecFdMod`. -/
public theorem cecFdFi_runFastInterpPackedRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile (cecFdFiModOf cecFdMod) = .ok P)
    (pp : PackedProg := (cecFdFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc (cecFdFi_verified6 hc) pp bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (cecFdFiModOf cecFdMod) cec_fd_check_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq (cecFdFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact cecFdFi_runFastInterpRc_eq_detOutcome hc bs1 bs2 n hFit

/-- `Pack64` UNSAT soundness on `kissatFiModOf P`. -/
public theorem kissatFi_runFastInterpPackedRc_unsat (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf P) = .ok prog)
    (pp : PackedProg := (kissatFi_verified6 P hEntry hExt hEx hFresh hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc (kissatFi_verified6 P hEntry hExt hEx hFresh hc) pp
      bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq (kissatFi_verified6 P hEntry hExt hEx hFresh hc) pp
    bs1 bs2 n trivial hFit
  rw [heq]
  exact kissatFi_runFastInterpRc_unsat P hEntry hExt hEx hFresh hc bs1 bs2 n hFit

/-- `Pack64` return-code agreement with `detOutcome` on `kissatFiModOf P`. -/
public theorem kissatFi_runFastInterpPackedRc_eq_detOutcome (P : KissatUnsatPkg)
    (hEntry : P.entryFn = "kissat_solve_bytes") (hExt : P.mod.externs = [])
    (hEx : P.mod.exits = []) (hFresh : "kissat_solve_fi" ∉ P.mod.names)
    {prog : Prog} (hc : FastInterp.compile (kissatFiModOf P) = .ok prog)
    (pp : PackedProg := (kissatFi_verified6 P hEntry hExt hEx hFresh hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc (kissatFi_verified6 P hEntry hExt hEx hFresh hc) pp
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (kissatFiModOf P) kissat_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq (kissatFi_verified6 P hEntry hExt hEx hFresh hc) pp
    bs1 bs2 n trivial hFit
  rw [heq]
  exact kissatFi_runFastInterpRc_eq_detOutcome P hEntry hExt hEx hFresh hc bs1 bs2 n hFit

/-- `Pack64` dual SAT+UNSAT soundness on `kissatFiMod`. -/
public theorem kissatFiDual_full_runFastInterpPackedRc_sound {prog : Prog}
    (hc : FastInterp.compile kissatFiMod = .ok prog)
    (pp : PackedProg := (kissatFiDual_full_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc (kissatFiDual_full_verified6 hc) pp bs1 bs2 n trivial hFit
    (rc = 0 ∨ rc = 10 ∨ rc = 20) ∧
    (rc = 20 → ∃ cnf, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Unsat) ∧
    (rc = 10 → ∃ cnf α, parseDimacs (FiHdr.payload bs1.data.toList) = some cnf ∧ cnf.Sat α) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq (kissatFiDual_full_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact kissatFiDual_full_runFastInterpRc_sound hc bs1 bs2 n hFit

/-- `Pack64` UNSAT soundness on `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)`. -/
public theorem bvFi_runFastInterpPackedRc_unsat {P : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok P)
    (pp : PackedProg := (bvFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size)
    (h20 : runFastInterpPackedRc (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit = 20) :
    ∀ prog : BVLogicalExpr,
      BVProg.parse (FiHdr.payload bs1.data.toList) = some prog → prog.Unsat := by
  have heq := runFastInterpPackedRc_eq (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq] at h20
  exact bvFi_runFastInterpRc_unsat hc bs1 bs2 n hFit h20

/-- `Pack64` return-code agreement with `detOutcome` on
`bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)`. -/
public theorem bvFi_runFastInterpPackedRc_eq_detOutcome {P : Prog}
    (hc : FastInterp.compile (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) = .ok P)
    (pp : PackedProg := (bvFi_verified6 hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)) bv_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq (bvFi_verified6 hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact bvFi_runFastInterpRc_eq_detOutcome hc bs1 bs2 n hFit

/-- `Pack64` UNSAT soundness on `bvAriscaFiModOf (baClosedMod pkg)`. -/
public theorem bvAriscaFi_runFastInterpPackedRc_unsat (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (bvAriscaFiModOf (baClosedMod pkg)) = .ok P)
    (pp : PackedProg := (bvAriscaFi_verified6 pkg hFreshGuest hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size)
    (h20 : runFastInterpPackedRc (bvAriscaFi_verified6 pkg hFreshGuest hc) pp
      bs1 bs2 n trivial hFit = 20) :
    ∀ prog : BVLogicalExpr,
      BVProg.parse (FiHdr.payload bs1.data.toList) = some prog → prog.Unsat := by
  have heq := runFastInterpPackedRc_eq (bvAriscaFi_verified6 pkg hFreshGuest hc) pp
    bs1 bs2 n trivial hFit
  rw [heq] at h20
  exact bvAriscaFi_runFastInterpRc_unsat pkg hFreshGuest hc bs1 bs2 n hFit h20

/-- `Pack64` return-code agreement with `detOutcome` on `bvAriscaFiModOf (baClosedMod pkg)`. -/
public theorem bvAriscaFi_runFastInterpPackedRc_eq_detOutcome (pkg : AriscaWasmGuestPkg)
    (hFreshGuest : "bv_arisca_solve_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (bvAriscaFiModOf (baClosedMod pkg)) = .ok P)
    (pp : PackedProg := (bvAriscaFi_verified6 pkg hFreshGuest hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc (bvAriscaFi_verified6 pkg hFreshGuest hc) pp
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (bvAriscaFiModOf (baClosedMod pkg)) bv_arisca_solve_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq (bvAriscaFi_verified6 pkg hFreshGuest hc) pp
    bs1 bs2 n trivial hFit
  rw [heq]
  exact bvAriscaFi_runFastInterpRc_eq_detOutcome pkg hFreshGuest hc bs1 bs2 n hFit

/-- `Pack64` soundness on `cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`. -/
public theorem cecHybFi_runFastInterpPackedRc_sound (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) =
      .ok P)
    (pp : PackedProg := (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    let rc := runFastInterpPackedRc (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc) pp
      bs1 bs2 n trivial hFit
    (rc = 20 ∨ rc = 10 ∨ rc = 0) ∧
    (rc = 20 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterEquiv p.toMiter) ∧
    (rc = 10 → ∃ p : CecProb,
      parseCecProb (FiHdr.payload bs1.data.toList) = some p ∧ MiterNonEquiv p.toMiter) := by
  dsimp only
  have heq := runFastInterpPackedRc_eq
    (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact cecHybFi_runFastInterpRc_sound pkg hDisjK hDisjCec hFreshGuest hc bs1 bs2 n hFit

/-- `Pack64` return-code agreement with `detOutcome` on
`cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod`. -/
public theorem cecHybFi_runFastInterpPackedRc_eq_detOutcome (pkg : AriscaWasmGuestPkg)
    (hDisjK : ∀ nm ∈ fullSpecs.map SpecEntry.name, nm ∉ pkg.topoMod.names)
    (hDisjCec : ∀ nm ∈ cecHybModule.fns.map Fn.name, nm ∉ pkg.topoMod.names)
    (hFreshGuest : "cec_hyb_check_fi" ∉ pkg.topoMod.names)
    {P : Prog} (hc : FastInterp.compile (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) =
      .ok P)
    (pp : PackedProg := (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc).pack64)
    (bs1 bs2 : ByteArray) (n : Nat) (hFit : bs1.size + bs2.size + n < USize.size) :
    (runFastInterpPackedRc (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc) pp
      bs1 bs2 n trivial hFit).toBitVec =
      (detOutcome (cecHybFiClosedModOf pkg.topoMod cecHybPlanLinkedMod) cec_hyb_check_fi
        (canonArgs bs1.size bs2.size n)
        ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)).1.1 := by
  have heq := runFastInterpPackedRc_eq
    (cecHybFi_verified6 pkg hDisjK hDisjCec hFreshGuest hc) pp bs1 bs2 n trivial hFit
  rw [heq]
  exact cecHybFi_runFastInterpRc_eq_detOutcome pkg hDisjK hDisjCec hFreshGuest hc bs1 bs2 n hFit

end LeanQbe.T.Examples.FastInterp
