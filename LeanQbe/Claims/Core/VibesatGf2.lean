module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Examples.Vibesat.Proofs.Full
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.NvVxg1.Vxg1AcceptNv
import LeanQbe.T.Examples.Vibesat.Proofs.Lib.XorF2

/-!
# Vibesat GF(2) XOR, `VXG1` Verifier, Wasm SFI & C0 Solver Soundness (`Core/VibesatGf2.lean`)

**Assurance Level:** **QBE** (typed IR `ModuleOk` / `Func.wp` / `Env.semScc` + pure GF(2) theory;
Kraken assembly-level `LinkedCert`s live in `LeanQbe/Claims/{X64,Arm64}/Vibesat.lean` and remain
parametric over an undischarged guest certificate).

## Plain-English Claim
1. `vibesatHostModule_ok`: The `438`-function Vibesat C0 host module (`vibesatHostModule`: `413`
   Kissat leaves, `18` `XorGaussWasm` witness functions, `2` `Cardinality` functions, `5`
   `Vibesat.Src.Search` functions, and `1` Wasm extern `vibesat_wasm_xorgauss`) satisfies
   `ModuleOk vibesatHostEnv vibesatHostModule`.
2. `vibesat_solve_bytes_unsat` & `vibesat_unsat_nv`: Executing `vibesat_solve_bytes.body` under
   `vibesatHostEnv` returns `r ∈ {0, 10, 20}`, certifies `cnf.Unsat` on `r = 20#64` and
   `∃ α, cnf.Sat α` on `r = 10#64`, never calls `exit`, and preserves the heap frame;
   `vibesat_unsat_nv` witnesses `r = 20#64` on a concrete `8,192 B` heap.
3. `vibesat_verify_vxg1_wp`: Phase-3 host `VXG1` witness verifier soundness (`res = 2#32 → Unsat`).
4. `unsat_of_xorVars_nil`, `xorVarsSound_of_parityMask`, `valid_wasm_semScc`, `host_wf`:
   GF(2) `u32` parity-mask `k`-XOR extraction (`k ∈ 3..5`) and contradiction, Wasm `XorGauss`
   guest SFI isolation (`Env.semScc`), and structural `Fn.Wf`.

## Trusted Definitions (TCB)
* `CNF`, `CNF.Unsat`, `CNF.Sat`, `parseDimacs`, `XorVarsSound`, `xorMaskClause`, `parityMask`
  (`Vibesat.Ref.XorF2`, `Kissat.Ref.Dimacs`).
* `vibesatVerifyVxg1Spec`, `CommitStepTableOk`, `WModule`, `WasmMemInv`, `WasmPost`,
  `WasmSandboxEnv`, `vibesatWasmExternSpec`, `Solver.solveBytesDualSpec`, `ModuleOk`, `Env.semScc`
  (with shared defs restated in `Core/VibesatGf2Defs.lean`).
* `vibesatHostModule`, `vibesatHostEnv`, `vibesat_solve_bytes` (`Vibesat.{Src,Proofs}.Full`).

## Explicit Non-Claims / Known Gaps
* **Reject-vacuity retired (`vibesat_verify_vxg1_accept_nv`)**: `3v8c` + `212 B` `VXG1` witnesses
  `res = 2#32` ACCEPT and `vibesat_commit_vxg1_accept_nv` witnesses `20#64` UNSAT (`1#64`).
* **`#guard` status (`valid_wasm_semScc`) & NV (`vibesat_unsat_nv`)**: `validLoweredRes` is checked
  by `#guard`; `vibesat_unsat_nv` tests `(x1) ∧ (¬x1)` (`8,192 B`, skips Wasm).
* **Core IR scope**: Covers C0 IR & GF(2), not machine code or Wasm conformance; axioms `≤ std3`. -/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.VibesatGf2

open Std.Internal.Sat
open Kraken
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proofs.Full

public section

section KeyDefinitions

/-- Vibesat host module shape: `438` C0 functions (`vibesatHostFns`), single Wasm extern
`vibesat_wasm_xorgauss`, and empty exit list (`exits = []`). -/
theorem vibesatHostModule_def :
    vibesatHostModule =
      { fns := vibesatHostFns
      , externs := [LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm.vibesat_wasm_extern]
      , exits := [] } := rfl

/-- Extern Wasm sandbox contract for `vibesat_wasm_xorgauss`: requires `WasmMemInv true`
(separating guest linear memory from host frame `R`) and guarantees `WasmPost`. -/
theorem vibesatWasmExternSpec_def (vmCtx fuel : BitVec 64) (a2 a3 a4 : BitVec 32)
    (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost) :
    vibesatWasmExternSpec (vmCtx, fuel, a2, a3, a4, ()) m Q X ↔
      ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
        WasmMemInv true vmCtx memBase memLen memCap R m ∧
        ∀ ys m', WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m' :=
  Iff.rfl

/-- Canonical Vibesat/Kissat dual SAT+UNSAT contract `Solver.solveBytesDualSpec`: disjoint DIMACS
input bytes and caller workspace region, return in `{0, 10, 20}`, `20#64 → Unsat`,
`10#64 → ∃ cnf α, Sat α`, deterministic unit-trace NV, and restored `(bytes ⋆ region ⋆ R)`. -/
theorem vibesatSolveBytesSpec_def
    (cnf_ptr cnf_len work_ptr work_len fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    Solver.solveBytesDualSpec (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q X ↔
      ∃ (w : List UInt8 × Nat) (R : Mem 64 → Prop),
        (cnf_len = BitVec.ofNat 64 w.1.length ∧
         work_len = BitVec.ofNat 64 w.2 ∧
         cnf_ptr.toNat + w.1.length < 2 ^ 64 ∧
         work_ptr.toNat + w.2 < 2 ^ 64) ∧
        ((bytes cnf_ptr w.1 ⋆ region work_ptr w.2) ⋆ R) m ∧
        ∀ (res : Tup Val [i64]) (_ : Unit) (m' : Mem 64),
          (((res.1 = 0#64 ∨ res.1 = 10#64 ∨ res.1 = 20#64) ∧
            (res.1 = 20#64 → ∃ cnf, parseDimacs w.1 = some cnf ∧ cnf.Unsat) ∧
            (Solver.UnitUnsatForced w.1 cnf_ptr work_ptr fuel w.2 → res.1 = 20#64)) ∧
           (res.1 = 10#64 → ∃ cnf α, parseDimacs w.1 = some cnf ∧ cnf.Sat α)) →
          ((bytes cnf_ptr w.1 ⋆ region work_ptr w.2) ⋆ R) m' → Q res m' :=
  Iff.rfl

end KeyDefinitions

/-- Full `438`-function Vibesat C0 host module satisfies `ModuleOk vibesatHostEnv vibesatHostModule`
(see `ModuleOk_def`, `vibesatHostModule_def`, and `vibesatWasmExternSpec_def` above). -/
theorem vibesatHostModule_ok :
    ModuleOk vibesatHostEnv vibesatHostModule :=
  LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesatHostModule_ok

/-- C0 IR execution dual SAT+UNSAT soundness and memory frame preservation for `vibesat_solve_bytes`
under `vibesatHostEnv` (see `vibesatSolveBytesSpec_def` and `vibesatHostModule_ok` above). -/
theorem vibesat_solve_bytes_unsat
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8}
    {wlen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp vibesatHostEnv LeanQbe.T.Examples.Vibesat.Src.Search.vibesat_solve_bytes.body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
          (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesat_solve_bytes_unsat hcfit hwfit hm

/-- Concrete `8,192 B` `Mem 64` accepting UNSAT execution witness (`r = 20#64`, `XPost := False`)
for `vibesat_solve_bytes` on `(x1) ∧ (¬x1)` (parse-time `UnitUnsatForced`; does not enter Wasm). -/
theorem vibesat_unsat_nv :
    Func.wp vibesatHostEnv LeanQbe.T.Examples.Vibesat.Src.Search.vibesat_solve_bytes.body
      (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
        nvM6UnsatWorkPtr, BitVec.ofNat 64 nvM6WorkLen, 16#64, ())
      nvM6UnsatInitMem
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          r = 20#64 ∧ nvM6UnsatCnf.Unsat ∧
          (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr nvM6WorkLen) m')
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Vibesat.Proofs.Full.vibesat_unsat_nv

/-- An empty GF(2) XOR parity constraint (`0 = 1`) proves `F.Unsat` (`XorVarsSound_def`). -/
theorem unsat_of_xorVars_nil {F : CNF Nat} (h : XorVarsSound F [] true) : F.Unsat :=
  LeanQbe.T.Examples.Vibesat.Ref.unsat_of_xorVars_nil h

/-- Load-bearing GF(2) `k`-XOR extraction (`k ∈ 3..5`): a `u32` seen-bitmask covering
`parityMask vs.length p` (with every set bit witnessing clause entailment) certifies
`XorVarsSound F vs (!p)` (`xorMaskClause_def`, `parityMask_def`). -/
theorem xorVarsSound_of_parityMask {F : CNF Nat} {vs : List Nat} {seen : BitVec 32}
    {p : Bool} (hk3 : 3 ≤ vs.length) (hk5 : vs.length ≤ 5)
    (hpm : (seen &&& parityMask vs.length p) = parityMask vs.length p)
    (hent : ∀ m < 2 ^ vs.length, seen.getLsbD m = true →
      F.EntailsClause (cnfClause (xorMaskClause vs m))) :
    XorVarsSound F vs (!p) :=
  LeanQbe.T.Examples.Vibesat.Ref.xorVarsSound_of_parityMask hk3 hk5 hpm hent

/-- Phase-3 host `VXG1` verifier WP soundness (`vibesatVerifyVxg1Spec_def`; accept reachability
witnessed below by `vibesat_verify_vxg1_accept_nv` returning `res = 2#32`). -/
theorem vibesat_verify_vxg1_wp (Γ : Env) (hDeps : Γ.Sat Proofs.XorGaussWasm.deps)
    (hSpecs : Γ.Sat Spec.XorGaussWasm.specs) (a : Tup Val [i64, i64, i64, i64, i32]) (m : Mem 64)
    (Q : Post [i32, i64, i32]) (X : XPost) (hPre : vibesatVerifyVxg1Spec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vibesat_verify_vxg1_body a m Q X :=
  Proofs.XorGaussWasm.verify_vxg1_wp_of_deps Γ hDeps hSpecs a m Q X hPre

/-- Decoded/lowered valid XorGauss Wasm guest satisfies `Env.semScc` SFI containment, conditional
on `h : validLoweredRes = .ok (wm, mod)` (checked only by `#guard`, not proved in kernel). -/
theorem valid_wasm_semScc {wm : WModule} {mod : Module}
    (h : validLoweredRes = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  valid_decodeNormalizeAndLowerWasm_semScc h Γext

/-- Structural `Fn.Wf` (`Fn.Wf_def`) for every function in `vibesatHostModule`. -/
theorem host_wf : ∀ f ∈ vibesatHostModule.fns, f.Wf :=
  vibesatHostModule_wf

/-- Legacy compatibility alias (unused in the Vibesat C0 pipeline; superseded by
`xorVarsSound_of_parityMask` and `vibesat_verify_vxg1_wp`, retained for manifest compatibility). -/
theorem xorPackedRowSound_xor {F : CNF Nat} {c2v scr1 scr2 scr' : List (BitVec 32)}
    {b1 b2 b' ncols words64 : Nat} (hw : words64 = (ncols + 64) / 64)
    (h1 : XorPackedRowSound F c2v scr1 b1 ncols)
    (h2 : XorPackedRowSound F c2v scr2 b2 ncols)
    (hxor : ∀ w < words64, rowU64 scr' b' w = rowU64 scr1 b1 w ^^^ rowU64 scr2 b2 w) :
    XorPackedRowSound F c2v scr' b' ncols :=
  LeanQbe.T.Examples.Vibesat.Ref.xorPackedRowSound_xor hw h1 h2 hxor

/-- NV `VXG1` accept (`3v8c` + `212 B` `VXG1`): pins `vibesat_verify_vxg1` -> `res = 2#32`. -/
theorem vibesat_verify_vxg1_accept_nv (Q : Post [i32, i64, i32]) (X : XPost)
    (hwp : Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
      XorGaussWasm.Part2.vibesat_verify_vxg1_body NvVxg1.vxgVerifyArgs NvVxg1.vxgVerifyInitMem
      Q X) :
    ∃ m' : Mem 64, NvVxg1.vxgVerifyOutSlab.Rel m' ∧
      m'.loadBytes NvVxg1.vxgWasmBase 212 = some NvVxg1.vxg212Bytes ∧
      Q (2#32, NvVxg1.vxgStepOffAddr, 1#32, ()) m' :=
  NvVxg1.vibesat_verify_vxg1_accept_nv Q X hwp

/-- NV `VXG1` commit (`20#64` UNSAT, `h->inconsistent = 1#64`). -/
theorem vibesat_commit_vxg1_accept_nv (Q : Post [i64]) (X : XPost)
    (hwp : Func.wp (Env.ofModule vibesatHostModule vibesatHostEnv)
      XorGaussWasm.Part2.vibesat_commit_vxg1_body NvVxg1.vxgCommitArgs NvVxg1.vxgCommitInitMem
      Q X) :
    ∃ m' : Mem 64, NvVxg1.vxgCommitOutSlab.Rel m' ∧
      loadVal m' i64 (NvVxg1.vxgHdrAddr + 1024#64) = some 1#64 ∧ Q (20#64, ()) m' :=
  NvVxg1.vibesat_commit_vxg1_accept_nv Q X hwp

end

/-- info: 'LeanQbe.Claims.Core.VibesatGf2.vibesatHostModule_ok' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesatHostModule_ok
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.vibesat_solve_bytes_unsat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesat_solve_bytes_unsat
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.vibesat_unsat_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesat_unsat_nv
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.unsat_of_xorVars_nil' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.unsat_of_xorVars_nil
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.xorVarsSound_of_parityMask' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.xorVarsSound_of_parityMask
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.vibesat_verify_vxg1_wp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesat_verify_vxg1_wp
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.valid_wasm_semScc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.valid_wasm_semScc
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.host_wf' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.host_wf
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.xorPackedRowSound_xor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.xorPackedRowSound_xor
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.vibesat_verify_vxg1_accept_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesat_verify_vxg1_accept_nv
/-- info: 'LeanQbe.Claims.Core.VibesatGf2.vibesat_commit_vxg1_accept_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesat_commit_vxg1_accept_nv

end LeanQbe.Claims.Core.VibesatGf2
