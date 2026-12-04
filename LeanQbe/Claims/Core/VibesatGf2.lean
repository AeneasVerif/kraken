module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Examples.Vibesat.Proof.Full
public import LeanQbe.T.Examples.Vibesat.NvVxg1.Vxg1AcceptNv
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6

/-!
# Vibesat GF(2) XOR, `VXG1` Verifier, Wasm SFI & C0 Solver Soundness (`Core/VibesatGf2.lean`)

**Assurance Level:** **QBE** (typed IR `ModuleOk` / `Func.wp` / `Env.semScc` + pure GF(2) theory;
Kraken assembly-level `LinkedCert`s live in `LeanQbe/Claims/{X64,Arm64}/Vibesat.lean` and remain
parametric over an undischarged guest certificate).

## Plain-English Claim
1. `vibesatHostModule_ok`: The `436`-function Vibesat C0 host module (`vibesatHostModule`: `413`
   frozen Kissat leaf functions, `18` `XorGaussWasm` witness-verifier/commit functions, and `5`
   `Vibesat.Src.Search` functions, with `1` external Wasm call `vibesat_wasm_xorgauss`) satisfies
   `ModuleOk vibesatHostEnv vibesatHostModule` (`Func.wp` for every function).
2. `vibesat_solve_bytes_unsat` & `vibesat_unsat_nv`: Executing `vibesat_solve_bytes.body` under
   `vibesatHostEnv` on disjoint DIMACS input and caller workspace returns `r ∈ {0, 10, 20}`,
   certifies `parseDimacs cnfBytes = some cnf ∧ cnf.Unsat` when `r = 20#64`, never calls `exit`,
   and preserves the frame; `vibesat_unsat_nv` witnesses `r = 20#64` on a concrete `8,192 B` heap.
3. `vibesat_verify_vxg1_wp`: Load-bearing Phase-3 host `VXG1` witness verifier WP soundness
   (`vibesatVerifyVxg1Spec`), certifying `res = 2#32 → (cnfOfClauses F_cur).Unsat` and
   `CommitStepTableOk` for accepted witness tables (`res ∈ {1#32, 2#32}`).
4. `unsat_of_xorVars_nil`, `xorVarsSound_of_parityMask`, `valid_wasm_semScc`, `host_wf`:
   Load-bearing GF(2) `u32` parity-mask `k`-XOR extraction (`k ∈ 3..5`) and empty-row contradiction
   (`0 = 1 → F.Unsat`), Wasm `XorGauss` guest SFI isolation (`Env.semScc`), and structural `Fn.Wf`.

## Trusted Definitions (TCB)
* `CNF`, `CNF.Unsat`, `parseDimacs`, `XorVarsSound`, `xorMaskClause`, `parityMask`
  (`Vibesat.Ref.XorF2`, `Kissat.Ref.Dimacs`).
* `vibesatVerifyVxg1Spec`, `CommitStepTableOk`, `WModule`, `WasmMemInv`, `WasmPost`,
  `WasmSandboxEnv`, `vibesatWasmExternSpec`, `Solver.solveBytesSpec`, `ModuleOk`, `Env.semScc`,
  `Fn.Wf` (restated inline below).
* `vibesatHostModule`, `vibesatHostEnv`, `vibesat_solve_bytes` (`Vibesat.{Src,Proof}.Full`).

## Explicit Non-Claims / Known Gaps
* **Reject-vacuity of `VXG1` retired (`vibesat_verify_vxg1_accept_nv`)**:
  `vibesatVerifyVxg1Spec` allows returning `res = 0#32`, so accept reachability is closed by
  `vibesat_verify_vxg1_accept_nv` (`3v8c` + `212 B` `VXG1` -> `res = 2#32` ACCEPT) and
  `vibesat_commit_vxg1_accept_nv` (`20#64` UNSAT, `h->inconsistent = 1#64`).
* **`#guard` status of `validLoweredRes` (`valid_wasm_semScc`)**: assumes
  `(h : validLoweredRes = .ok (wm, mod))`, checked by `#guard` (no Wasm `LinkedCert` here).
* **Parse-time unit NV (`vibesat_unsat_nv`)**: witnesses `20#64` on `(x1) ∧ (¬x1)` (`8,192 B`).
* **Core IR & UNSAT-only scope**: `vibesat_solve_bytes_unsat` proves UNSAT (`r = 20#64`), NOT SAT
  (`10#64`) or Wasm conformance; axioms `≤ std3` checked below. -/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.VibesatGf2

open Std.Sat
open Kraken
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.Full

public section

section KeyDefinitions

/-- Sparse GF(2) equation soundness: every satisfying assignment `α` of `F` gives XOR parity
`vs.foldl (fun acc v => acc != α v) false = rhs`. -/
theorem XorVarsSound_def (F : CNF Nat) (vs : List Nat) (rhs : Bool) :
    XorVarsSound F vs rhs ↔
      ∀ α : Nat → Bool, F.Sat α → vs.foldl (fun acc v => acc != α v) false = rhs := Iff.rfl

/-- Polarity bit-mask clause over `vs`: falsified by the assignment matching `mask`'s lower bits. -/
theorem xorMaskClause_def (vs : List Nat) (mask : Nat) :
    xorMaskClause vs mask =
      (List.range vs.length).map fun i => mkLit (vs[i]?.getD 0) (!((mask >>> i) % 2 == 1)) := rfl

/-- Canonical `u32` truth-table parity mask for `k ∈ 3..5` and forbidden parity `p`. -/
theorem parityMask_def (k : Nat) (p : Bool) :
    parityMask k p =
      if k = 3 then if p then 0x96#32 else 0x69#32
      else if k = 4 then if p then 0x6996#32 else 0x9669#32
      else if k = 5 then if p then 0x96696996#32 else 0x69969669#32
      else 0#32 := rfl

/-- Phase-3 `VXG1` witness verifier contract (`res = 0` rejects with frame preserved; `res = 2`
certifies `Unsat`; `res ≠ 0` certifies `CommitStepTableOk` when `nSteps ≠ 0`). -/
theorem vibesatVerifyVxg1Spec_def
    (h memBase memBytes outOff : BitVec 64) (outLen : BitVec 32)
    (m : Mem 64) (Q : Post [i32, i64, i32]) (X : XPost) :
    vibesatVerifyVxg1Spec (h, memBase, memBytes, outOff, outLen, ()) m Q X ↔
      ∃ (c : FullCfg) (F0 : CNF Nat) (F_cur : List (List Nat)) (ext : List (BitVec 64))
        (s : FullState) (memCap : BitVec 64) (R : Mem 64 → Prop),
        h = c.hdr ∧ FullM6HdrInvW c F0 F_cur ext s ∧ s.core.cur_level = 0 ∧
        memBytes.toNat ≤ memCap.toNat ∧ memBytes.toNat < 2 ^ 32 ∧ outOff.toNat < 2 ^ 32 ∧
        (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m ∧
        ∀ (res : BitVec 32) (stepOffAddr : BitVec 64) (nSteps : BitVec 32) m',
          (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
          (res = 0#32 → (FullM6HdrMem c ext s ⋆ region memBase memCap.toNat ⋆ R) m') →
          (res ≠ 0#32 →
            ∃ wmem : List UInt8,
              wmem.length = memCap.toNat ∧
              (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m' ∧
              (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
              (nSteps.toNat = 0 ∨
                ∃ off : Nat,
                  stepOffAddr = memBase + BitVec.ofNat 64 off ∧
                  CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur s.core.cur_vars)) →
          Q (res, stepOffAddr, nSteps, ()) m' := Iff.rfl

/-- Host-guest Wasm separation invariant (`WasmMemInv`): separates VM context `[memBase, memLen,
memCap]` and `region memBase memCap.toNat` from host frame `R` when `hasMem = true`. -/
theorem WasmMemInv_def (hasMem : Bool) (vmCtx memBase memLen memCap : BitVec 64)
    (R : Mem 64 → Prop) (mem : Mem 64) :
    WasmMemInv hasMem vmCtx memBase memLen memCap R mem ↔
      (if hasMem then
        memLen.toNat ≤ memCap.toNat ∧
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
           cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R) mem
      else R mem) := Iff.rfl

/-- Wasm sandbox postcondition (`WasmPost`): status in `{0#32, 1#32, 2#32}`, fuel ≤ entry fuel,
monotone `memLen ≤ memLen'`, and preserved `WasmMemInv`. -/
theorem WasmPost_def (hasMem : Bool) (vmCtx memBase memLen memCap fuel : BitVec 64)
    (retTys : List WValTy) (R : Mem 64 → Prop)
    (ys : Tup Val (wasmRetSig retTys)) (mem' : Mem 64) :
    WasmPost hasMem vmCtx memBase memLen memCap fuel retTys R ys mem' ↔
      ((ys.1 = 0#32 ∨ ys.1 = 1#32 ∨ ys.1 = 2#32) ∧
       ys.2.1.toNat ≤ fuel.toNat ∧
       ∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
         WasmMemInv hasMem vmCtx memBase memLen' memCap R mem') := Iff.rfl

/-- Fuel-bounded Wasm sandbox environment `WasmSandboxEnv m i`: maps each `fn ∈ m.funcs` to
`WasmFnSpec` (fuel `≤ i`, entry `WasmMemInv`, `WasmPost → Q`, no escaping traps). -/
theorem WasmSandboxEnv_def (m : WModule) (i : Nat) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (mem : Mem 64) (Q : Post bs) (X : XPost) :
    WasmSandboxEnv m i f as bs xs mem Q X ↔
      ∃ fn ∈ m.funcs,
        ∃ (ha : as = wasmAbiParams ((m.types[fn.typeIdx]?).getD {}))
          (hb : bs = wasmAbiResults ((m.types[fn.typeIdx]?).getD {})),
          f = fn.name ∧
          (ha ▸ xs).2.1.toNat ≤ i ∧
          ∃ (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop),
            WasmMemInv m.memory.isSome (ha ▸ xs).1 memBase memLen memCap R mem ∧
            ∀ ys mem',
              WasmPost m.memory.isSome (ha ▸ xs).1 memBase memLen memCap (ha ▸ xs).2.1
                ((m.types[fn.typeIdx]?).getD {}).results R ys mem' →
              (hb ▸ Q) ys mem' := Iff.rfl

/-- Pointwise contract refinement `Env.le Γ₁ Γ₂`: every valid call in `Γ₁` is valid in `Γ₂`. -/
theorem Env.le_def (Γ₁ Γ₂ : Env) :
    Env.le Γ₁ Γ₂ ↔ ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X := Iff.rfl

/-- Signature restriction `Env.restrict Γ allowed`: filters `Γ` to `(f, as, bs) ∈ allowed`. -/
theorem Env.restrict_def (Γ : Env) (allowed : List SigEntry) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.restrict Γ allowed f as bs xs m Q X ↔
      ((f, as, bs) ∈ allowed ∧ Γ f as bs xs m Q X) := Iff.rfl

/-- Unfolded fixed-point equation for `Env.semScc`: least fixed point of `Env.sccOp M Γext`
running `Func.wp` over internal calls in `Env.semScc M Γext` and externs in `Γext`. -/
theorem Env.semScc_fix (M : Module) (Γext : Env) (f : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.semScc M Γext f as bs xs m Q X ↔
      ((f, as, bs) ∈ M.fns.map Fn.sig ∧ ∃ fn ∈ M.fns, fn.name = f ∧
        ∃ (ha : fn.as = as) (hr : fn.rs = bs),
          Func.wp (Env.sccStep M (Env.semScc M Γext) Γext) fn.body (ha ▸ xs) m (hr ▸ Q) X) := by
  have hfix : Env.semScc M Γext = Env.sccOp M Γext (Env.semScc M Γext) := by
    simpa [Env.semScc] using Env.lfp_fix (sccOp_mono M Γext)
  exact iff_of_eq (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrFun hfix f) as) bs) xs) m) Q) X)

/-- PHOAS parametricity well-formedness: two instantiations of `fn.body` on related arguments
remain `Wf`-related. -/
theorem Fn.Wf_def (fn : Fn) :
    fn.Wf ↔
      ∀ (V₁ V₂ : Ty → Type) (L₁ L₂ : List Ty → Type)
        (xs₁ : Tup V₁ fn.as) (xs₂ : Tup V₂ fn.as),
        _root_.LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : Ctx L₁ L₂)
          (fn.body V₁ L₁ xs₁) (fn.body V₂ L₂ xs₂) := Iff.rfl

/-- Acyclic module soundness `ModuleOk Γ M`: unique names, and every `fn` is `Wf`, calls only
earlier functions or declared externs (`M.exits` for exits), and satisfies `Γ → Func.wp`. -/
theorem ModuleOk_def (Γ : Env) (M : Module) :
    ModuleOk Γ M ↔
      M.namesNodup ∧
      ∀ pre fn post, M.fns = pre ++ fn :: post →
        fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
          ∀ xs m Q X, Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  ⟨fun h => ⟨h.nodup, h.fnsOk⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Vibesat host module shape: `436` C0 functions (`vibesatHostFns`), single Wasm extern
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

/-- Canonical Vibesat/Kissat UNSAT solver contract `Solver.solveBytesSpec`: disjoint DIMACS input
bytes and caller workspace region, return code in `{0#64, 10#64, 20#64}`, `20#64 → F.Unsat`,
deterministic unit-trace non-vacuity, and restored `(bytes ⋆ region ⋆ R)` frame. -/
theorem vibesatSolveBytesSpec_def
    (cnf_ptr cnf_len work_ptr work_len fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    Solver.solveBytesSpec (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q X ↔
      ∃ (w : List UInt8 × Nat) (R : Mem 64 → Prop),
        (cnf_len = BitVec.ofNat 64 w.1.length ∧
         work_len = BitVec.ofNat 64 w.2 ∧
         cnf_ptr.toNat + w.1.length < 2 ^ 64 ∧
         work_ptr.toNat + w.2 < 2 ^ 64) ∧
        ((bytes cnf_ptr w.1 ⋆ region work_ptr w.2) ⋆ R) m ∧
        ∀ (res : Tup Val [i64]) (_ : Unit) (m' : Mem 64),
          ((res.1 = 0#64 ∨ res.1 = 10#64 ∨ res.1 = 20#64) ∧
           (res.1 = 20#64 → ∃ cnf, parseDimacs w.1 = some cnf ∧ cnf.Unsat) ∧
           (Solver.UnitUnsatForced w.1 cnf_ptr work_ptr fuel w.2 → res.1 = 20#64)) →
          ((bytes cnf_ptr w.1 ⋆ region work_ptr w.2) ⋆ R) m' → Q res m' :=
  Iff.rfl

end KeyDefinitions

/-- Full `436`-function Vibesat C0 host module satisfies `ModuleOk vibesatHostEnv vibesatHostModule`
(see `ModuleOk_def`, `vibesatHostModule_def`, and `vibesatWasmExternSpec_def` above). -/
theorem vibesatHostModule_ok :
    ModuleOk vibesatHostEnv vibesatHostModule :=
  LeanQbe.T.Examples.Vibesat.Proof.Full.vibesatHostModule_ok

/-- C0 IR execution UNSAT soundness and memory frame preservation for `vibesat_solve_bytes` under
`vibesatHostEnv` (see `vibesatSolveBytesSpec_def` and `vibesatHostModule_ok` above). -/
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
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m')
      (fun _ _ _ _ => False) :=
  LeanQbe.T.Examples.Vibesat.Proof.Full.vibesat_solve_bytes_unsat hcfit hwfit hm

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
  LeanQbe.T.Examples.Vibesat.Proof.Full.vibesat_unsat_nv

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
theorem vibesat_verify_vxg1_wp (Γ : Env) (hDeps : Γ.Sat xorGaussDeps)
    (hSpecs : Γ.Sat xorGaussSpecs) (a : Tup Val [i64, i64, i64, i64, i32]) (m : Mem 64)
    (Q : Post [i32, i64, i32]) (X : XPost) (hPre : vibesatVerifyVxg1Spec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vibesat_verify_vxg1_body a m Q X :=
  LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6.vibesat_verify_vxg1_wp Γ hDeps hSpecs a m Q X hPre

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
