module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
public import LeanQbe.T.Examples.Vibesat.Src.Full
public import LeanQbe.T.Examples.Vibesat.Proof.Full
import LeanQbe.T.Examples.Vibesat.Proof.XorF2

/-!
# Vibesat GF(2) XOR, Wasm SFI & C0 Solver Soundness (`LeanQbe/Claims/Core/VibesatGf2.lean`)

## Plain-English Claim
1. `vibesatHostModule_ok`: The `436`-function Vibesat C0 host module (`vibesatHostModule`: `413`
   frozen Kissat leaf functions, `18` `XorGaussWasm` witness-verifier/commit functions, and `5`
   `Vibesat.Src.Search` functions, with `1` external Wasm call `vibesat_wasm_xorgauss`) satisfies
   `ModuleOk vibesatHostEnv vibesatHostModule` (`Func.wp` for every function).
2. `vibesat_solve_bytes_unsat`: Executing `vibesat_solve_bytes.body` under `vibesatHostEnv` on
   disjoint DIMACS input `bytes cnf_ptr cnfBytes` and caller workspace `region work_ptr wlen`
   returns `r ∈ {0#64, 10#64, 20#64}`, witnesses `parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`
   whenever `r = 20#64`, never calls `exit`, and preserves `(bytes ⋆ region ⋆ R)`.
3. `vibesat_unsat_nv`: Concrete `8,192 B` `Mem 64` accepting UNSAT witness (`r = 20#64`).
4. `unsat_of_xorVars_nil`, `xorPackedRowSound_xor`, `valid_wasm_semScc`, `host_wf`: Pure GF(2)
   parity-row soundness, Wasm `XorGauss` guest SFI isolation (`Env.semScc`), and `Fn.Wf`.

## Trusted Definitions (TCB)
* `CNF`, `CNF.Unsat`, `parseDimacs`, `XorVarsSound`, `XorPackedRowSound`, `rowU64`
  (`Vibesat.Ref.XorF2`, `Kissat.Ref.Dimacs`).
* `WModule`, `WasmMemInv`, `WasmPost`, `WasmSandboxEnv`, `vibesatWasmExternSpec`,
  `Solver.solveBytesSpec`, `ModuleOk`, `Env.semScc`, `Fn.Wf` (restated inline below).
* `vibesatHostModule`, `vibesatHostEnv`, `vibesat_solve_bytes` (`Vibesat.{Src,Proof}.Full`).

## Explicit Non-Claims / Known Gaps (at `80e12366`)
* **Core IR scope & machine-code claims**: `Claims/Core/VibesatGf2.lean` exposes typed IR
  `ModuleOk` / `Func.wp` / `Env.semScc` and GF(2) theorems; dual-arch x86-64/Arm64 `LinkedCert`
  soundness and concrete UNSAT execution theorems (`vibesat_x64_*`, `vibesat_arm64_*`) live in
  `LeanQbe/Claims/X64/Vibesat.lean` and `LeanQbe/Claims/Arm64/Vibesat.lean`.
* **UNSAT-only & Wasm SFI**: `vibesat_solve_bytes_unsat` proves UNSAT soundness (`r = 20#64`), not
  SAT model soundness (`r = 10#64`); `valid_wasm_semScc` proves SFI memory isolation rather than
  functional Wasm conformance. Standard Lean kernel axioms (`≤ std3`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.VibesatGf2

open Std.Sat
open Kraken
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Wasm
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

/-- Logical `64`-bit row word decoded from two `u32` words `(lo, hi)` at `scr[rbase + 2 * w]`. -/
theorem rowU64_def (scr : List (BitVec 32)) (rbase w : Nat) :
    rowU64 scr rbase w =
      ((scr[rbase + 2 * w]?.getD 0#32).setWidth 64 |||
        (((scr[rbase + 2 * w + 1]?.getD 0#32).setWidth 64) <<< 32)) := rfl

/-- Column bit `c` in packed `64`-bit words starting at `scr[rbase ..]`. -/
theorem rowBit_def (scr : List (BitVec 32)) (rbase c : Nat) :
    rowBit scr rbase c = (rowU64 scr rbase (c / 64)).getLsbD (c % 64) := rfl

/-- Packed GF(2) row soundness: every satisfying assignment `α` of `F` evaluates the XOR of active
column variables (`0 ..< ncols` via `c2v`) equal to the RHS bit at column `ncols`. -/
theorem XorPackedRowSound_def (F : CNF Nat) (c2v scr : List (BitVec 32)) (rbase ncols : Nat) :
    XorPackedRowSound F c2v scr rbase ncols ↔
      ∀ α : Nat → Bool, F.Sat α →
        (((List.range ncols).foldl (fun acc c =>
            if rowBit scr rbase c then acc != α (c2v[c]?.getD 0#32).toNat else acc) false) !=
          rowBit scr rbase ncols) = false := Iff.rfl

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
for `vibesat_solve_bytes` under `vibesatHostEnv`. -/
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

/-- Bitwise XOR of two sound packed GF(2) rows preserves `XorPackedRowSound`
(see `XorPackedRowSound_def` and `rowU64_def` above). -/
theorem xorPackedRowSound_xor {F : CNF Nat} {c2v scr1 scr2 scr' : List (BitVec 32)}
    {b1 b2 b' ncols words64 : Nat} (hw : words64 = (ncols + 64) / 64)
    (h1 : XorPackedRowSound F c2v scr1 b1 ncols)
    (h2 : XorPackedRowSound F c2v scr2 b2 ncols)
    (hxor : ∀ w < words64, rowU64 scr' b' w = rowU64 scr1 b1 w ^^^ rowU64 scr2 b2 w) :
    XorPackedRowSound F c2v scr' b' ncols :=
  LeanQbe.T.Examples.Vibesat.Ref.xorPackedRowSound_xor hw h1 h2 hxor

/-- Decoded/lowered valid XorGauss Wasm guest satisfies `Env.semScc` SFI containment
(see `WasmSandboxEnv_def`, `Env.le_def`, `Env.restrict_def`, and `Env.semScc_fix` above). -/
theorem valid_wasm_semScc {wm : WModule} {mod : Module}
    (h : validLoweredRes = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  valid_decodeNormalizeAndLowerWasm_semScc h Γext

/-- Structural `Fn.Wf` (`Fn.Wf_def`) for every function in `vibesatHostModule`. -/
theorem host_wf : ∀ f ∈ vibesatHostModule.fns, f.Wf :=
  vibesatHostModule_wf

end

#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesatHostModule_ok
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesat_solve_bytes_unsat
#print axioms LeanQbe.Claims.Core.VibesatGf2.vibesat_unsat_nv
#print axioms LeanQbe.Claims.Core.VibesatGf2.unsat_of_xorVars_nil
#print axioms LeanQbe.Claims.Core.VibesatGf2.xorPackedRowSound_xor
#print axioms LeanQbe.Claims.Core.VibesatGf2.valid_wasm_semScc
#print axioms LeanQbe.Claims.Core.VibesatGf2.host_wf

end LeanQbe.Claims.Core.VibesatGf2
