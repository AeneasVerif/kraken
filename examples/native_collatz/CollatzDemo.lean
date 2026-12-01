module

public import LeanQbe.T.Amd64.CollatzNative
public meta import Lean
public meta import LeanQbeNative
public meta import LeanQbe.T.Amd64.CollatzNative

/-!
# End-to-End WP-Guarded Native Execution Showcase (`CollatzDemo`)

Demonstrates the complete domain-gated WP native execution loop in ~120 lines:
1. Verifies in the kernel (`Lean.Kernel.check`, `collectAxioms ⊆ std3`, closed term)
   that `collatzImage_spec n fuel` proves memory safety, SysV x86-64 ABI preservation,
   per-input totality (`wp_total`), and soundness of the 99-byte `collatzImage`.
2. Checks `collatzDom #[] = true` before running `collatzImage.text` in-process via
   `LeanQbeNative` (`23` lines of C, `Init`-only, zero ELF/linker/FFI glue).
3. Observes return register `rc = 1#64`, mints ONLY the operational observation axiom
   `CodeImage.Returns collatzImage x64Sem "collatz_check" (collatzAbi n fuel) #[] 1#64`
   (relational `mayReturn`: asserts only that `1#64` is a *possible* outcome, compatible with
   nondeterminism), and derives `collatzReachesOne fuel n` via `CodeImage.post_of_returns`.
-/

set_option autoImplicit false

namespace CollatzDemo

open Lean Lean.Meta Lean.Elab.Tactic
open LeanQbe.T.Native LeanQbe.T.Examples.CollatzNative LeanQbe.T.Amd64.CollatzNative

/-! ## 1. Bare-Minimum WP-Guarded Native Tactic (`native_collatz`) -/

private meta def std3Axioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Execute verified x86-64 `collatzImage` on `(n, fuel)` via `LeanQbeNative`, verify the WP
theorem is closed, kernel-valid, and `<= std3` before `mmap`, check `collatzDom #[] = true`,
mint ONLY `CodeImage.Returns ... 1#64`, and close the goal via `CodeImage.post_of_returns`. -/
private meta def runAttestedCollatz (fuelNat nNat : Nat) : MetaM Expr := do
  unless nNat < 2 ^ 64 && fuelNat < 2 ^ 64 do
    throwError "native_collatz: inputs ({nNat}, {fuelNat}) exceed u64"
  let nExpr := mkApp (mkConst ``UInt64.ofNat) (mkNatLit nNat)
  let fuelExpr := mkApp (mkConst ``UInt64.ofNat) (mkNatLit fuelNat)
  let hSpec := mkApp2 (mkConst ``collatzImage_spec) nExpr fuelExpr
  -- 1. Verify the WP proof term is closed, kernel-valid, and `<= std3` BEFORE executing.
  if hSpec.hasFVar || hSpec.hasMVar || hSpec.hasLevelMVar then
    throwError "native_collatz: WP proof term is not closed"
  match Lean.Kernel.check (← getEnv) {} hSpec with
  | .error ex => throwError "native_collatz: kernel check of WP proof failed: {ex.toMessageData {}}"
  | .ok _ => pure ()
  let wpAxioms ← Lean.collectAxioms ``collatzImage_spec
  for ax in wpAxioms do
    unless ax ∈ std3Axioms do
      throwError "native_collatz: WP theorem uses non-std3 axiom `{ax}`"
  -- 2. Verify domain validity `collatzDom #[] = true` before executing or minting.
  unless collatzDom #[] == true do
    throwError "native_collatz: input domain check `collatzDom #[]` failed"
  -- 3. Execute the verified position-independent x86-64 machine code in-process.
  let some off := collatzImage.entry? "collatz_check"
    | throwError "native_collatz: missing entry point `collatz_check`"
  let n : UInt64 := UInt64.ofNat nNat
  let fuel : UInt64 := UInt64.ofNat fuelNat
  let code ← LeanQbe.Native.Code.load .x86_64 collatzImage.text
  let res ← code.run off #[] #[.imm n, .imm fuel]
  unless res.rc == 1 do
    throwError "native_collatz: collatz_check({nNat}, {fuelNat}) returned {res.rc} (expected 1)"
  -- 4. Mint ONE operational observation axiom: `collatzImage.Returns x64Sem ... #[] 1#64`.
  let abiExpr := mkApp2 (mkConst ``collatzAbi) nExpr fuelExpr
  let emptyIns ← mkArrayLit (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) []
  let one64 := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)
  let obsType := mkAppN (mkConst ``CodeImage.Returns)
    #[mkConst ``collatzImage, mkConst ``x64Sem, mkStrLit "collatz_check", abiExpr, emptyIns, one64]
  let obsName ← Lean.mkAuxDeclName (kind := `_native_obs)
  Lean.addDecl (.axiomDecl {
    name := obsName, levelParams := [], type := obsType, isUnsafe := false
  })
  -- 5. Derive `collatzReachesOne fuelNat nNat` in the kernel via `CodeImage.post_of_returns`.
  let hDom := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let hPost := mkAppN (mkConst ``CodeImage.post_of_returns)
    #[mkConst ``collatzImage, mkConst ``x64Sem, mkConst ``collatzDom, mkStrLit "collatz_check",
      abiExpr, (← mkFreshExprMVar none), emptyIns, one64, hSpec, hDom, mkConst obsName]
  let hRfl := mkApp2 (mkConst ``Eq.refl [.succ .zero])
    (mkApp (mkConst ``BitVec) (mkNatLit 64)) one64
  let prf := mkApp hPost hRfl
  check prf
  return prf

public section

/-- Close a concrete goal `collatzReachesOne fuel n` by executing verified x86-64 machine code. -/
syntax "native_collatz" : tactic

end

elab_rules : tactic
  | `(tactic| native_collatz) => withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let_expr collatzReachesOne fuelE nE := target
      | throwError "native_collatz: expected goal `collatzReachesOne fuel n`, got {target}"
    let some fuelNat ← (Meta.evalNat fuelE).run
      | throwError "native_collatz: `fuel` must be a concrete Nat literal"
    let some nNat ← (Meta.evalNat nE).run
      | throwError "native_collatz: `n` must be a concrete Nat literal"
    let prf ← runAttestedCollatz fuelNat nNat
    closeMainGoal `native_collatz prf

/-! ## 2. Live End-to-End Native Proofs & Axiom Audits -/

public section

/-- `27` reaches `1` in `111` Collatz steps (checked natively with fuel `200`). -/
theorem collatz_27 : collatzReachesOne 200 27 := by native_collatz

/-- `837799` reaches `1` in `524` Collatz steps (checked natively with fuel `1000`). -/
theorem collatz_837799 : collatzReachesOne 1000 837799 := by native_collatz

/-- Negative test: insufficient fuel (`50 < 111`) fails cleanly without minting any axiom. -/
theorem collatz_27_fuel50_rejected : True := by
  fail_if_success
    have : collatzReachesOne 50 27 := by native_collatz
  trivial

end

run_meta do
  let env ← getEnv
  if env.contains `CollatzDemo.collatz_27_fuel50_rejected._native_obs_1 then
    throwError "unexpected observation axiom minted for failed run (27, 50)"
  IO.println s!"collatzImage: {collatzImage.text.size} bytes (x86-64, 0 relocs)"

#print axioms collatzImage_spec
#print axioms collatz_nonvacuous
#print axioms collatzProc_nonVacuous
#print axioms collatz_27
#print axioms collatz_837799
#print axioms collatz_27_fuel50_rejected

end CollatzDemo
