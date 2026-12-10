/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SundanceTactic.Tactic
public meta import SundanceTactic.Tactic
public meta import Lean

/-!
# End-to-end `QF_BV` / `QF_UFBV` (`BitVec w`) tests (`SundanceTacticTest/BitVec.lean`)

Tests `SundanceTactic.Reify.reifyBV` and `BitVec` comparisons in `reifyP` end-to-end through the
Sundance `QF_BV` / `BvTheoryElim` solver and the verified `CheckCoreExt` checker (`StepOp.subArt`):
literals, bitwise ops, modular arithmetic, SMT-LIB division/remainder, concatenation across
multiple widths, shifts (`<<<`, `>>>`, `BitVec.sshiftRight'`, constant-`Nat` shifts), unsigned and
signed comparisons, `QF_UFBV` congruence, `BitVec 0` uninterpreted-sort fallback, negative SAT
goals, and the `HDiv.hDiv` (`x / 0#8 = 0#8` vs `BitVec.smtUDiv`) soundness regression. Every
positive theorem is verified with `#assert_sundance_axioms` (`<= std3` plus one checker
observation axiom).
-/

set_option autoImplicit false

open Lean Elab Command

/-- Fail unless the axioms of `n` are standard plus exactly one `runExec` observation axiom
(`_interp_obs*` or `_native_obs*`; only the given kind if `interp` / `native` is given). -/
elab "#assert_sundance_axioms " n:ident kind:(ppSpace ident)? : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo n
  let axs ← collectAxioms n
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let obs := axs.filter fun a => !std.contains a
  let kinds := match kind.map (·.getId.toString) with
    | some k => [s!"_{k}_obs"]
    | none => ["_interp_obs", "_native_obs"]
  let isObs (a : Name) : Bool := match privateToUserName a with
    | .str _ s => kinds.any fun k => s.startsWith k
    | _ => false
  unless obs.all isObs do
    throwError "unexpected axioms {obs}"
  unless obs.size == 1 do throwError "expected one observation axiom, got {obs}"

/-! ## Core `QF_BV` bitwise, arithmetic, shifts, concatenation & comparisons -/

theorem bv8_add_comm (x y : BitVec 8) : x + y = y + x := by sundance
#assert_sundance_axioms bv8_add_comm

theorem bv32_xor_self (x : BitVec 32) : x ^^^ x = 0#32 := by sundance
#assert_sundance_axioms bv32_xor_self

theorem bv64_de_morgan (x y : BitVec 64) : ~~~(x &&& y) = ~~~x ||| ~~~y := by sundance
#assert_sundance_axioms bv64_de_morgan

theorem bv8_ult_trans (x y z : BitVec 8) (h₁ : x < y) (h₂ : y ≤ z) : x.ult z = true := by
  sundance
#assert_sundance_axioms bv8_ult_trans

theorem bv16_slt_neg (x : BitVec 16) (h : x = -1#16) :
    x.slt 0#16 = true ∧ (0#16).sle (-1#16) = false := by
  sundance
#assert_sundance_axioms bv16_slt_neg

theorem bv_concat_eq (a b : BitVec 8) (h₁ : a = 0xab#8) (h₂ : b = 0xcd#8) :
    a ++ b = 0xabcd#16 := by
  sundance
#assert_sundance_axioms bv_concat_eq

theorem bv8_sub_neg (x y : BitVec 8) : x - y = x + -y := by sundance
#assert_sundance_axioms bv8_sub_neg

theorem bv8_mul_distrib (x y z : BitVec 8) : x * (y + z) = x * y + x * z := by sundance
#assert_sundance_axioms bv8_mul_distrib

theorem bv8_shl_mask (x : BitVec 8) : (x <<< (2 : Nat)) &&& 3#8 = 0#8 := by sundance
#assert_sundance_axioms bv8_shl_mask

theorem bv8_shl_mul_pow2 (x k : BitVec 8) (hk : k < 8#8) : x <<< k = x * (1#8 <<< k) := by sundance
#assert_sundance_axioms bv8_shl_mul_pow2

theorem bv8_shifts (x : BitVec 8) (h : x = 0x80#8) :
    x >>> 1#8 = 0x40#8 ∧ x.sshiftRight' 1#8 = 0xc0#8 ∧ x.sshiftRight (2 : Nat) = 0xe0#8 := by
  sundance
#assert_sundance_axioms bv8_shifts

theorem bv8_smt_div_rem (x : BitVec 8) (h : x = 7#8) :
    BitVec.smtUDiv x 0#8 = 0xff#8 ∧ x % 3#8 = 1#8 ∧
      (-7#8).smtSDiv 2#8 = -3#8 ∧ (-7#8).srem 2#8 = -1#8 ∧ (-7#8).smod 2#8 = 1#8 := by
  sundance
#assert_sundance_axioms bv8_smt_div_rem

/-! ## `QF_UFBV` & `BitVec 0` uninterpreted-sort fallback -/

theorem bv_uf_congr (x y : BitVec 16) (f : BitVec 16 → BitVec 16)
    (h : x + 1#16 = y + 1#16) : f x = f y := by
  sundance
#assert_sundance_axioms bv_uf_congr

theorem bv0_uf_congr (a b : BitVec 0) (f : BitVec 0 → BitVec 0) (h : a = b) : f a = f b := by
  sundance
#assert_sundance_axioms bv0_uf_congr

/-! ## Negative SAT countermodels (`BVMD`, `ABVM`) & `HDiv.hDiv` soundness regressions -/

-- `BVMD` (`QF_BV` counterexample)
/--
satisfiable (in the fragment: 2 hypotheses, 7 nodes)
counterexample:
  x := 0x00#8
  y := 0x00#8
-/
#guard_msgs (substring := true) in
example (x y : BitVec 8) (h : x ≤ y) : x < y := by sundance

-- `ABVM` (`QF_UFBV` counterexample with concrete `BitVec` function table)
/--
counterexample:
  x := 0x00#8
  f := [0x00#8 ↦ 0x01#8]
-/
#guard_msgs (substring := true) in
example (x : BitVec 8) (f : BitVec 8 → BitVec 8) (h : f x = 1#8) : x = 1#8 := by sundance

-- Lean `x / 0#8 = 0#8` (`BitVec.udiv`), whereas SMT-LIB `BitVec.smtUDiv x 0#8 = 0xff#8`.
-- `HDiv.hDiv` must NOT be reified as `Node.bvudiv`: `h : x / 0#8 = 0#8` (true in Lean!) must
-- remain satisfiable rather than falsely refuted, and neither `x / 0#8 = 0xff#8` nor
-- `x / 0#8 = 0#8` is proved by `QF_BV` division semantics.
/-- satisfiable -/
#guard_msgs (substring := true) in
example (x : BitVec 8) (h : x / 0#8 = 0#8) : False := by sundance

/-- satisfiable -/
#guard_msgs (substring := true) in
example (x : BitVec 8) : x / 0#8 = 0xff#8 := by sundance

/-- satisfiable -/
#guard_msgs (substring := true) in
example (x : BitVec 8) : x / 0#8 = 0#8 := by sundance
