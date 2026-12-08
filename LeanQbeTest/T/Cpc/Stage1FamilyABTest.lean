/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Stage1.HashCons
import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
import LeanQbe.T.Examples.Cpc.Stage1.Holes
import LeanQbe.T.Examples.Cpc.Stage1.Eval1Split
import LeanQbe.T.Examples.Cpc.Stage1.Lower
import LeanQbe.T.Examples.Cpc.Stage1.Emit
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.WfCore
import LeanQbe.T.Examples.Cpc.Ref.Validate
meta import LeanQbe.T.Examples.Cpc.Stage1.HashCons
meta import LeanQbe.T.Examples.Cpc.Stage1.CpcParse
meta import LeanQbe.T.Examples.Cpc.Stage1.Holes
meta import LeanQbe.T.Examples.Cpc.Stage1.Eval1Split
meta import LeanQbe.T.Examples.Cpc.Stage1.Lower
meta import LeanQbe.T.Examples.Cpc.Stage1.Emit
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.Cpc.Wire.Decode
meta import LeanQbe.T.Examples.Cpc.Wire.WfCore
meta import LeanQbe.T.Examples.Cpc.Ref.Validate

/-!
# CPC Phase 1 PR 1.12 Stage-1 Family A/B, `EVAL1` Split & `ASSUME` Hoisting Gate

1. Pure `#guard` unit tests verifying:
   - Family A/B classification (`isFamilyABRule`) and 1:1 `StepOpc` ↔ `Wire.StepOp` code parity.
   - `Eval1Split`: depth-1 `eval1` 1:1 emission, bottom-up single-op `eval1` + `cong`/`nary_cong` +
     `trans` decomposition over deep BV/Int/Bool terms, lazy `ite` branch pruning, `@bvsize`,
     DAG sharing (shared subterms proved once), and fail-closed rejection on bad folding/concls.
   - `ASSUME` hoisting: interleaved and in-scope `assume` commands hoisted to depth `0` at
     `steps[0 ..< nAsserts]` and persisting across `step-pop`, while forward/duplicate/colliding
     uses fail closed.
   - Family A/B constructor rule lowering, conclusion synthesis (`concl? = none`), and fail-closed
     negative checks across EqCore, Bool/Elim, 22 CNF rules, Clause/Resolution, Distinct, Absorb,
     and `aci_norm` (`SUB_AC` `0x0081`).
2. Live `#eval` gate over all `352 / 352` corpus proofs (plus `9 / 9` examples):
   - Verifies `352 / 352` compile and pass `validateCpc1Bytes` + `Wire.decodeProbBytes`/`Cert`.
   - Verifies exact pinned list of `58` Family A+B hole-free proofs (`G1.2`) and `>= 88.3%`
     non-hole kernel-checked steps (`G1.1`), plus single-op `eval1` invariant & `ASSUME` prefix.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.Stage1FamilyABTest

open LeanQbe.T.Examples.Cpc.Stage1
open LeanQbe.T.Examples.Cpc

private def isErr {α : Type} : Except String α → Bool
  | .ok _ => false
  | .error _ => true

private def lowerText (src : String) (mode : HolesMode := .phase1Holes) :
    Except String LoweredProof := do
  let script ← parseCpcBytes src.toUTF8
  lowerScript mode script

private def stepOpcMatchesWire (s1 : StepOpc) (w : Wire.StepOp) : Bool :=
  Wire.StepOp.ofUInt16? s1.toCode.toUInt16 == some w

/-! ## 1. Rule Classification & `Wire.StepOp` Parity Checks -/

#guard isFamilyABRule "refl"
#guard isFamilyABRule "symm"
#guard isFamilyABRule "trans"
#guard isFamilyABRule "cong"
#guard isFamilyABRule "nary_cong"
#guard isFamilyABRule "eq_resolve"
#guard isFamilyABRule "true_intro"
#guard isFamilyABRule "true_elim"
#guard isFamilyABRule "false_intro"
#guard isFamilyABRule "false_elim"
#guard isFamilyABRule "eq-refl"
#guard isFamilyABRule "and_intro"
#guard isFamilyABRule "and_elim"
#guard isFamilyABRule "implies_elim"
#guard isFamilyABRule "modus_ponens"
#guard isFamilyABRule "contra"
#guard isFamilyABRule "split"
#guard isFamilyABRule "process_scope"
#guard isFamilyABRule "ite_eq"
#guard isFamilyABRule "bool-double-not-elim"
#guard isFamilyABRule "bool-impl-false1"
#guard isFamilyABRule "bool-impl-true2"
#guard isFamilyABRule "ite-else-false"
#guard isFamilyABRule "cnf_and_pos"
#guard isFamilyABRule "cnf_ite_neg3"
#guard isFamilyABRule "resolution"
#guard isFamilyABRule "chain_resolution"
#guard isFamilyABRule "chain_m_resolution"
#guard isFamilyABRule "factoring"
#guard isFamilyABRule "reordering"
#guard isFamilyABRule "evaluate"
#guard isFamilyABRule "distinct_values"
#guard isFamilyABRule "distinct-card-conflict"
#guard isFamilyABRule "absorb"
#guard isFamilyABRule "aci_norm"
#guard isFamilyABRule "scope"

#guard !isFamilyABRule "bool-impl-false2"
#guard !isFamilyABRule "bool-impl-true1"
#guard !isFamilyABRule "bv-ult-zero-2"
#guard !isFamilyABRule "arith_poly_norm"
#guard !isFamilyABRule "bv_poly_norm"
#guard !isFamilyABRule "trust"

#guard stepOpcMatchesWire .assume .assume
#guard stepOpcMatchesWire .lemma .lemma
#guard stepOpcMatchesWire .push .push
#guard stepOpcMatchesWire .pop .pop
#guard stepOpcMatchesWire .refl .refl
#guard stepOpcMatchesWire .eqRefl .eqRefl
#guard stepOpcMatchesWire .processScope .processScope
#guard stepOpcMatchesWire .iteEq .iteEq
#guard stepOpcMatchesWire .boolDoubleNotElim .boolDoubleNotElim
#guard stepOpcMatchesWire .boolImplFalse1 .boolImplFalse1
#guard stepOpcMatchesWire .boolImplTrue2 .boolImplTrue2
#guard stepOpcMatchesWire .iteElseFalse .iteElseFalse
#guard stepOpcMatchesWire .cnfAndPos .cnfAndPos
#guard stepOpcMatchesWire .cnfEquivPos1 .cnfEquivPos1
#guard stepOpcMatchesWire .cnfXorNeg2 .cnfXorNeg2
#guard stepOpcMatchesWire .cnfIteNeg3 .cnfIteNeg3
#guard stepOpcMatchesWire .resolution .resolution
#guard stepOpcMatchesWire .chainMResolution .chainMResolution
#guard stepOpcMatchesWire .reordering .reordering
#guard stepOpcMatchesWire .eval1 .eval1
#guard stepOpcMatchesWire .distinctValues .distinctValues
#guard stepOpcMatchesWire .distinctCardConflict .distinctCardConflict
#guard stepOpcMatchesWire .absorb .absorb
#guard stepOpcMatchesWire .rare .rare
#guard stepOpcMatchesWire .subAc .subAc

/-! ## 2. `EVAL1` Splitting Tests (Depth 1, Multi-Op, `ite`, `@bvsize`, Sharing, Fail-Closed) -/

-- Depth-1 constant expressions and `@bvsize` lower 1:1 to a single `.eval1` step
#guard
  match lowerText (
    "(declare-const x (_ BitVec 8))\n" ++
    "(assume @p0 (not (= (bvudiv #b1010 #b0000) #b1111)))\n" ++
    "(step @e1 (= (bvudiv #b1010 #b0000) #b1111) " ++
      ":rule evaluate :args ((bvudiv #b1010 #b0000)))\n" ++
    "(step @e2 (= (@bvsize x) 8) :rule evaluate :args ((@bvsize x)))\n" ++
    "(step @e3 (= (not true) false) :rule evaluate :args ((not true)))\n" ++
    "(assume @p1 (not (not true)))\n" ++
    "(step @p2 (= (not (not true)) (not false)) :rule cong :premises (@e3) " ++
      ":args ((not (not true))))\n" ++
    "(step @fin false :rule contra :premises (@e1 @p0))")
    .phase1Strict with
  | .error _ => false
  | .ok lp =>
    lp.eval1SplitSourceCount == 3 &&
    lp.eval1EmittedStepCount == 3 &&
    lp.steps.all (isSingleOpEval1 lp.arena)

-- Depth >= 2 nested BV + Int + symbolic `ite` branch pruning decomposes cleanly via `cong`/`trans`
#guard
  match lowerText (
    "(declare-const y Int)\n" ++
    "(define @e () (= (concat (extract 3 2 #b1100) (extract 1 0 #b1100)) #b1100))\n" ++
    "(define @i () (ite (not false) (+ (* 2 3) (div_total 10 0)) y))\n" ++
    "(assume @a0 (not @e))\n" ++
    "(step @s0 (= @e true) :rule evaluate :args (@e))\n" ++
    "(step @s1 (= @i 6) :rule evaluate :args (@i))\n" ++
    "(step @s2 @e :rule true_elim :premises (@s0))\n" ++
    "(step @fin false :rule contra :premises (@s2 @a0))")
    .phase1Strict with
  | .error _ => false
  | .ok lp =>
    lp.eval1SplitSourceCount == 2 &&
    lp.eval1EmittedStepCount > 2 &&
    lp.lemmas.isEmpty &&
    lp.endsInFalse &&
    lp.steps.all (isSingleOpEval1 lp.arena)

-- DAG sharing: shared `(bvnot #b0101)` inside `(bvand ... ...)` is proved ONCE
#guard
  match lowerText (
    "(define @n () (bvnot #b0101))\n" ++
    "(define @d () (bvand @n @n))\n" ++
    "(assume @a0 (not (= @d #b1010)))\n" ++
    "(step @s0 (= @d #b1010) :rule evaluate :args (@d))\n" ++
    "(step @fin false :rule contra :premises (@s0 @a0))")
    .phase1Strict with
  | .error _ => false
  | .ok lp =>
    let eval1Cnt := lp.steps.foldl (init := 0) fun c s => if s.opc == .eval1 then c + 1 else c
    eval1Cnt == 2 && lp.steps.all (isSingleOpEval1 lp.arena)

-- Fail-closed `evaluate` rejections (bad conclusion, free variable, zero div)
#guard isErr (lowerText
  "(assume @a true)\n(step @b (= (not true) true) :rule evaluate :args ((not true)))")
#guard isErr (lowerText
  "(declare-const x Int)\n(step @b (= (+ x 1) 2) :rule evaluate :args ((+ x 1)))")
#guard isErr (lowerText "(step @b (= (div 5 0) 0) :rule evaluate :args ((div 5 0)))")

/-! ## 3. `ASSUME` Hoisting & Lexical Scoping Tests -/

-- Interleaved & in-scope `assume`s hoist to depth-0 prefix and survive `step-pop`
#guard
  match lowerText (
    "(declare-const p Bool)\n" ++
    "(declare-const q Bool)\n" ++
    "(assume @a0 p)\n" ++
    "(assume-push @push0 q)\n" ++
    "(assume @a1 (= p (not q)))\n" ++
    "(step @s0 (not q) :rule eq_resolve :premises (@a0 @a1))\n" ++
    "(step @f0 false :rule contra :premises (@s0 @push0))\n" ++
    "(step-pop @pop0 :rule scope :premises (@f0))\n" ++
    "(assume @a2 (not (not q)))\n" ++
    "(step @s1 q :rule not_not_elim :premises (@a2))\n" ++
    "(step @s2 (not q) :rule eq_resolve :premises (@a0 @a1))\n" ++
    "(step @fin false :rule contra :premises (@s1 @s2))")
    .phase1Strict with
  | .error _ => false
  | .ok lp =>
    lp.hoistedAssumeCount == 2 &&
    lp.asserts.size == 3 &&
    lp.steps[0]!.opc == .assume && lp.steps[0]!.args == #[.rawWord 0] &&
    lp.steps[1]!.opc == .assume && lp.steps[1]!.args == #[.rawWord 1] &&
    lp.steps[2]!.opc == .assume && lp.steps[2]!.args == #[.rawWord 2] &&
    lp.endsInFalse

-- Fail closed on forward reference to later `assume`, duplicate `assume`, or step/assume collision
#guard isErr (lowerText (
  "(declare-const p Bool)\n" ++
  "(step @s (= p p) :rule contra :premises (@a0 @a0))\n(assume @a0 p)"))
#guard isErr (lowerText "(declare-const p Bool)\n(assume @a0 p)\n(assume @a0 p)")
#guard isErr (lowerText (
  "(declare-const p Bool)\n(step @x (= p p) :rule refl :args (p))\n(assume @x p)"))

/-! ## 4. Family A/B Constructor Synthesis, Lowering & Negative Rejections -/

#guard
  match lowerText (
    "(declare-const a Bool)\n" ++
    "(declare-const b Bool)\n" ++
    "(declare-const u (_ BitVec 4))\n" ++
    "(declare-const v (_ BitVec 4))\n" ++
    "(assume @p0 a)\n" ++
    "(assume @p1 (=> a b))\n" ++
    "(step @s0 (= a true) :rule true_intro :premises (@p0))\n" ++
    "(step @s1 a :rule true_elim :premises (@s0))\n" ++
    "(step @s2 b :rule modus_ponens :premises (@p0 @p1))\n" ++
    "(step @s3 (= (= a a) true) :rule eq_refl :args (a))\n" ++
    "(step @s4 (= (not (not a)) a) :rule bool-double-not-elim :args (a))\n" ++
    "(step @s5 (= (=> a false) (not a)) :rule bool-impl-false1 :args (a))\n" ++
    "(step @s6 (= (=> true a) a) :rule bool-impl-true2 :args (a))\n" ++
    "(step @s7 (= (ite a b false) (and a b)) :rule ite-else-false :args (a b))\n" ++
    "(step @s8 (ite a (= (ite a true false) true) (= (ite a true false) false)) " ++
      ":rule ite_eq :args ((ite a true false)))\n" ++
    "(step @s9 (or a (not a)) :rule split :args (a))\n" ++
    "(step @s10 (not (= #b01 #b10)) :rule distinct_values :args (#b01 #b10))\n" ++
    "(step @s11 (= (bvand #b00 (bvnot #b01)) #b00) " ++
      ":rule absorb :args ((= (bvand #b00 (bvnot #b01)) #b00)))\n" ++
    "(step @s12 (= (bvxor u v) (bvxor v u)) :rule aci_norm " ++
      ":args ((= (bvxor u v) (bvxor v u))))\n" ++
    "(assume @p2 (not b))\n" ++
    "(step @fin false :rule contra :premises (@s2 @p2))")
    .phase1Strict with
  | .error _ => false
  | .ok lp => lp.lemmas.isEmpty && lp.endsInFalse

-- Negative fail-closed tests for Family A/B validation
#guard isErr (lowerText "(step @b (not (= #b01 #b01)) :rule distinct_values :args (#b01 #b01))")
#guard isErr (lowerText (
  "(declare-const x Bool)\n" ++
  "(step @b (= (distinct x true) false) " ++
  ":rule distinct_card_conflict :args ((= (distinct x true) false)))"))
#guard isErr (lowerText (
  "(declare-const x (_ BitVec 2))\n" ++
  "(step @b (= (bvand x #b11) #b11) :rule absorb :args ((= (bvand x #b11) #b11)))"))
#guard isErr (lowerText (
  "(declare-const x (_ BitVec 2))\n" ++
  "(step @b (= (bvxor x x) x) :rule aci_norm :args ((= (bvxor x x) x)))"))
#guard isErr (lowerText (
  "(declare-const a Bool)\n(declare-const b Bool)\n" ++
  "(assume @p (or a b))\n(step @b a :rule reordering :premises (@p) :args (a))"))
#guard isErr (lowerText (
  "(declare-const a Bool)\n(assume @p a)\n" ++
  "(step @b (not a) :rule process_scope :premises (@p) :args (false))"))
#guard isErr (lowerText (
  "(declare-const a Bool)\n(step @b (or true false) :rule cnf_or_pos :args (true false))"))
#guard isErr (lowerText (
  "(declare-const a Bool)\n(assume @p (and a a))\n" ++
  "(step @b a :rule and_elim :premises (@p) :args (5))"))

-- Omitted-conclusion synthesis (`synthesizeConcl`) & indexed `cong` padding + clause/CNF lowering
#guard
  match lowerText (
    "(declare-const a Bool)\n(declare-const b Bool)\n" ++
    "(declare-const x (_ BitVec 4))\n(declare-const y (_ BitVec 4))\n" ++
    "(assume @pa a)\n" ++
    "(assume @pe (= x y))\n" ++
    "(assume @pimp (=> a b))\n" ++
    "(assume-push @push0 a)\n" ++
    "(step @pf false :rule contra :premises (@push0 @push0))")
    .phase1Holes with
  | .error _ => true
  | .ok _ => false

#guard
  match lowerText (
    "(declare-const a Bool)\n(declare-const b Bool)\n" ++
    "(declare-const x (_ BitVec 4))\n(declare-const y (_ BitVec 4))\n" ++
    "(assume @px (= x y))\n" ++
    "(assume @p1 (and a (not a)))\n" ++
    "(assume @p2 (=> a b))\n" ++
    "(assume @p3 (not (or a b)))\n" ++
    "(assume @p4 (or a b))\n" ++
    "(assume @p5 (or (not a) b))\n" ++
    "(assume-push @h0 (=> a b))\n" ++
    "(step-pop @pop :rule scope :premises (@h0))\n" ++
    "(step @ps :rule process_scope :premises (@p2) :args (b))\n" ++
    "(step @s1 :rule and_elim :premises (@p1) :args (0))\n" ++
    "(step @s2 :rule not_or_elim :premises (@p3) :args (0))\n" ++
    "(step @s2b :rule not_or_elim :premises (@p3) :args (1))\n" ++
    "(step @s3 :rule implies_elim :premises (@p2))\n" ++
    "(step @s4 :rule cnf_implies_pos :args ((=> a b)))\n" ++
    "(step @s5 :rule cnf_xor_pos1 :args ((xor a b)))\n" ++
    "(step @s6 :rule cnf_ite_pos1 :args ((ite a b false)))\n" ++
    "(step @s7 :rule resolution :premises (@p4 @p5) :args (true a))\n" ++
    "(step @s8 :rule chain_resolution :premises (@p4 @p5) :args ((@list true) (@list a)))\n" ++
    "(step @s9 :rule factoring :premises (@s8))\n" ++
    "(step @s10 (= (extract 2 0 x) (extract 2 0 y)) :rule cong :premises (@px) " ++
      ":args ((extract 2 0 x)))\n" ++
    "(step @fin false :rule contra :premises (@s1 @s2))")
    .phase1Strict with
  | .error _ => false
  | .ok lp =>
    let congStep := lp.steps.find? (fun s => s.opc == .cong)
    let cnfImpliesStep := lp.steps.find? (fun s => s.opc == .cnfImpliesPos)
    let resStep := lp.steps.find? (fun s => s.opc == .resolution)
    let chainStep := lp.steps.find? (fun s => s.opc == .chainResolution)
    lp.lemmas.isEmpty &&
    lp.endsInFalse &&
    (congStep.map (·.premises.size == 3) |>.getD false) &&
    cnfImpliesStep.isSome &&
    (resStep.map (·.args.size == 2) |>.getD false) &&
    (chainStep.map (·.args.size == 2) |>.getD false)

/-! ## 5. Pinned 58 Hole-Free Proofs, `>= 88.3%` Steps, `EVAL1` & `ASSUME` Gates on 352 Corpus -/

private meta def corpusRoot : String :=
  "/usr/local/google/home/andreser/.gemini/jetski/brain/ad74adeb-c945-4c68-8e5a-2fcbac9e36e8" ++
  "/scratch/cpc_study/src/smtlib-cpc-0.1.0"

private meta def expected58HoleFree : Array String :=
  #[ "corpus/bugs/and-elim-on-define.cpc"
   , "corpus/bugs/symm-negated-eq.cpc"
   , "corpus/mutations/fixtures/regress/bv_bv-card-conflict.cpc"
   , "corpus/mutations/fixtures/regress/bv_core_equality-00.smtv1.cpc"
   , "corpus/mutations/fixtures/regress/bv_core_equality-01.smtv1.cpc"
   , "corpus/mutations/fixtures/regress/bv_core_equality-02.smtv1.cpc"
   , "corpus/mutations/fixtures/regress/bv_core_equality-05.smtv1.cpc"
   , "corpus/mutations/fixtures/regress/bv_core_extract-constant.smtv1.cpc"
   , "corpus/mutations/fixtures/regress/bv_core_slice-12.smtv1.cpc"
   , "corpus/mutations/fixtures/regress/bv_core_slice-13.smtv1.cpc"
   , "corpus/mutations/fixtures/regress/bv_div-zero-eval-tests.cpc"
   , "corpus/mutations/fixtures/regress/bv_holes_and-flatten.cpc"
   , "corpus/mutations/fixtures/regress/bv_holes_and-simplify-1.cpc"
   , "corpus/mutations/fixtures/regress/bv_holes_or-simplify-1.cpc"
   , "corpus/tactic/accepted/bv_bv-card-conflict.cpc"
   , "corpus/tactic/accepted/bv_core_equality-00.smtv1.cpc"
   , "corpus/tactic/accepted/bv_core_equality-01.smtv1.cpc"
   , "corpus/tactic/accepted/bv_core_equality-02.smtv1.cpc"
   , "corpus/tactic/accepted/bv_core_equality-05.smtv1.cpc"
   , "corpus/tactic/accepted/bv_core_extract-constant.smtv1.cpc"
   , "corpus/tactic/accepted/bv_core_slice-12.smtv1.cpc"
   , "corpus/tactic/accepted/bv_core_slice-13.smtv1.cpc"
   , "corpus/tactic/accepted/bv_div-zero-eval-tests.cpc"
   , "corpus/tactic/accepted/bv_holes_and-flatten.cpc"
   , "corpus/tactic/accepted/bv_holes_and-simplify-1.cpc"
   , "corpus/tactic/accepted/bv_holes_commutative-xor.cpc"
   , "corpus/tactic/accepted/bv_holes_concat-flatten.cpc"
   , "corpus/tactic/accepted/bv_holes_or-simplify-1.cpc"
   , "corpus/tactic/accepted/g020.cpc"
   , "corpus/tactic/accepted/g030.cpc"
   , "corpus/tactic/accepted/g051.cpc"
   , "corpus/tactic/accepted/g059.cpc"
   , "corpus/tactic/accepted/g073.cpc"
   , "corpus/tactic/accepted/g076.cpc"
   , "corpus/tactic/accepted/g078.cpc"
   , "corpus/tactic/accepted/g092.cpc"
   , "corpus/tactic/accepted/g093.cpc"
   , "corpus/tactic/accepted/g099.cpc"
   , "corpus/tactic/accepted/g103.cpc"
   , "corpus/tactic/accepted/g104.cpc"
   , "corpus/tactic/accepted/g118.cpc"
   , "corpus/tactic/accepted/g140.cpc"
   , "corpus/tactic/accepted/g153.cpc"
   , "corpus/tactic/accepted/g159.cpc"
   , "corpus/tactic/gate/g044.cpc"
   , "corpus/tactic/gate/g048.cpc"
   , "corpus/tactic/gate/g049.cpc"
   , "corpus/tactic/gate/g061.cpc"
   , "corpus/tactic/gate/g134.cpc"
   , "corpus/tactic/refused/arith_integers_ackermann2.cpc"
   , "corpus/tactic/refused/arith_leq.01.smtv1.cpc"
   , "corpus/tactic/refused/bv_ackermann2.cpc"
   , "corpus/yield/fixtures/aci_norm.cpc"
   , "corpus/yield/fixtures/and_elim.cpc"
   , "corpus/yield/fixtures/cong.cpc"
   , "corpus/yield/fixtures/nary_cong.cpc"
   , "corpus/yield/fixtures/nary_cong_bv_div_zero.cpc"
   , "corpus/yield/snapshot-b/fixtures/chain_m_resolution.cpc" ]

private meta partial def collectCpcFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let mut files : Array System.FilePath := #[]
  for entry in entries do
    let m ← entry.path.metadata
    if m.type == .dir then
      let sub ← collectCpcFiles entry.path
      files := files ++ sub
    else if entry.path.extension == some "cpc" then
      files := files.push entry.path
  return files

private meta def assertCond (cond : Bool) (msg : String) : IO Unit := do
  if !cond then
    throw (IO.userError s!"Stage1FamilyABTest FAILED: {msg}")

private meta def stripPrefix (pfx s : String) : String :=
  if s.startsWith pfx then (s.drop pfx.length).toString else s

private meta def verifyAssumePrefix (c : Wire.Cert) (nAsserts : Nat) (label : String) :
    IO Unit := do
  assertCond (c.steps.size ≥ nAsserts) s!"{label}: fewer steps than asserts"
  for i in [0:c.steps.size] do
    let sr := c.steps[i]!
    if i < nAsserts then
      assertCond (sr.header.opc == Wire.StepOp.assume.toUInt16)
        s!"{label}: step {i} expected ASSUME"
      assertCond (sr.prems.isEmpty && sr.args == #[i.toUInt32])
        s!"{label}: ASSUME {i} slot/args mismatch"
    else
      assertCond (sr.header.opc != Wire.StepOp.assume.toUInt16)
        s!"{label}: unhoisted ASSUME found at step {i}"

private meta def runFamilyABCorpusChecks : IO Unit := do
  let cpcDir : System.FilePath := s!"{corpusRoot}/Cpc"
  let exDir  : System.FilePath := s!"{corpusRoot}/examples"
  let rawFiles ← collectCpcFiles cpcDir
  let cpcFiles := rawFiles.qsort (fun a b => a.toString < b.toString)
  assertCond (cpcFiles.size == 352) s!"expected 352 .cpc files, got {cpcFiles.size}"

  let mut holeFreeList : Array String := #[]
  let mut srcCovered : Nat := 0
  let mut srcHoles : Nat := 0
  let mut emittedTotal : Nat := 0
  let mut emittedEval1SplitSrc : Nat := 0
  let mut emittedEval1Steps : Nat := 0
  let mut hoistedAssumes : Nat := 0
  let pfx := s!"{cpcDir}/"

  for path in cpcFiles do
    let raw ← IO.FS.readBinFile path
    let rel := stripPrefix pfx path.toString
    let script ←
      match parseCpcBytes raw with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"parse failed on {rel}: {e}")
    let lp ←
      match lowerScript .phase1Holes script with
      | .ok l => pure l
      | .error e => throw (IO.userError s!"lower phase1Holes failed on {rel}: {e}")
    let comp ←
      match compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"compile phase1Holes failed on {rel}: {e}")
    let _ ←
      match validateCpc1Bytes comp.in0 comp.cert with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"validateCpc1Bytes failed on {rel}: {e}")

    -- Every lowered step must keep every `eval1` strictly depth-1
    assertCond (lp.steps.all (isSingleOpEval1 lp.arena))
      s!"{rel}: found non-depth-1 eval1 step"

    -- Verify `Wire.decodeProbBytes`/`Cert` and ASSUME prefix invariant
    let some wireProb := Wire.decodeProbBytes comp.prob
      | throw (IO.userError s!"decodeProbBytes failed on {rel}")
    let some wireCert := Wire.decodeCertBytes comp.cert
      | throw (IO.userError s!"decodeCertBytes failed on {rel}")
    verifyAssumePrefix wireCert wireProb.header.nAsserts.toNat rel

    srcCovered := srcCovered + comp.stats.coveredSteps
    srcHoles := srcHoles + comp.stats.holeSteps
    emittedTotal := emittedTotal + lp.steps.size
    emittedEval1SplitSrc := emittedEval1SplitSrc + lp.eval1SplitSourceCount
    emittedEval1Steps := emittedEval1Steps + lp.eval1EmittedStepCount
    hoistedAssumes := hoistedAssumes + lp.hoistedAssumeCount

    if comp.nLemmas == 0 then
      holeFreeList := holeFreeList.push rel
      let lpStrict ←
        match lowerScript .phase1Strict script with
        | .ok l => pure l
        | .error e => throw (IO.userError s!"phase1Strict failed on {rel}: {e}")
      assertCond (lpStrict.lemmas.isEmpty && lpStrict.steps.size == lp.steps.size)
        s!"{rel}: phase1Strict mismatch"
      -- Every opcode in all 58 hole-free proofs must decode directly under `Wire.StepOp.ofUInt16?`
      -- and every hole-free proof with pure Phase-0/1 ops must pass `Wire.decodeProbWfBytes`
      -- and `Ref.validateDagTables` (preventing `NodeOp` code drift in CI).
      for st in wireCert.steps do
        let some wop := Wire.StepOp.ofUInt16? st.header.opc
          | throw (IO.userError s!"{rel}: opcode {st.header.opc} not in Wire.StepOp")
        assertCond (wop != .lemma && wop != .rare)
          s!"{rel}: unexpected hole/rare opcode in 58-proof set"
      let hasOnlyPhase01Nodes :=
        wireProb.nodes.all (fun nr => (Wire.NodeOp.ofUInt16? nr.op).isSome) &&
        wireCert.nodesX.all (fun nr => (Wire.NodeOp.ofUInt16? nr.op).isSome)
      if hasOnlyPhase01Nodes then
        if (Wire.decodeProbWfBytes comp.prob).isNone then
          throw (IO.userError s!"{rel}: canonical Wire.decodeProbWfBytes rejected hole-free PROB")
        if (LeanQbe.T.Examples.Cpc.Ref.validateDagTables wireProb wireCert).isNone then
          throw (IO.userError s!"{rel}: canonical Ref.validateDagTables rejected hole-free CERT")

  assertCond (holeFreeList.size == 58)
    s!"expected 58 hole-free proofs, got {holeFreeList.size}"
  assertCond (holeFreeList == expected58HoleFree)
    "hole-free corpus proof list drifted from pinned G1.2 baseline"
  assertCond (srcCovered + srcHoles == 9587 && srcHoles == 1123)
    s!"source step census drift: covered={srcCovered}, holes={srcHoles}"
  -- Non-hole kernel-checked step percentage >= 88.3% across emitted cert steps (`emittedTotal`)
  let emittedNonHole := emittedTotal - srcHoles
  let permilleX10 := (emittedNonHole * 10000) / emittedTotal
  assertCond (permilleX10 ≥ 8830)
    s!"emitted non-hole step % below 88.3%: {emittedNonHole}/{emittedTotal} ({permilleX10})"
  assertCond (emittedEval1SplitSrc == 1090 && emittedEval1Steps ≥ 1090)
    s!"unexpected EVAL1 split totals: src={emittedEval1SplitSrc}, emitted={emittedEval1Steps}"
  assertCond (hoistedAssumes ≥ 7)
    s!"expected >= 7 hoisted non-prefix ASSUMEs (chain_m_resolution), got {hoistedAssumes}"

  let rawEx ← collectCpcFiles exDir
  assertCond (rawEx.size == 9) s!"expected 9 examples, found {rawEx.size}"
  for exPath in rawEx do
    let raw ← IO.FS.readBinFile exPath
    let comp ←
      match compileCpcBytes raw .phase1Holes with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"example failed on {exPath}: {e}")
    let _ ←
      match validateCpc1Bytes comp.in0 comp.cert with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"example validate failed on {exPath}: {e}")

  IO.println (s!"Stage1FamilyABTest OK: 352/352 + 9/9 compiled; " ++
    s!"holeFree=58/352 (G1.2 exact); " ++
    s!"srcCovered={srcCovered}/9587 (holes={srcHoles}); " ++
    s!"emittedNonHole={emittedNonHole}/{emittedTotal} " ++
      s!"({permilleX10 / 100}.{permilleX10 % 100}%); " ++
    s!"eval1Split={emittedEval1SplitSrc}->{emittedEval1Steps}; " ++
    s!"hoistedAssumes={hoistedAssumes}")

#eval show IO Unit from runFamilyABCorpusChecks

end LeanQbeTest.T.Cpc.Stage1FamilyABTest
