/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Working-AIG Structural Hashing & `SubstOk` Soundness (`Cec.Model.Strash`)

Pure mathematical soundness proofs for working-AIG coordinates (`0` C0/WP/Proof imports):
- `SubstOk orig newAig subst cur` without `just_ref` (overwrites `subst[target]` directly).
- Deterministic `aigMkAnd` (parametric in `hint : Option Nat`) / `aigMkAndStrash`, `aigXor`,
  `aigXorStrash`, `aigOr`, `aigOrStrash` soundness.
- Forward `strashStep` / `strashRange`, working-coordinate `substUpdate_ok` /
  `substUpdateList_ok`, and `foldMiterXor_ok`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Model

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind

/-! ## 1. Working-AIG Substitution Invariant & Helpers -/

section Defs
@[expose] public section

/-- Working-AIG inductive invariant for forward structural hashing + equivalence rewriting:
1. `orig` and `newAig` are topologically well-formed with matching atom counts `newAig.A = orig.A`.
2. Every processed original node `n < cur` maps via `subst[n]` to a valid literal in `newAig`
   that evaluates identically to `2 * n` in `orig` under every primary-input assignment `ρ`. -/
structure SubstOk (orig newAig : Aig) (subst : Array UInt32) (cur : Nat) : Prop where
  orig_wf : orig.Wf
  new_wf : newAig.Wf
  atoms_eq : newAig.A = orig.A
  cur_ge : orig.A + 1 ≤ cur
  cur_le : cur ≤ orig.A + 1 + orig.nodes.size
  subst_sz : subst.size = orig.A + 1 + orig.nodes.size
  subst_bd : ∀ n < cur, (subst.getD n 0 >>> 1).toNat < newAig.A + 1 + newAig.nodes.size
  subst_ok : ∀ n < cur, ∀ ρ : Nat → Bool,
    newAig.evalLit ρ (subst.getD n 0) = orig.evalLit ρ (UInt32.ofNat (2 * n))

/-- Initialize working AIG (`#[]`) and identity substitution on `0 .. orig.A`. -/
def initSubst (orig : Aig) : Aig × Array UInt32 × Nat :=
  let origLen := orig.A + 1 + orig.nodes.size
  let newAig : Aig := { A := orig.A, nodes := #[] }
  let subst := Array.ofFn (n := origLen) fun i =>
    if i.1 ≤ orig.A then UInt32.ofNat (2 * i.1) else 0
  (newAig, subst, orig.A + 1)

/-- One forward strash step on original gate `cur` using optional hash-table `hint`. -/
def strashStep (orig newAig : Aig) (subst : Array UInt32) (cur : Nat)
    (hint : Option Nat := none) : Aig × Array UInt32 × Nat :=
  let gate := orig.nodes.getD (cur - (orig.A + 1)) (0, 0)
  let s0 := substLit subst gate.1
  let s1 := substLit subst gate.2
  let res := aigMkAnd newAig s0 s1 hint
  (res.1, subst.set! cur res.2, cur + 1)

/-- Deterministic forward strash over `[cur, stopNode)` using `aigMkAndStrash`. -/
def strashRange (orig : Aig) (stopNode : Nat) (newAig : Aig) (subst : Array UInt32)
    (cur : Nat) : Aig × Array UInt32 × Nat :=
  if _hlt : cur < stopNode then
    let gate := orig.nodes.getD (cur - (orig.A + 1)) (0, 0)
    let s0 := substLit subst gate.1
    let s1 := substLit subst gate.2
    let res := aigMkAndStrash newAig s0 s1
    strashRange orig stopNode res.1 (subst.set! cur res.2) (cur + 1)
  else
    (newAig, subst, cur)
termination_by stopNode - cur

/-- Batch-overwrite `subst[target_j] := rhs_j` along parallel target/rhs lists. -/
def substUpdateList (subst : Array UInt32) : List Nat → List UInt32 → Array UInt32
  | t :: ts, r :: rs => substUpdateList (subst.set! t r) ts rs
  | _, _ => subst

/-- Fold miter XOR-OR difference disjunction over `outs` into `acc` using `aigXorStrash` /
`aigOrStrash`. -/
def foldMiterXor (g : Aig) (subst : Array UInt32) (acc : UInt32) :
    List (UInt32 × UInt32) → Aig × UInt32
  | [] => (g, acc)
  | (l, r) :: rest =>
    let (g1, x) := aigXorStrash g (substLit subst l) (substLit subst r)
    let (g2, acc') := aigOrStrash g1 acc x
    foldMiterXor g2 subst acc' rest

end
end Defs

public section

/-! ## 2. Bitwise, Array, & Substitution Evaluation Lemmas -/

theorem u32_lsr1_xor1 (l : UInt32) : ((l ^^^ 1) >>> 1).toNat = (l >>> 1).toNat :=
  Cec.Seq.AigGrind.u32_lsr1_xor1 l

theorem evalNode_ofNat2_eq {g : Aig} {ρ : Nat → Bool} {n : Nat} (hn : 2 * n < 2 ^ 32) :
    g.evalLit ρ (UInt32.ofNat (2 * n)) = g.evalNode ρ n :=
  Cec.Seq.AigGrind.evalNode_ofNat2_eq g ρ n hn

theorem substLit_lsr1 (subst : Array UInt32) (l : UInt32) :
    (substLit subst l >>> 1).toNat = ((subst.getD (l >>> 1).toNat 0) >>> 1).toNat := by
  unfold substLit; rw [Cec.Seq.AigGrind.u32_xor_and1_lsr1]

theorem substLit_bound {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) (l : UInt32) (hl : (l >>> 1).toNat < cur) :
    (substLit subst l >>> 1).toNat < newAig.A + 1 + newAig.nodes.size := by
  rw [substLit_lsr1]; exact hok.subst_bd _ hl

theorem substLit_eval {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) (l : UInt32)
    (hl : (l >>> 1).toNat < cur) (hcur : 2 * cur < 2 ^ 32) (ρ : Nat → Bool) :
    newAig.evalLit ρ (substLit subst l) = orig.evalLit ρ l := by
  have hsb := hok.subst_ok (l >>> 1).toNat hl ρ
  rw [evalNode_ofNat2_eq (by omega)] at hsb
  unfold substLit
  rw [Cec.Seq.AigGrind.evalLit_xor_and_one, hsb]
  unfold Aig.evalLit; cases ((l &&& 1) != 0) <;> simp

/-! ## 3. Pure `aigMkAnd` / `aigXor` / `aigOr` Correctness Lemmas -/

private theorem aigMkAnd_push_case (g : Aig) (l r : UInt32) (hint : Option Nat) :
    let res : Aig × UInt32 :=
      match hint with
      | some idx =>
        if checkStrashHint g l r idx then (g, UInt32.ofNat (2 * idx))
        else g.pushNode l r
      | none => g.pushNode l r
    g ≤ res.1 ∧
    (g.Wf → (l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    ((l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (l >>> 1).toNat < g.A + 1 + g.nodes.size →
      (r >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ l && g.evalLit ρ r)) := by
  cases hint with
  | none => aig_step_grind
  | some idx =>
    dsimp only
    by_cases hchk : checkStrashHint g l r idx = true
    · simp only [hchk, ↓reduceIte]
      unfold checkStrashHint at hchk
      split at hchk
      · next hlt =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hchk
        refine ⟨Aig.extends_rfl g, fun hw _ _ => hw, Nat.le_succ _,
          fun _ _ _ => by aig_step_grind, fun hw ρ _ _ _ => ?_⟩
        rw [evalNode_ofNat2_eq (by omega), show idx = g.A + 1 + (idx - (g.A + 1)) by omega,
          Aig.evalNode_gate hw ρ hlt.2, hchk.1, hchk.2]
      · contradiction
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte]; aig_step_grind

theorem aigMkAnd_props (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    let res := aigMkAnd g lhs rhs hint
    g ≤ res.1 ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (g.Wf → (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs)) := by
  unfold aigMkAnd
  split; · aig_step_grind
  split; · aig_step_grind
  split; · aig_step_grind
  split; · aig_step_grind
  split; · aig_step_grind
  by_cases hgt : lhs > rhs <;> simp only [hgt, ↓reduceIte]
  · have hp := aigMkAnd_push_case g rhs lhs hint
    dsimp only at hp
    exact ⟨hp.1, hp.2.2.1, fun hw hl hr => hp.2.1 hw hr hl,
      fun hl hr hbd => hp.2.2.2.1 hr hl hbd,
      fun hw ρ hl hr hbd => (hp.2.2.2.2 hw ρ hr hl hbd).trans (Bool.and_comm _ _)⟩
  · have hp := aigMkAnd_push_case g lhs rhs hint
    dsimp only at hp
    exact ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

theorem aigMkAnd_extends (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    g ≤ (aigMkAnd g lhs rhs hint).1 := (aigMkAnd_props g lhs rhs hint).1

theorem aigMkAnd_A (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    (aigMkAnd g lhs rhs hint).1.A = g.A := ((aigMkAnd_extends g lhs rhs hint).1).symm

theorem aigMkAnd_size_le (g : Aig) (lhs rhs : UInt32) (hint : Option Nat) :
    (aigMkAnd g lhs rhs hint).1.nodes.size ≤ g.nodes.size + 1 :=
  (aigMkAnd_props g lhs rhs hint).2.1

theorem aigMkAnd_wf {g : Aig} (hwf : g.Wf) {lhs rhs : UInt32} (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (aigMkAnd g lhs rhs hint).1.Wf :=
  (aigMkAnd_props g lhs rhs hint).2.2.1 hwf hl hr

theorem aigMkAnd_bound {g : Aig} {lhs rhs : UInt32} (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    ((aigMkAnd g lhs rhs hint).2 >>> 1).toNat <
      (aigMkAnd g lhs rhs hint).1.A + 1 + (aigMkAnd g lhs rhs hint).1.nodes.size :=
  (aigMkAnd_props g lhs rhs hint).2.2.2.1 hl hr hbound

theorem aigMkAnd_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {lhs rhs : UInt32}
    (hint : Option Nat)
    (hl : (lhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hr : (rhs >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbound : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    (aigMkAnd g lhs rhs hint).1.evalLit ρ (aigMkAnd g lhs rhs hint).2 =
      (g.evalLit ρ lhs && g.evalLit ρ rhs) :=
  (aigMkAnd_props g lhs rhs hint).2.2.2.2 hwf ρ hl hr hbound

theorem aigMkAndStrash_props (g : Aig) (lhs rhs : UInt32) :
    let res := aigMkAndStrash g lhs rhs
    g ≤ res.1 ∧
    res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (g.Wf → (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size → res.1.Wf) ∧
    ((lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size) ∧
    (g.Wf → ∀ ρ : Nat → Bool,
      (lhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      (rhs >>> 1).toNat < g.A + 1 + g.nodes.size →
      2 * (g.A + 1 + g.nodes.size) < 2 ^ 32 →
      res.1.evalLit ρ res.2 = (g.evalLit ρ lhs && g.evalLit ρ rhs)) :=
  aigMkAnd_props g lhs rhs _

end

end LeanQbe.T.Examples.Cec.Model

namespace LeanQbe.T.Examples.Cec.Seq.AigGrind

open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model

attribute [scoped grind =]
  substLit_lsr1
  aigMkAnd_A
  aigMkAnd_evalLit

attribute [scoped grind .]
  aigMkAnd_extends
  aigMkAnd_size_le
  aigMkAnd_wf
  aigMkAnd_bound

scoped grind_pattern aigMkAnd_extends => aigMkAnd g lhs rhs hint
scoped grind_pattern aigMkAnd_size_le => aigMkAnd g lhs rhs hint
scoped grind_pattern aigMkAnd_wf => aigMkAnd g lhs rhs hint
scoped grind_pattern aigMkAnd_bound => aigMkAnd g lhs rhs hint
scoped grind_pattern substLit_bound => substLit subst l, SubstOk orig newAig subst cur
scoped grind_pattern substLit_eval =>
  newAig.evalLit ρ (substLit subst l), SubstOk orig newAig subst cur

end LeanQbe.T.Examples.Cec.Seq.AigGrind

namespace LeanQbe.T.Examples.Cec.Model

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind

public section

theorem aigXor_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let res := aigXor g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a != g.evalLit ρ b) := by
  dsimp only [aigXor]; aig_step_grind

theorem aigXorStrash_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    let res := aigXorStrash g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 3 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a != g.evalLit ρ b) := by
  dsimp only [aigXorStrash, aigMkAndStrash]; aig_step_grind

theorem aigOr_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigOr g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a || g.evalLit ρ b) := by
  unfold aigOr; dsimp only; aig_step_grind

theorem aigOrStrash_ok {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    let res := aigOrStrash g a b
    g ≤ res.1 ∧ res.1.Wf ∧ res.1.nodes.size ≤ g.nodes.size + 1 ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 = (g.evalLit ρ a || g.evalLit ρ b) := by
  unfold aigOrStrash aigMkAndStrash; dsimp only; aig_step_grind

/-! ## 4. Working-AIG Strash, Overwrite (`substUpdate`), & Miter Fold Soundness -/

theorem initSubst_ok {orig : Aig} (hwf : orig.Wf)
    (hbd : orig.A + 1 + orig.nodes.size < cecMaxNodes) :
    let (newAig, subst, cur) := initSubst orig
    SubstOk orig newAig subst cur ∧ newAig.nodes.size ≤ cur - (orig.A + 1) := by
  unfold cecMaxNodes at hbd
  dsimp only [initSubst]
  refine ⟨⟨hwf, fun _ hi => by simp at hi, rfl, Nat.le_refl _, by omega, by simp, ?_, ?_⟩,
    by simp⟩
  · intro n hn
    rw [Cec.Seq.AigGrind.aig_array_ofFn_getD_lt _ _ (by omega)]
    simp only [show n ≤ orig.A by omega, ↓reduceIte]
    aig_step_grind
  · intro n hn ρ
    rw [Cec.Seq.AigGrind.aig_array_ofFn_getD_lt _ _ (by omega)]
    simp only [show n ≤ orig.A by omega, ↓reduceIte]
    by_cases hn0 : n = 0 <;> aig_step_grind

theorem substOk_extend {orig g g' : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig g subst cur) (hext : g ≤ g') (hwf' : g'.Wf) :
    SubstOk orig g' subst cur :=
  ⟨hok.orig_wf, hwf', by aig_step_grind [hok.atoms_eq], hok.cur_ge, hok.cur_le, hok.subst_sz,
    fun n hn => by have := hok.subst_bd n hn; aig_step_grind,
    fun n hn ρ => by have := hok.subst_bd n hn; have := hok.subst_ok n hn ρ; aig_step_grind⟩

/-- Soundness of overwriting `subst[target] := r_w` in working-AIG coordinates (no `just_ref`). -/
theorem substUpdate_ok {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) {target : Nat} {r_w : UInt32}
    (ht : target < cur)
    (hr_bd : (r_w >>> 1).toNat < newAig.A + 1 + newAig.nodes.size)
    (heq : ∀ ρ : Nat → Bool, newAig.evalLit ρ (subst.getD target 0) = newAig.evalLit ρ r_w) :
    SubstOk orig newAig (subst.set! target r_w) cur := by
  have hsz_lt : target < subst.size := by rw [hok.subst_sz]; have := hok.cur_le; omega
  refine ⟨hok.orig_wf, hok.new_wf, hok.atoms_eq, hok.cur_ge, hok.cur_le,
    by simp [hok.subst_sz], ?_, ?_⟩
  · intro n hn
    simp only [Array.set!_eq_setIfInBounds,
      Cec.Seq.AigGrind.aig_array_setIfInBounds_getD _ _ _ _ hsz_lt]
    split
    · exact hr_bd
    · exact hok.subst_bd n hn
  · intro n hn ρ
    simp only [Array.set!_eq_setIfInBounds,
      Cec.Seq.AigGrind.aig_array_setIfInBounds_getD _ _ _ _ hsz_lt]
    split
    · next hnt => subst hnt; rw [← heq ρ]; exact hok.subst_ok n hn ρ
    · exact hok.subst_ok n hn ρ

/-- Batch working-AIG overwrite for parallel `(target, rhs)` pairs (`EQUIV_ART_CUT`). -/
theorem substUpdateList_ok {orig newAig : Aig} {cur : Nat}
    (subst : Array UInt32) (hok : SubstOk orig newAig subst cur)
    (targets : List Nat) (rhs : List UInt32) (hlen : targets.length = rhs.length)
    (ht_bd : ∀ t ∈ targets, t < cur)
    (hr_bd : ∀ r ∈ rhs, (r >>> 1).toNat < newAig.A + 1 + newAig.nodes.size)
    (heq : ∀ j (hj : j < targets.length) (ρ : Nat → Bool),
      newAig.evalLit ρ (subst.getD targets[j] 0) = newAig.evalLit ρ (rhs[j]'(hlen ▸ hj)))
    (hnodup : targets.Nodup) :
    SubstOk orig newAig (substUpdateList subst targets rhs) cur := by
  induction targets generalizing subst rhs with
  | nil => cases rhs <;> simp_all [substUpdateList]
  | cons t ts ih =>
    cases rhs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnodup
      have hok1 := substUpdate_ok hok (ht_bd t (by simp)) (hr_bd r (by simp))
        (fun ρ => heq 0 (by simp) ρ)
      refine ih (subst.set! t r) hok1 rs hlen (fun t' ht' => ht_bd t' (by simp [ht']))
        (fun r' hr' => hr_bd r' (by simp [hr'])) (fun j hj ρ => ?_) hnodup.2
      have hne : ts[j] ≠ t := fun h => hnodup.1 (h ▸ List.getElem_mem hj)
      have hlt : t < subst.size := by
        rw [hok.subst_sz]; have := hok.cur_le; have := ht_bd t (by simp); omega
      simp only [Array.set!_eq_setIfInBounds,
        Cec.Seq.AigGrind.aig_array_setIfInBounds_getD _ _ _ _ hlt, hne, ↓reduceIte]
      exact heq (j + 1) (Nat.succ_lt_succ hj) ρ

/-- Single forward strash step correctness in working-AIG coordinates. -/
theorem strashStep_ok {orig newAig : Aig} {subst : Array UInt32} {cur : Nat}
    (hok : SubstOk orig newAig subst cur) (hint : Option Nat)
    (hsz : newAig.nodes.size ≤ cur - (orig.A + 1))
    (hlt : cur < orig.A + 1 + orig.nodes.size)
    (horig_bd : orig.A + 1 + orig.nodes.size < cecMaxNodes) :
    let (newAig', subst', cur') := strashStep orig newAig subst cur hint
    SubstOk orig newAig' subst' cur' ∧
    newAig ≤ newAig' ∧
    newAig'.nodes.size ≤ cur' - (orig.A + 1) := by
  unfold cecMaxNodes at horig_bd
  have hcur_ge := hok.cur_ge
  have hsz_lt : cur < subst.size := by rw [hok.subst_sz]; exact hlt
  have hi : cur - (orig.A + 1) < orig.nodes.size := by omega
  have hwf_gate := hok.orig_wf (cur - (orig.A + 1)) hi
  rw [show orig.A + 1 + (cur - (orig.A + 1)) = cur by omega] at hwf_gate
  have hl0 := substLit_bound hok _ hwf_gate.1
  have hl1 := substLit_bound hok _ hwf_gate.2
  have hnew_wf := hok.new_wf
  have hatoms := hok.atoms_eq
  have hnew_bd : 2 * (newAig.A + 1 + newAig.nodes.size) < 2 ^ 32 := by omega
  unfold strashStep
  rw [Cec.Seq.AigGrind.aig_array_getD_eq_getElem hi]
  dsimp only
  refine ⟨⟨hok.orig_wf, by aig_step_grind, by aig_step_grind,
      by omega, by omega, by simp [hok.subst_sz], ?_, ?_⟩, by aig_step_grind, by aig_step_grind⟩
  · intro n hn
    simp only [Array.set!_eq_setIfInBounds,
      Cec.Seq.AigGrind.aig_array_setIfInBounds_getD _ _ _ _ hsz_lt]
    split
    · aig_step_grind
    · have := hok.subst_bd n (by omega); aig_step_grind
  · intro n hn ρ
    simp only [Array.set!_eq_setIfInBounds,
      Cec.Seq.AigGrind.aig_array_setIfInBounds_getD _ _ _ _ hsz_lt]
    split
    · next heq =>
      subst heq
      have hev0 := substLit_eval hok _ hwf_gate.1 (by omega) ρ
      have hev1 := substLit_eval hok _ hwf_gate.2 (by omega) ρ
      have heval0 := Aig.evalNode_gate hok.orig_wf ρ hi
      rw [show orig.A + 1 + (n - (orig.A + 1)) = n by omega] at heval0
      aig_step_grind
    · have := hok.subst_bd n (by omega)
      have := hok.subst_ok n (by omega) ρ
      aig_step_grind

/-- Multi-step forward strash range correctness (`strashRange`). -/
theorem strashRange_ok {orig : Aig} (stopNode : Nat)
    (hstop : stopNode ≤ orig.A + 1 + orig.nodes.size)
    (horig_bd : orig.A + 1 + orig.nodes.size < cecMaxNodes)
    (newAig : Aig) (subst : Array UInt32) (cur : Nat)
    (hok : SubstOk orig newAig subst cur)
    (hsz : newAig.nodes.size ≤ cur - (orig.A + 1)) :
    let (newAig', subst', cur') := strashRange orig stopNode newAig subst cur
    SubstOk orig newAig' subst' cur' ∧
    newAig ≤ newAig' ∧
    newAig'.nodes.size ≤ cur' - (orig.A + 1) ∧
    (cur ≤ stopNode → cur' = stopNode) := by
  dsimp only
  rw [strashRange]
  split
  · next hlt =>
    have h1 := strashStep_ok hok
      (let gate := orig.nodes.getD (cur - (orig.A + 1)) (0, 0)
       let s0 := substLit subst gate.1
       let s1 := substLit subst gate.2
       let (l, r) := if s0 > s1 then (s1, s0) else (s0, s1)
       findStrashGate newAig l r)
      hsz (by omega) horig_bd
    dsimp only [strashStep] at h1
    have h2 := strashRange_ok stopNode hstop horig_bd _ _ (cur + 1) h1.1 h1.2.2
    exact ⟨h2.1, Aig.extends_trans h1.2.1 h2.2.1, h2.2.2.1, fun _ => h2.2.2.2 (by omega)⟩
  · exact ⟨hok, Aig.extends_rfl newAig, hsz, fun _ => by omega⟩
termination_by stopNode - cur

/-- Miter XOR-OR folding soundness over all output pairs. -/
theorem foldMiterXor_ok {orig g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {subst : Array UInt32}
    (hok : SubstOk orig g subst (orig.A + 1 + orig.nodes.size))
    (outs : List (UInt32 × UInt32)) (acc : UInt32)
    (houts : ∀ p ∈ outs, (p.1 >>> 1).toNat < orig.A + 1 + orig.nodes.size ∧
      (p.2 >>> 1).toNat < orig.A + 1 + orig.nodes.size)
    (hacc : (acc >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 4 * outs.length) < 2 ^ 32)
    (hcur_bd : 2 * (orig.A + 1 + orig.nodes.size) < 2 ^ 32) :
    let res := foldMiterXor g subst acc outs
    g ≤ res.1 ∧
    res.1.Wf ∧
    res.1.nodes.size ≤ g.nodes.size + 4 * outs.length ∧
    (res.2 >>> 1).toNat < res.1.A + 1 + res.1.nodes.size ∧
    res.1.evalLit ρ res.2 =
      (g.evalLit ρ acc || outs.any (fun p => orig.evalLit ρ p.1 != orig.evalLit ρ p.2)) := by
  induction outs generalizing g acc with
  | nil =>
    unfold foldMiterXor; dsimp only
    exact ⟨Aig.extends_rfl g, hwf, by simp, hacc, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    have hlr := houts (l, r) List.mem_cons_self
    simp only [List.length_cons] at hbd
    obtain ⟨hex, hbx, hszx, hbdx, hevx⟩ :=
      aigXorStrash_ok hwf ρ (substLit_bound hok l hlr.1) (substLit_bound hok r hlr.2) (by omega)
    obtain ⟨heo, hbo, hszo, hbdo, hevo⟩ :=
      aigOrStrash_ok hbx ρ (a := acc)
        (b := (aigXorStrash g (substLit subst l) (substLit subst r)).2)
        (by clear ih houts; aig_step_grind) hbdx (by clear ih houts; aig_step_grind)
    have hext12 : g ≤ _ := Aig.extends_trans hex heo
    have ih' := ih hbo (substOk_extend hok hext12 hbo) _
      (fun q hq => houts q (List.mem_cons_of_mem _ hq)) hbdo
      (by clear ih houts; aig_step_grind)
    clear ih houts
    unfold foldMiterXor; dsimp only
    refine ⟨Aig.extends_trans hext12 ih'.1, ih'.2.1, by aig_step_grind, ih'.2.2.2.1, ?_⟩
    have := substLit_eval hok l hlr.1 hcur_bd ρ
    have := substLit_eval hok r hlr.2 hcur_bd ρ
    rw [ih'.2.2.2.2, List.any_cons]; aig_step_grind

/-! ## 5. Individual `aigOr` / `aigXor` Projections for `AigGrind` -/

theorem aigOr_extends (g : Aig) (a b : UInt32) : g ≤ (aigOr g a b).1 :=
  aigMkAnd_extends g (a ^^^ 1) (b ^^^ 1) none

theorem aigOr_A (g : Aig) (a b : UInt32) : (aigOr g a b).1.A = g.A :=
  aigMkAnd_A g (a ^^^ 1) (b ^^^ 1) none

theorem aigOr_size_le (g : Aig) (a b : UInt32) : (aigOr g a b).1.nodes.size ≤ g.nodes.size + 1 :=
  aigMkAnd_size_le g (a ^^^ 1) (b ^^^ 1) none

theorem aigOr_wf {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size) : (aigOr g a b).1.Wf :=
  aigMkAnd_wf hwf none (by aig_step_grind) (by aig_step_grind)

theorem aigOr_bound {g : Aig} {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    ((aigOr g a b).2 >>> 1).toNat < (aigOr g a b).1.A + 1 + (aigOr g a b).1.nodes.size := by
  unfold aigOr; dsimp only; aig_step_grind

theorem aigOr_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 2 ^ 32) :
    (aigOr g a b).1.evalLit ρ (aigOr g a b).2 = (g.evalLit ρ a || g.evalLit ρ b) :=
  (aigOr_ok hwf ρ ha hb hbd).2.2.2.2

theorem aigXor_extends (g : Aig) (a b : UInt32) : g ≤ (aigXor g a b).1 := by
  dsimp only [aigXor]; aig_step_grind

theorem aigXor_A (g : Aig) (a b : UInt32) : (aigXor g a b).1.A = g.A :=
  ((aigXor_extends g a b).1).symm

theorem aigXor_size_le (g : Aig) (a b : UInt32) : (aigXor g a b).1.nodes.size ≤ g.nodes.size + 3 :=
  by dsimp only [aigXor]; aig_step_grind

theorem aigXor_wf {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) : (aigXor g a b).1.Wf :=
  (aigXor_ok hwf (fun _ => false) ha hb hbd).2.1

theorem aigXor_bound {g : Aig} (hwf : g.Wf) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    ((aigXor g a b).2 >>> 1).toNat < (aigXor g a b).1.A + 1 + (aigXor g a b).1.nodes.size :=
  (aigXor_ok hwf (fun _ => false) ha hb hbd).2.2.2.1

theorem aigXor_evalLit {g : Aig} (hwf : g.Wf) (ρ : Nat → Bool) {a b : UInt32}
    (ha : (a >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hb : (b >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hbd : 2 * (g.A + 1 + g.nodes.size + 3) < 2 ^ 32) :
    (aigXor g a b).1.evalLit ρ (aigXor g a b).2 = (g.evalLit ρ a != g.evalLit ρ b) :=
  (aigXor_ok hwf ρ ha hb hbd).2.2.2.2

end

end LeanQbe.T.Examples.Cec.Model

namespace LeanQbe.T.Examples.Cec.Seq.AigGrind

open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model

attribute [scoped grind =]
  aigOr_A
  aigOr_evalLit
  aigXor_A
  aigXor_evalLit

attribute [scoped grind .]
  aigOr_extends
  aigOr_size_le
  aigOr_wf
  aigOr_bound
  aigXor_extends
  aigXor_size_le
  aigXor_wf
  aigXor_bound

scoped grind_pattern aigOr_extends => aigOr g a b
scoped grind_pattern aigOr_size_le => aigOr g a b
scoped grind_pattern aigOr_wf => aigOr g a b
scoped grind_pattern aigOr_bound => aigOr g a b
scoped grind_pattern aigXor_extends => aigXor g a b
scoped grind_pattern aigXor_size_le => aigXor g a b
scoped grind_pattern aigXor_wf => aigXor g a b
scoped grind_pattern aigXor_bound => aigXor g a b

end LeanQbe.T.Examples.Cec.Seq.AigGrind
