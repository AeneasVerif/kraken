/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Spec
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
import LeanQbe.T.Examples.Cec.Seq.AigGrind
import LeanQbe.T.Examples.Quartz.Grind

/-!
# Shared Wire & Gate-Equation Specification (`Quartz.Backend.WordAigNative.Spec`)

Pure-Lean (`<= std3`, `0` QBE/WP/ISA imports) shared gate-equation predicates and soundness
theorems used by the native modular `ModWordPkg → CEC2` miter checker (`check_mod_word_miter`):
- `waMaxWidth`, `wag1Magic`, `WagAigView`: shared AIG view & width limit.
- `CheckAndLit`, `CheckOrLit`, `CheckXorLit`, `CheckIteLit`, `CheckFaLit`: strashing-agnostic
  gate-equation checkers handling both unoptimized and constant-folded/strashed AIGs.
- `addChain_sound`, `eqChain_sound`, `shiftChain_sound`, `mulChain_sound`: bit-exact arithmetic
  chain soundness proofs (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigGrind
open LeanQbe.T.Examples.Cec.ShardCoverNative (rdU32At pushU32LE u32ToLEBytes)
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Grind
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind LeanQbe.T.Examples.Quartz.Grind

public section

/-! ## 1. Wire Format Constants & `WAG1` / `WRD1` / `WAW1` Layout Predicates -/

@[expose] def wag1Magic : UInt32 := 0x31474157  -- "WAG1"

/-- Maximum single-slot bit-width supported by packed `u64` args (`2^20 = 1,048,576`). -/
@[expose] def waMaxWidth : Nat := 1048576

/-- Decoded `AigerSeq` header + array view of a `WAG1` byte buffer. -/
structure WagAigView (bs : List UInt8) (g : AigerSeq) : Prop where
  len_ge   : 20 ≤ bs.length
  magic_eq : rdU32At bs 0 = wag1Magic
  i_eq     : (rdU32At bs 4).toNat = g.I
  l_eq     : (rdU32At bs 8).toNat = g.L
  o_eq     : (rdU32At bs 12).toNat = g.O
  a_eq     : (rdU32At bs 16).toNat = g.A
  len_eq   : bs.length = 20 + 8 * g.A + 4 * g.L + 4 * g.O
  ands_sz  : g.ands.size = g.A
  next_sz  : g.latchNext.size = g.L
  reset_sz : g.latchReset.size = g.L
  outs_sz  : g.outs.size = g.O
  ands_eq  : ∀ i (hi : i < g.A),
    g.ands[i]'(ands_sz ▸ hi) = (rdU32At bs (20 + 8 * i), rdU32At bs (20 + 8 * i + 4))
  next_eq  : ∀ i (hi : i < g.L),
    g.latchNext[i]'(next_sz ▸ hi) = rdU32At bs (20 + 8 * g.A + 4 * i)
  outs_eq  : ∀ i (hi : i < g.O),
    g.outs[i]'(outs_sz ▸ hi) = rdU32At bs (20 + 8 * g.A + 4 * g.L + 4 * i)

/-! ## 2. Strashing-Agnostic Gate-Equation Predicates & Soundness (`<= std3`) -/

/-- Exact AND-gate equation predicate matching `wa_check_and`:
`a` and `b` are bounded in `g`, and `res` equals either a constant-folded simplification or an
even gate literal `2 * nd` whose gate inputs in `g.nodes` are `(a, b)` or `(b, a)`. -/
@[expose] def CheckAndLit (g : Aig) (res a b : UInt32) : Prop :=
  (a >>> 1).toNat < g.A + 1 + g.nodes.size ∧
  (b >>> 1).toNat < g.A + 1 + g.nodes.size ∧
  if a = 0 ∨ b = 0 then res = 0
  else if a = 1 then res = b
  else if b = 1 then res = a
  else if a = b then res = a
  else if a = (b ^^^ 1) then res = 0
  else
    (res &&& 1) = 0 ∧
    let nd := (res >>> 1).toNat
    g.A + 1 ≤ nd ∧
    ∃ hlt : nd - (g.A + 1) < g.nodes.size,
      let (gl, gr) := g.nodes[nd - (g.A + 1)]'hlt
      (gl = a ∧ gr = b) ∨ (gl = b ∧ gr = a)

theorem checkAndLit_sound {g : Aig} (hwf : g.Wf) {res a b : UInt32}
    (h : CheckAndLit g res a b) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = (g.evalLit ρ a && g.evalLit ρ b) := by
  rcases h with ⟨ha, hb, hbody⟩
  by_cases h0 : a = 0 ∨ b = 0
  · rw [ite_eq_left h0] at hbody; subst hbody
    refine ⟨by aig_step_grind, fun ρ => ?_⟩
    rcases h0 with rfl | rfl <;> simp [Aig.evalLit_zero]
  · rw [ite_eq_right h0] at hbody
    by_cases ha1 : a = 1
    · rw [ite_eq_left ha1] at hbody; subst ha1; subst hbody
      exact ⟨hb, fun ρ => by simp [Aig.evalLit_one]⟩
    · rw [ite_eq_right ha1] at hbody
      by_cases hb1 : b = 1
      · rw [ite_eq_left hb1] at hbody; subst hb1; subst hbody
        exact ⟨ha, fun ρ => by simp [Aig.evalLit_one]⟩
      · rw [ite_eq_right hb1] at hbody
        by_cases hab : a = b
        · rw [ite_eq_left hab] at hbody; subst hab; subst hbody
          exact ⟨ha, fun ρ => by simp⟩
        · rw [ite_eq_right hab] at hbody
          by_cases hinv : a = (b ^^^ 1)
          · rw [ite_eq_left hinv] at hbody; subst hinv; subst hbody
            refine ⟨by aig_step_grind, fun ρ => ?_⟩
            rw [Aig.evalLit_zero, Aig.evalLit_xor_one]; cases g.evalLit ρ b <;> rfl
          · rw [ite_eq_right hinv] at hbody
            rcases hbody with ⟨heven, hge, hlt, hpair⟩
            have hndEq : (res >>> 1).toNat = g.A + 1 + ((res >>> 1).toNat - (g.A + 1)) :=
              (Nat.add_sub_of_le hge).symm
            refine ⟨hndEq ▸ Nat.add_lt_add_left hlt (g.A + 1), fun ρ => ?_⟩
            dsimp only [Aig.evalLit]
            have hbit0 : (res &&& 1 != 0) = false := by rw [heven]; rfl
            rw [hbit0, Bool.xor_false, hndEq, Aig.evalNode_gate hwf ρ hlt]
            dsimp only at hpair
            rcases hpair with ⟨hgl, hgr⟩ | ⟨hgl, hgr⟩
            · rw [hgl, hgr]; rfl
            · rw [hgl, hgr, Bool.and_comm]; rfl

/-- `CheckOrLit` via De Morgan on `CheckAndLit`. -/
@[expose] def CheckOrLit (g : Aig) (res a b : UInt32) : Prop :=
  CheckAndLit g (res ^^^ 1) (a ^^^ 1) (b ^^^ 1)

theorem checkOrLit_sound {g : Aig} (hwf : g.Wf) {res a b : UInt32}
    (h : CheckOrLit g res a b) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = (g.evalLit ρ a || g.evalLit ρ b) := by
  obtain ⟨hbd, hev⟩ := checkAndLit_sound hwf h
  have hbd' : (res >>> 1).toNat < g.A + 1 + g.nodes.size := by
    have : ((res ^^^ 1) >>> 1).toNat = (res >>> 1).toNat := by aig_step_grind
    exact this ▸ hbd
  refine ⟨hbd', fun ρ => ?_⟩
  have := hev ρ
  rw [Aig.evalLit_xor_one, Aig.evalLit_xor_one, Aig.evalLit_xor_one] at this
  cases h1 : g.evalLit ρ res <;> cases h2 : g.evalLit ρ a <;> cases h3 : g.evalLit ρ b <;>
    simp_all

/-- `CheckXorLit`: `w1 = a ∧ b`, `w2 = ¬a ∧ ¬b`, `res = ¬w1 ∧ ¬w2`. -/
@[expose] def CheckXorLit (g : Aig) (res a b w1 w2 : UInt32) : Prop :=
  CheckAndLit g w1 a b ∧ CheckAndLit g w2 (a ^^^ 1) (b ^^^ 1) ∧
  CheckAndLit g res (w1 ^^^ 1) (w2 ^^^ 1)

theorem checkXorLit_sound {g : Aig} (hwf : g.Wf) {res a b w1 w2 : UInt32}
    (h : CheckXorLit g res a b w1 w2) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = (g.evalLit ρ a ^^ g.evalLit ρ b) := by
  obtain ⟨_, hev1⟩ := checkAndLit_sound hwf h.1
  obtain ⟨_, hev2⟩ := checkAndLit_sound hwf h.2.1
  obtain ⟨hbd, hev3⟩ := checkAndLit_sound hwf h.2.2
  refine ⟨hbd, fun ρ => ?_⟩
  have h1 := hev1 ρ; have h2 := hev2 ρ; have h3 := hev3 ρ
  rw [Aig.evalLit_xor_one, Aig.evalLit_xor_one] at h2 h3
  rw [h3, h1, h2]
  cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> rfl

/-- `CheckIteLit`: `w1 = c ∧ t`, `w2 = ¬c ∧ f`, `res = w1 ∨ w2` (or `t = f ∧ res = t`). -/
@[expose] def CheckIteLit (g : Aig) (res c t f w1 w2 : UInt32) : Prop :=
  (t = f ∧ res = t ∧ (t >>> 1).toNat < g.A + 1 + g.nodes.size) ∨
  (CheckAndLit g w1 c t ∧ CheckAndLit g w2 (c ^^^ 1) f ∧ CheckOrLit g res w1 w2)

theorem checkIteLit_sound {g : Aig} (hwf : g.Wf) {res c t f w1 w2 : UInt32}
    (h : CheckIteLit g res c t f w1 w2) :
    (res >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ res = if g.evalLit ρ c then g.evalLit ρ t else g.evalLit ρ f := by
  rcases h with ⟨rfl, rfl, hbd⟩ | ⟨h1, h2, h3⟩
  · exact ⟨hbd, fun ρ => by cases g.evalLit ρ c <;> rfl⟩
  · obtain ⟨_, hev1⟩ := checkAndLit_sound hwf h1
    obtain ⟨_, hev2⟩ := checkAndLit_sound hwf h2
    obtain ⟨hbd, hev3⟩ := checkOrLit_sound hwf h3
    refine ⟨hbd, fun ρ => ?_⟩
    have e1 := hev1 ρ; have e2 := hev2 ρ; have e3 := hev3 ρ
    rw [Aig.evalLit_xor_one] at e2
    rw [e3, e1, e2]
    cases g.evalLit ρ c <;> cases g.evalLit ρ t <;> cases g.evalLit ρ f <;> rfl

/-- `CheckFaLit`: full-adder gate equations (`sum = a ⊕ b ⊕ cin`, `cout = atLeastTwo a b cin`). -/
@[expose] def CheckFaLit (g : Aig) (sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32) : Prop :=
  CheckXorLit g axb a b w1 w2 ∧
  CheckXorLit g sum axb cin w3 w4 ∧
  CheckAndLit g ab a b ∧
  CheckAndLit g cAxb axb cin ∧
  CheckOrLit g cout ab cAxb

theorem checkFaLit_sound {g : Aig} (hwf : g.Wf) {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaLit g sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    (sum >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    (cout >>> 1).toNat < g.A + 1 + g.nodes.size ∧
    ∀ ρ, g.evalLit ρ sum = ((g.evalLit ρ a ^^ g.evalLit ρ b) ^^ g.evalLit ρ cin) ∧
         g.evalLit ρ cout = Bool.atLeastTwo (g.evalLit ρ a) (g.evalLit ρ b) (g.evalLit ρ cin) := by
  obtain ⟨_, haxb⟩ := checkXorLit_sound hwf h.1
  obtain ⟨hbdS, hsum⟩ := checkXorLit_sound hwf h.2.1
  obtain ⟨_, hab⟩ := checkAndLit_sound hwf h.2.2.1
  obtain ⟨_, hca⟩ := checkAndLit_sound hwf h.2.2.2.1
  obtain ⟨hbdC, hco⟩ := checkOrLit_sound hwf h.2.2.2.2
  refine ⟨hbdS, hbdC, fun ρ => ⟨?_, ?_⟩⟩
  · rw [hsum ρ, haxb ρ]
  · rw [hco ρ, hab ρ, hca ρ, haxb ρ]
    unfold Bool.atLeastTwo
    cases g.evalLit ρ a <;> cases g.evalLit ρ b <;> cases g.evalLit ρ cin <;> rfl

/-! ## 3. Compound Operation Witness Soundness (`add`/`sub`/`ult`/`slt`/`eq`/`shift`/`mul`) -/

private theorem bv_carry_zero {w : Nat} (a b : BitVec w) (c : Bool) :
    BitVec.carry 0 a b c = c := by cases c <;> simp [BitVec.carry, Nat.mod_one]

/-- Ripple-carry chain soundness: if each bit `j < w` satisfies `CheckFaLit` from `cin0`, then
`sumLit` evaluates to `va + vb + cin0` and final carry evaluates to `BitVec.carry w va vb cin0`. -/
theorem addChain_sound {g : Aig} (hwf : g.Wf) {w : Nat} {cin0 : Bool}
    {aLit bLit sumLit carryLit : Nat → UInt32}
    (hcin0 : carryLit 0 = if cin0 then 1 else 0)
    (hfa : ∀ j < w, ∃ w1 w2 axb w3 w4 ab cAxb,
      CheckFaLit g (sumLit j) (carryLit (j + 1)) (aLit j) (bLit j) (carryLit j)
        w1 w2 axb w3 w4 ab cAxb)
    (ρ : Nat → Bool) (va vb : BitVec w)
    (ha : ∀ j < w, g.evalLit ρ (aLit j) = va.getLsbD j)
    (hb : ∀ j < w, g.evalLit ρ (bLit j) = vb.getLsbD j) :
    g.evalLit ρ (carryLit w) = BitVec.carry w va vb cin0 ∧
    ∀ j < w, g.evalLit ρ (sumLit j) =
      (va + vb + BitVec.setWidth w (BitVec.ofBool cin0)).getLsbD j := by
  have hcarry : ∀ k ≤ w, g.evalLit ρ (carryLit k) = BitVec.carry k va vb cin0 := by
    intro k
    induction k with
    | zero =>
      intro _; rw [hcin0, bv_carry_zero]; cases cin0 <;> simp [Aig.evalLit_zero, Aig.evalLit_one]
    | succ k ih =>
      intro hk
      have hkl : k < w := Nat.lt_of_succ_le hk
      obtain ⟨w1, w2, axb, w3, w4, ab, cAxb, hfak⟩ := hfa k hkl
      have hev := (checkFaLit_sound hwf hfak).2.2 ρ
      rw [hev.2, ha k hkl, hb k hkl, ih (Nat.le_of_succ_le hk), BitVec.carry_succ]
  refine ⟨hcarry w (Nat.le_refl w), fun j hj => ?_⟩
  obtain ⟨w1, w2, axb, w3, w4, ab, cAxb, hfaj⟩ := hfa j hj
  have hev := (checkFaLit_sound hwf hfaj).2.2 ρ
  rw [hev.1, ha j hj, hb j hj, hcarry j (Nat.le_of_lt hj), BitVec.getLsbD_add_add_bool hj,
    Bool.xor_assoc]

/-- `eq` reduction chain soundness. -/
theorem eqChain_sound {g : Aig} (hwf : g.Wf) {w : Nat}
    {aLit bLit accLit : Nat → UInt32}
    (hacc0 : accLit 0 = 1)
    (hstep : ∀ j < w, ∃ w1 w2 xj,
      CheckXorLit g xj (aLit j) (bLit j) w1 w2 ∧
      CheckAndLit g (accLit (j + 1)) (accLit j) (xj ^^^ 1))
    (ρ : Nat → Bool) (va vb : BitVec w)
    (ha : ∀ j < w, g.evalLit ρ (aLit j) = va.getLsbD j)
    (hb : ∀ j < w, g.evalLit ρ (bLit j) = vb.getLsbD j) :
    g.evalLit ρ (accLit w) = (va == vb) := by
  have hinv : ∀ k ≤ w, g.evalLit ρ (accLit k) =
      decide (∀ i < k, va.getLsbD i = vb.getLsbD i) := by
    intro k
    induction k with
    | zero => intro _; rw [hacc0, Aig.evalLit_one]; simp
    | succ k ih =>
      intro hk
      have hkl : k < w := Nat.lt_of_succ_le hk
      obtain ⟨w1, w2, xj, hx, ha'⟩ := hstep k hkl
      have ex := (checkXorLit_sound hwf hx).2 ρ
      have ea := (checkAndLit_sound hwf ha').2 ρ
      rw [ea, ih (Nat.le_of_succ_le hk), Aig.evalLit_xor_one, ex, ha k hkl, hb k hkl]
      by_cases hprev : ∀ i < k, va.getLsbD i = vb.getLsbD i
      · by_cases hcur : va.getLsbD k = vb.getLsbD k
        · have hall : ∀ i < k + 1, va.getLsbD i = vb.getLsbD i := fun i hi =>
            if hik : i = k then hik ▸ hcur
            else hprev i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hik)
          rw [decide_eq_true hprev, decide_eq_true hall, hcur]; simp
        · have hnot : ¬ ∀ i < k + 1, va.getLsbD i = vb.getLsbD i := fun hall =>
            hcur (hall k (Nat.lt_succ_self k))
          rw [decide_eq_true hprev, decide_eq_false hnot, Bool.true_and]
          cases h1 : va.getLsbD k <;> cases h2 : vb.getLsbD k <;> simp_all
      · have hnot : ¬ ∀ i < k + 1, va.getLsbD i = vb.getLsbD i := fun hall =>
          hprev (fun i hi => hall i (Nat.lt_succ_of_lt hi))
        rw [decide_eq_false hprev, decide_eq_false hnot, Bool.false_and]
  rw [hinv w (Nat.le_refl w)]
  by_cases heq : va = vb
  · subst heq; simp
  · have hne : ¬ ∀ i < w, va.getLsbD i = vb.getLsbD i := fun h => heq (BitVec.eq_of_getLsbD_eq h)
    simp [heq, hne]

/-- Bit-level shift index semantics for barrel shift stage (`kind`: 0=shl, 1=lshr, 2=ashr). -/
@[expose] def shiftBitLit (kind w step : Nat) (curLit : Nat → UInt32) (j : Nat) : UInt32 :=
  if kind == 0 then
    if step ≤ j then curLit (j - step) else 0
  else if kind == 1 then
    if j + step < w then curLit (j + step) else 0
  else
    if j + step < w then curLit (j + step) else curLit (w - 1)

@[expose] def evalShiftByKind (kind : Nat) {w : Nat} (v : BitVec w) (s : Nat) : BitVec w :=
  if kind == 0 then v <<< s
  else if kind == 1 then v >>> s
  else v.sshiftRight s

private theorem evalShiftByKind_zero (kind : Nat) {w : Nat} (v : BitVec w) :
    evalShiftByKind kind v 0 = v := by
  unfold evalShiftByKind
  by_cases h0 : kind == 0
  · simp [h0]
  · by_cases h1 : kind == 1
    · simp [h0, h1]
    · simp [h0, h1]

private theorem evalShiftByKind_add (kind : Nat) {w : Nat} (v : BitVec w) (a b : Nat) :
    evalShiftByKind kind (evalShiftByKind kind v a) b = evalShiftByKind kind v (a + b) := by
  unfold evalShiftByKind
  by_cases h0 : kind == 0
  · simp only [h0, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro i hi; quartz_bv_grind
  · by_cases h1 : kind == 1
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_ushiftRight, Nat.add_assoc]
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hwm1 : w - 1 < w := Nat.sub_lt (Nat.zero_lt_of_lt hi) Nat.zero_lt_one
      simp only [BitVec.getLsbD_sshiftRight, decide_eq_false (Nat.not_le_of_gt hi),
        Bool.not_false, Bool.true_and, BitVec.msb_eq_getLsbD_last]
      by_cases hb : b + i < w
      · simp only [hb, ↓reduceIte, decide_eq_false (Nat.not_le_of_gt hb),
          Bool.not_false, Bool.true_and, Nat.add_assoc]
      · have hnab : ¬ a + b + i < w := fun h =>
          hb (Nat.lt_of_le_of_lt (Nat.add_assoc a b i ▸ Nat.le_add_left (b + i) a) h)
        simp only [hb, ↓reduceIte, hnab, decide_eq_false (Nat.not_le_of_gt hwm1),
          Bool.not_false, Bool.true_and]
        by_cases ha : a + (w - 1) < w
        · have ha0 : a = 0 := by
            have h1 : a + (w - 1) < 1 + (w - 1) := by
              rwa [Nat.add_comm 1 (w - 1), Nat.sub_add_cancel (Nat.zero_lt_of_lt hi)]
            exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_right h1))
          subst ha0; simp only [Nat.zero_add, hwm1, ↓reduceIte]
        · simp only [ha, ↓reduceIte]

private theorem shiftBitLit_eval {g : Aig} {kind w p : Nat} {curLit : Nat → UInt32}
    (ρ : Nat → Bool) (v : BitVec w)
    (hcur : ∀ j < w, g.evalLit ρ (curLit j) = v.getLsbD j)
    (hw24 : w < 2 ^ 24) :
    let step := if p < 24 then 2 ^ p else w
    ∀ j < w, g.evalLit ρ (shiftBitLit kind w step curLit j) =
      (evalShiftByKind kind v (2 ^ p)).getLsbD j := by
  intro step j hj
  have hge24 : ¬ p < 24 → w ≤ 2 ^ p := fun hge =>
    Nat.le_trans (Nat.le_of_lt hw24) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))
  have hwm1 : w - 1 < w := Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.zero_lt_one
  unfold shiftBitLit evalShiftByKind; dsimp only [step]
  by_cases h0 : kind == 0
  · simp only [h0, ↓reduceIte, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
    by_cases hp : p < 24
    · simp only [hp, ↓reduceIte]
      by_cases hle : 2 ^ p ≤ j
      · simp [hle, Nat.not_lt_of_ge hle, hcur (j - 2 ^ p) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj)]
      · simp [hle, Nat.lt_of_not_ge hle, Aig.evalLit_zero]
    · have h2p : w ≤ 2 ^ p := hge24 hp
      simp [hp, Nat.not_le_of_gt hj, Nat.lt_of_lt_of_le hj h2p, Aig.evalLit_zero]
  · by_cases h1 : kind == 1
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_ushiftRight,
        Nat.add_comm (2 ^ p) j]
      by_cases hp : p < 24
      · simp only [hp, ↓reduceIte]
        by_cases hlt : j + 2 ^ p < w
        · simp only [hlt, ↓reduceIte]; exact hcur (j + 2 ^ p) hlt
        · simp only [hlt, ↓reduceIte, Aig.evalLit_zero]
          exact (BitVec.getLsbD_of_ge v (j + 2 ^ p) (Nat.le_of_not_lt hlt)).symm
      · have h2p : w ≤ 2 ^ p := hge24 hp
        simp only [hp, Nat.not_lt_of_ge (Nat.le_add_left w j), ↓reduceIte, Aig.evalLit_zero]
        exact (BitVec.getLsbD_of_ge v (j + 2 ^ p) (Nat.le_trans h2p (Nat.le_add_left _ _))).symm
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_sshiftRight,
        decide_eq_false (Nat.not_le_of_gt hj), Bool.not_false, Bool.true_and,
        BitVec.msb_eq_getLsbD_last, Nat.add_comm (2 ^ p) j]
      by_cases hp : p < 24
      · simp only [hp, ↓reduceIte]
        by_cases hlt : j + 2 ^ p < w
        · simp only [hlt, ↓reduceIte]; exact hcur (j + 2 ^ p) hlt
        · simp only [hlt, ↓reduceIte]; exact hcur (w - 1) hwm1
      · have h2p : w ≤ 2 ^ p := hge24 hp
        simp only [hp, Nat.not_lt_of_ge (Nat.le_add_left w j),
          Nat.not_lt_of_ge (Nat.le_trans h2p (Nat.le_add_left _ _)), ↓reduceIte]
        exact hcur (w - 1) hwm1

private theorem nat_mod_two_pow_succ_wa (n p : Nat) :
    n % 2 ^ (p + 1) = n % 2 ^ p + if n.testBit p then 2 ^ p else 0 := by
  have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := Nat.pow_succ 2 p
  have hdiv := Nat.div_add_mod n (2 ^ p)
  have hq := Nat.div_add_mod (n / 2 ^ p) 2
  have hrm : n % 2 ^ p < 2 ^ p := Nat.mod_lt n (Nat.pow_pos (by decide))
  have h1 : 2 ^ p * (n / 2 ^ p) = 2 ^ p * 2 * (n / 2 ^ p / 2) + 2 ^ p * ((n / 2 ^ p) % 2) := by
    have := congrArg (2 ^ p * ·) hq.symm; rwa [Nat.mul_add, ← Nat.mul_assoc] at this
  have heq : n = 2 ^ p * 2 * (n / 2 ^ p / 2) + (2 ^ p * ((n / 2 ^ p) % 2) + n % 2 ^ p) := by
    rw [← Nat.add_assoc, ← h1, hdiv]
  rw [hpow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ p) with hm | hm <;> rw [hm] at heq ⊢
  · rw [Nat.mul_zero, Nat.zero_add] at heq
    have hlt : n % 2 ^ p < 2 ^ p * 2 :=
      Nat.lt_of_lt_of_le hrm (Nat.le_mul_of_pos_right _ (by decide))
    conv => lhs; rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]; simp
  · rw [Nat.mul_one] at heq
    have hlt : 2 ^ p + n % 2 ^ p < 2 ^ p * 2 :=
      Nat.mul_two (2 ^ p) ▸ Nat.add_lt_add_left hrm (2 ^ p)
    conv => lhs; rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.add_comm]; simp

/-- Barrel-shifter witness soundness for `shl` (`kind=0`), `lshr` (`kind=1`), `ashr` (`kind=2`). -/
theorem shiftChain_sound {g : Aig} (hwf : g.Wf) {kind w nw : Nat} (hw24 : w < 2 ^ 24)
    {sLit : Nat → UInt32} {stageLit : Nat → Nat → UInt32}
    (hstage : ∀ p < nw, ∀ j < w, ∃ w1 w2,
      CheckIteLit g (stageLit (p + 1) j) (sLit p)
        (shiftBitLit kind w (if p < 24 then 2 ^ p else w) (stageLit p) j)
        (stageLit p j) w1 w2)
    (ρ : Nat → Bool) (va : BitVec w) (vs : BitVec nw)
    (ha : ∀ j < w, g.evalLit ρ (stageLit 0 j) = va.getLsbD j)
    (hs : ∀ p < nw, g.evalLit ρ (sLit p) = vs.getLsbD p) :
    ∀ j < w, g.evalLit ρ (stageLit nw j) =
      (if kind == 0 then va <<< vs
       else if kind == 1 then va >>> vs
       else BitVec.sshiftRight' va vs).getLsbD j := by
  have hinv : ∀ p ≤ nw, ∀ j < w,
      g.evalLit ρ (stageLit p j) = (evalShiftByKind kind va (vs.toNat % 2 ^ p)).getLsbD j := by
    intro p
    induction p with
    | zero =>
      intro _ j hj
      rw [ha j hj, Nat.pow_zero, Nat.mod_one, evalShiftByKind_zero]
    | succ p ih =>
      intro hp j hj
      have hpl : p < nw := Nat.lt_of_succ_le hp
      have hple : p ≤ nw := Nat.le_of_succ_le hp
      obtain ⟨w1, w2, hite⟩ := hstage p hpl j hj
      have hev := (checkIteLit_sound hwf hite).2 ρ
      have hsh := shiftBitLit_eval (kind := kind) (p := p) ρ
        (evalShiftByKind kind va (vs.toNat % 2 ^ p)) (ih hple) hw24 j hj
      have hsp : g.evalLit ρ (sLit p) = vs.toNat.testBit p := by
        rw [hs p hpl, BitVec.getLsbD_eq_getElem hpl, BitVec.getElem_eq_testBit_toNat]
      rw [hev, hsp, hsh, ih hple j hj, nat_mod_two_pow_succ_wa vs.toNat p]
      cases vs.toNat.testBit p
      · simp
      · simp [evalShiftByKind_add]
  intro j hj
  have hfin := hinv nw (Nat.le_refl nw) j hj
  rw [Nat.mod_eq_of_lt vs.isLt] at hfin
  rw [hfin]
  unfold evalShiftByKind
  by_cases h0 : kind == 0
  · simp [h0]
  · by_cases h1 : kind == 1
    · simp [h0, h1]
    · simp [h0, h1]

/-- Shift-and-add multiplier witness soundness (`mul w a b`). -/
theorem mulChain_sound {g : Aig} (hwf : g.Wf) {w : Nat} (hw : 0 < w)
    {aLit bLit : Nat → UInt32}
    {accLit termLit : Nat → Nat → UInt32}
    (hacc0 : ∀ j < w, ∃ w1 w2, CheckIteLit g (accLit 0 j) (bLit 0) (aLit j) 0 w1 w2)
    (hterm : ∀ k, 1 ≤ k → k < w → ∀ j < w, ∃ w1 w2,
      CheckIteLit g (termLit k j) (bLit k) (if k ≤ j then aLit (j - k) else 0) 0 w1 w2)
    (hadd : ∀ k, 1 ≤ k → k < w →
      ∃ carryLit : Nat → UInt32, carryLit 0 = 0 ∧
        ∀ j < w, ∃ w1 w2 axb w3 w4 ab cAxb,
          CheckFaLit g (accLit k j) (carryLit (j + 1)) (accLit (k - 1) j) (termLit k j)
            (carryLit j) w1 w2 axb w3 w4 ab cAxb)
    (ρ : Nat → Bool) (va vb : BitVec w)
    (ha : ∀ j < w, g.evalLit ρ (aLit j) = va.getLsbD j)
    (hb : ∀ j < w, g.evalLit ρ (bLit j) = vb.getLsbD j) :
    ∀ j < w, g.evalLit ρ (accLit (w - 1) j) = (va * vb).getLsbD j := by
  have hinv : ∀ k < w, ∀ j < w, g.evalLit ρ (accLit k j) = (va.mulRec vb k).getLsbD j := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      obtain ⟨w1, w2, hite⟩ := hacc0 j hj
      have hev := (checkIteLit_sound hwf hite).2 ρ
      rw [hev, hb 0 hw, ha j hj, Aig.evalLit_zero, BitVec.mulRec_zero_eq]
      cases vb.getLsbD 0 <;> simp
    | succ k ih =>
      intro hk j hj
      obtain ⟨carryLit, hc0, hfa⟩ := hadd (k + 1) (Nat.succ_pos k) hk
      have htEv : ∀ i < w, g.evalLit ρ (termLit (k + 1) i) =
          (if vb.getLsbD (k + 1) then va <<< (k + 1) else 0#w).getLsbD i := by
        intro i hi
        obtain ⟨w1, w2, hite⟩ := hterm (k + 1) (Nat.succ_pos k) hk i hi
        have hev := (checkIteLit_sound hwf hite).2 ρ
        rw [hev, hb (k + 1) hk, Aig.evalLit_zero]
        cases vb.getLsbD (k + 1)
        · simp
        · simp only [↓reduceIte, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
          by_cases hle : k + 1 ≤ i
          · simp [hle, Nat.not_lt_of_ge hle,
              ha (i - (k + 1)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)]
          · simp [hle, Nat.lt_of_not_ge hle, Aig.evalLit_zero]
      have hsum := (addChain_sound hwf (cin0 := false) hc0 hfa ρ (va.mulRec vb k)
        (if vb.getLsbD (k + 1) then va <<< (k + 1) else 0#w)
        (ih (Nat.lt_of_succ_lt hk)) htEv).2 j hj
      rw [hsum, show va.mulRec vb (k + 1) =
        va.mulRec vb k + (if vb.getLsbD (k + 1) then va <<< (k + 1) else 0#w) by
        rw [BitVec.mulRec_succ_eq]; rfl]
      simp
  intro j hj
  cases w with
  | zero => exact nomatch hw
  | succ m =>
    have hmulEq : va * vb = va.mulRec vb m := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_mul, BitVec.mulRec_succ_eq]; simp
    rw [hmulEq]; exact hinv m (Nat.lt_succ_self m) j hj

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
