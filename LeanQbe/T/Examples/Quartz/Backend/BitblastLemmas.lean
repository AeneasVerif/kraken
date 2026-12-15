/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Ref.Aig
public import LeanQbe.T.Examples.Cec.BvAigOps
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
import LeanQbe.T.Examples.Cec.Seq.AigGrind

/-!
# Soundness Proofs for Direct `WordModule` → AIGER 1.0/1.9 Bitblasting
  (`Quartz.Backend.BitblastLemmas`)

Proves bit-exact lowering soundness (`<= std3`, `0` sorry, `0` unsafe):
- `blastSltVec_ok`, `blastZextVec_ok`, `blastSextVec_ok`, `blastSubVec_ok`, `blastOfBoolVec_ok`.
- `compileWordRange_append`, `compileWordOp_sound`, `compileWordRange_sound`: direct structural
  induction over `List WordOp` threading `BlastAigWf` and monotonic `g ≤ g'`.
- `compileWordToAigSeq_sound`, `compileWordToAigSeq_eval_eq`, `compileWordToAig19_sound`:
  full `AigerSeq.Wf` / `Aiger19.Wf`, exact `SeqCircuit` + `packBits` step agreement, and bit-exact
  `Aiger19.bad` evaluation matching `WordModule.evalBad`.
- Symbolic AIGER & `RMAP1` round-trip corollaries (`parseAigerSeq_encode_compileWordToAigSeq`,
  `parseAiger19_encode_compileWordToAigSeq`, `arisca_parseAig_encode_compileWordToAigSeq`,
  `parseRMap_encodeRMapFull_word`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Seq.AigGrind

@[expose] public section

/-! ## 1. Slot-Environment & Tuple Compilation Invariants -/

section
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

/-- Slot-by-slot invariant relating concrete `BitVec` slots `envBv` to compiled AIG literal
vectors `envLit` under `(g, ρ)`. -/
structure EnvCompileOk (g : Aig) (ρ : Nat → Bool)
    (envBv : Array (Σ w : Nat, BitVec w))
    (envLit : Array (Σ w : Nat, LitVec w)) : Prop where
  sz : envBv.size = envLit.size
  at_ : ∀ k (hk : k < envBv.size),
    ∃ (w : Nat) (v : BitVec w) (lv : Array UInt32),
      envBv[k]'hk = ⟨w, v⟩ ∧
      envLit[k]'(sz ▸ hk) = ⟨w, lv⟩ ∧
      VecWf g w lv ∧
      VecEval g ρ lv v

end

/-- Tuple invariant for compiled `HVec` results. -/
def HVecCompileOk (g : Aig) (ρ : Nat → Bool) :
    {ws : List Nat} → BitVecs ws → HVec LitVec ws → Prop :=
  HVecRel fun w v lv => VecWf g w lv ∧ VecEval g ρ lv v

end

public section

/-! ## 2. Operator Soundness (`slt`, `zext`, `sext`, `sub`, `ofBool`, 1-bit helpers) -/

private theorem flipMsb_getLsbD {w : Nat} (v : BitVec w) {j : Nat} (hj : j < w) :
    (v ^^^ (1#w <<< (w - 1))).getLsbD j =
      if j == w - 1 then !(v.getLsbD j) else v.getLsbD j := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  by_cases hjeq : j = w - 1
  · subst hjeq
    have hw0 : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    simp only [beq_self_eq_true, ↓reduceIte, hw0, hj, decide_true, Nat.lt_irrefl, decide_false,
      Bool.not_false, Bool.true_and, Nat.sub_self, BitVec.getLsbD_ofNat,
      show Nat.testBit 1 0 = true from rfl]
    exact Bool.xor_true _
  · have hlt : j < w - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hj) hjeq
    simp only [beq_false_of_ne hjeq, Bool.false_eq_true, ↓reduceIte, hlt, decide_true,
      Bool.not_true, Bool.and_false, Bool.false_and]
    exact Bool.xor_false _

private theorem toNat_split_msb {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toNat = (if x.msb then 2 ^ (w - 1) else 0) + (x.setWidth (w - 1)).toNat := by
  have hw1 : (w - 1) + 1 = w := Nat.sub_add_cancel hw
  have h2pow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have h := congrArg (2 ^ ·) hw1
    rw [Nat.pow_succ, Nat.mul_comm] at h; exact h.symm
  have hx : x.toNat < 2 * 2 ^ (w - 1) := h2pow ▸ x.isLt
  have hdm := Nat.div_add_mod x.toNat (2 ^ (w - 1))
  rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_setWidth]
  change x.toNat = (if x.toNat.testBit (w - 1) then 2 ^ (w - 1) else 0) + x.toNat % 2 ^ (w - 1)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hge : 2 ^ (w - 1) ≤ x.toNat
  · have hq : x.toNat / 2 ^ (w - 1) = 1 :=
      Nat.div_eq_of_lt_le (by rw [Nat.one_mul]; exact hge) hx
    rw [hq, Nat.mul_one] at hdm
    rw [hq]; exact hdm.symm
  · have hq : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_le hge)
    rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
    rw [hq]; simp only [Nat.zero_mod, show (0 : Nat) ≠ 1 by decide, decide_false,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact hdm.symm

private theorem slt_eq_ult_flipMsb {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    (a ^^^ (1#w <<< (w - 1))).ult (b ^^^ (1#w <<< (w - 1))) = a.slt b := by
  have hw1 : (w - 1) + 1 = w := Nat.sub_add_cancel hw
  have h2pow : (2 : Int) ^ w = (2 : Int) ^ (w - 1) + (2 : Int) ^ (w - 1) := by
    have h := congrArg ((2 : Int) ^ ·) hw1
    rw [Int.pow_succ, show (2 : Int) = 1 + 1 from rfl, Int.mul_add, Int.mul_one] at h
    exact h.symm
  have hrel (x : BitVec w) :
      ((x ^^^ (1#w <<< (w - 1))).toNat : Int) = x.toInt + (2 : Int) ^ (w - 1) := by
    let y := x ^^^ (1#w <<< (w - 1))
    have hlo : y.setWidth (w - 1) = x.setWidth (w - 1) :=
      BitVec.eq_of_getLsbD_eq fun j hj => by
        have hjw : j < w := Nat.lt_of_lt_of_le hj (Nat.sub_le w 1)
        simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, y,
          flipMsb_getLsbD x hjw, beq_false_of_ne (Nat.ne_of_lt hj), Bool.false_eq_true, ↓reduceIte]
    have hmsb : y.msb = !x.msb := by
      simp only [BitVec.msb_eq_getLsbD_last, y,
        flipMsb_getLsbD x (Nat.sub_lt hw Nat.zero_lt_one), beq_self_eq_true, ↓reduceIte]
    rw [BitVec.toInt_eq_msb_cond, toNat_split_msb hw y, hlo, hmsb, toNat_split_msb hw x]
    cases hx : x.msb with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add,
        Int.natCast_add, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
      exact Int.add_comm _ _
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        Int.natCast_add, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
      rw [h2pow, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc, Int.add_assoc, Int.add_assoc,
        Int.add_left_neg, Int.add_zero, Int.add_comm ((2 : Int) ^ (w - 1)), Int.add_assoc,
        Int.add_left_neg, Int.add_zero]
  unfold BitVec.ult BitVec.slt
  rw [decide_eq_decide]
  have hiff : (a ^^^ (1#w <<< (w - 1))).toNat < (b ^^^ (1#w <<< (w - 1))).toNat ↔
      ((a ^^^ (1#w <<< (w - 1))).toNat : Int) < ((b ^^^ (1#w <<< (w - 1))).toNat : Int) :=
    Int.ofNat_lt.symm
  rw [hiff, hrel a, hrel b]
  exact ⟨Int.lt_of_add_lt_add_right, fun h => Int.add_lt_add_right h _⟩

theorem flipMsbVec_ok {g : Aig} {w : Nat} (_hw : 0 < w) {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (flipMsbVec w src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (flipMsbVec w src) (v ^^^ (1#w <<< (w - 1))) := by
  refine ⟨⟨by unfold flipMsbVec; rw [Array.size_ofFn], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold flipMsbVec; rw [array_ofFn_getD_lt _ _ hj]
    split
    · exact (hs.bd j hj).xor1
    · exact hs.bd j hj
  · unfold flipMsbVec; rw [array_ofFn_getD_lt _ _ hj, flipMsb_getLsbD v hj]
    split
    · rw [Aig.evalLit_xor_one, hev j hj]
    · exact hev j hj

/-- Soundness of `blastSltVec` (`BitVec.slt`). -/
theorem blastSltVec_ok {g g' : Aig} {w : Nat} {lhs rhs : Array UInt32} {out : UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastSltVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ LitWf g' out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      g'.evalLit ρ out = vl.slt vr := by
  unfold blastSltVec at hm
  cases w with
  | zero =>
    rcases Option.some.inj hm with ⟨rfl, rfl⟩
    refine ⟨Aig.extends_rfl g, hg, LitWf.zero g, fun ρ vl vr _ _ => ?_⟩
    rw [Subsingleton.elim vl 0#0, Subsingleton.elim vr 0#0, Aig.evalLit_zero]; rfl
  | succ k =>
    have hw_pos : 0 < k + 1 := Nat.succ_pos k
    obtain ⟨hlf_wf, hlf_ev⟩ := flipMsbVec_ok hw_pos hl
    obtain ⟨hrf_wf, hrf_ev⟩ := flipMsbVec_ok hw_pos hr
    obtain ⟨he, hg', hout, hev⟩ := blastUltVec_ok hg hlf_wf hrf_wf hm
    exact ⟨he, hg', hout, fun ρ vl vr hvl hvr =>
      (hev ρ _ _ (hlf_ev ρ vl hvl) (hrf_ev ρ vr hvr)).trans (slt_eq_ult_flipMsb hw_pos vl vr)⟩

/-- Soundness of `blastZextVec` (`BitVec.setWidth w'`). -/
theorem blastZextVec_ok {g : Aig} {w : Nat} (w' : Nat) {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w' (blastZextVec w' src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (blastZextVec w' src) (v.setWidth w') := by
  obtain ⟨hwf, hev⟩ := blastExtractVec_ok 0 w' hs
  exact ⟨hwf, fun ρ v hv j hj => by
    rw [blastZextVec, hev ρ v hv j hj, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
      Nat.zero_add]⟩

/-- Soundness of `blastSextVec` (`BitVec.signExtend w'`). -/
theorem blastSextVec_ok {g : Aig} {w : Nat} (w' : Nat) {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w' (blastSextVec w w' src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (blastSextVec w w' src) (v.signExtend w') := by
  refine ⟨⟨by unfold blastSextVec; rw [Array.size_ofFn], fun j hj => ?_⟩, fun ρ v hv j hj => ?_⟩
  · unfold blastSextVec; rw [array_ofFn_getD_lt _ _ hj]
    split
    · next h => exact hs.bd j h
    · split
      · next hpos => exact hs.bd (w - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
      · exact LitWf.zero g
  · unfold blastSextVec; rw [array_ofFn_getD_lt _ _ hj, BitVec.getLsbD_signExtend,
      decide_eq_true hj, Bool.true_and]
    split
    · next h => exact hv j h
    · split
      · next hpos =>
        rw [BitVec.msb_eq_getLsbD_last]; exact hv (w - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
      · next hnpos =>
        have hw0 : w = 0 := Nat.eq_zero_of_not_pos hnpos
        subst hw0
        rw [Subsingleton.elim v 0#0, Aig.evalLit_zero]; rfl

/-- Soundness of `blastSubVec` (`lhs - rhs`). -/
theorem blastSubVec_ok {g g' : Aig} {w : Nat} {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastSubVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (vl - vr) := by
  unfold blastSubVec at hm
  cases h1 : blastSubBorrow g w lhs rhs with
  | none => rw [h1] at hm; cases hm
  | some p =>
    rw [h1] at hm
    rcases Option.some.inj hm with ⟨rfl, rfl⟩
    obtain ⟨he, hg', hd, _, hev⟩ := blastSubBorrow_ok hg hl hr h1
    exact ⟨he, hg', hd, fun ρ vl vr hvl hvr => (hev ρ vl vr hvl hvr).1⟩

/-- Soundness of `bitToVec1` (`#[lit]` ↔ `if b then 1#1 else 0#1`). -/
theorem bitToVec1_ok {g : Aig} {lit : UInt32} (hl : LitWf g lit) :
    VecWf g 1 (bitToVec1 lit) ∧
    ∀ ρ b, g.evalLit ρ lit = b → VecEval g ρ (bitToVec1 lit) (if b then 1#1 else 0#1) :=
  ⟨⟨rfl, fun j hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst hj0; exact hl⟩,
   fun ρ b hb j hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst hj0; cases b <;> exact hb⟩

/-- Soundness of `blastOfBoolVec`. -/
theorem blastOfBoolVec_ok (g : Aig) (b : Bool) :
    VecWf g 1 (blastOfBoolVec b) ∧ ∀ ρ, VecEval g ρ (blastOfBoolVec b) (BitVec.ofBool b) := by
  cases b
  · exact ⟨(bitToVec1_ok (LitWf.zero g)).1, fun ρ => (bitToVec1_ok (LitWf.zero g)).2 ρ false
      (Aig.evalLit_zero g ρ)⟩
  · exact ⟨(bitToVec1_ok (LitWf.one g)).1, fun ρ => (bitToVec1_ok (LitWf.one g)).2 ρ true
      (Aig.evalLit_one g ρ)⟩

private theorem bv_ult_eq_decide_lt {w : Nat} (a b : BitVec w) :
    (if a.ult b then (1#1 : BitVec 1) else 0#1) = (if a < b then 1#1 else 0#1) := by
  have h : a.ult b = decide (a < b) := by
    rw [BitVec.ult, decide_eq_decide]; exact BitVec.lt_def.symm
  rw [h]; by_cases hlt : a < b
  · simp only [hlt, decide_true, ↓reduceIte]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## 3. Direct `WordOp` & `List WordOp` Inductive Compiler Soundness -/

/-- Sharded composition theorem: compiling `xs ++ ys` equals threading `compileWordRange` across
each chunk sequentially. -/
theorem compileWordRange_append (xs ys : List WordOp) (g : Aig)
    (env : Array (Σ w : Nat, LitVec w)) :
    compileWordRange (xs ++ ys) g env =
      (compileWordRange xs g env).bind fun (g1, env1) => compileWordRange ys g1 env1 := by
  induction xs generalizing g env with
  | nil => rfl
  | cons op xs ih =>
    dsimp only [List.cons_append, compileWordRange]
    cases compileWordOp g env op with
    | none => rfl
    | some p => exact ih p.1 (env.push ⟨op.outWidth, p.2⟩)

theorem EnvCompileOk.extend {g g' : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hext : g ≤ g') (hok : EnvCompileOk g ρ envBv envLit) :
    EnvCompileOk g' ρ envBv envLit where
  sz := hok.sz
  at_ k hk := by
    obtain ⟨w, v, lv, h1, h2, hwf, hev⟩ := hok.at_ k hk
    exact ⟨w, v, lv, h1, h2, hwf.extend hext, hev.extend hext hwf⟩

theorem EnvCompileOk.push {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) {w : Nat} (v : BitVec w) (lv : Array UInt32)
    (hwf : VecWf g w lv) (hev : VecEval g ρ lv v) :
    EnvCompileOk g ρ (envBv.push ⟨w, v⟩) (envLit.push ⟨w, lv⟩) where
  sz := by rw [Array.size_push, Array.size_push, hok.sz]
  at_ k hk := by
    have hsz := hok.sz
    rw [Array.size_push] at hk
    by_cases hlt : k < envBv.size
    · obtain ⟨w', v', lv', h1, h2, hwf', hev'⟩ := hok.at_ k hlt
      exact ⟨w', v', lv', (Array.getElem_push_lt hlt).trans h1,
        (Array.getElem_push_lt (hsz ▸ hlt)).trans h2, hwf', hev'⟩
    · have hkeq : k = envBv.size := Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hlt)
      subst hkeq
      refine ⟨w, v, lv, Array.getElem_push_eq, ?_, hwf, hev⟩
      simp only [hsz, Array.getElem_push_eq]

theorem HVecCompileOk.extend {g g' : Aig} {ρ : Nat → Bool} {ws : List Nat}
    {xs : BitVecs ws} {ls : HVec LitVec ws}
    (hext : g ≤ g') (h : HVecCompileOk g ρ xs ls) : HVecCompileOk g' ρ xs ls :=
  HVecRel.mono (fun _ _ _ h => ⟨h.1.extend hext, h.2.extend hext h.1⟩) h

theorem lookupLitVec_ok {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) (w idx : Nat) :
    VecWf g w (lookupLitVec envLit w idx) ∧
    VecEval g ρ (lookupLitVec envLit w idx) (lookupBv envBv w idx) := by
  unfold lookupLitVec lookupBv
  obtain ⟨hcwf, hcev⟩ := blastConstVec_ok g w 0#w
  have hsz := hok.sz
  by_cases hlt : idx < envBv.size
  · obtain ⟨w', v, lv, h1, h2, hwf, hev⟩ := hok.at_ idx hlt
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem (hsz ▸ hlt), h1, h2]
    dsimp only
    by_cases hw : w' = w
    · subst hw; simp only [↓reduceDIte, ↓reduceIte]; exact ⟨hwf, hev⟩
    · simp only [hw, ↓reduceDIte, ↓reduceIte]; exact ⟨hcwf, hcev ρ⟩
  · have hge := Nat.le_of_not_lt hlt
    rw [Array.getElem?_eq_none hge, Array.getElem?_eq_none (hsz ▸ hge)]
    exact ⟨hcwf, hcev ρ⟩

private theorem bv1_beq_one (c : BitVec 1) : (c == 1#1) = c.getLsbD 0 := by
  have heq_of (b : BitVec 1) (h : c.getLsbD 0 = b.getLsbD 0) : c = b :=
    BitVec.eq_of_getLsbD_eq fun i hi => by
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst hi0; exact h
  cases hc : c.getLsbD 0 with
  | false => rw [heq_of 0#1 hc]; rfl
  | true => rw [heq_of 1#1 hc]; rfl

private theorem compileBinOp_ok {g g' : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    {w1 w2 wOut a b : Nat} {out : Array UInt32}
    {evalFn : BitVec w1 → BitVec w2 → BitVec wOut}
    (hok : EnvCompileOk g ρ envBv envLit)
    (hblast : VecWf g w1 (lookupLitVec envLit w1 a) → VecWf g w2 (lookupLitVec envLit w2 b) →
      g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' wOut out ∧
      ∀ ρ (va : BitVec w1) (vb : BitVec w2),
        VecEval g ρ (lookupLitVec envLit w1 a) va →
        VecEval g ρ (lookupLitVec envLit w2 b) vb → VecEval g' ρ out (evalFn va vb)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' wOut out ∧
    VecEval g' ρ out (evalFn (lookupBv envBv w1 a) (lookupBv envBv w2 b)) := by
  obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w1 a
  obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w2 b
  obtain ⟨he, hg', hwf, hev⟩ := hblast hwa hwb
  exact ⟨he, hg', hwf, hev ρ _ _ hea heb⟩

private theorem compileCmpOp_ok {g g' : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    {w a b : Nat} {out : Array UInt32}
    {res : Option (Aig × UInt32)} {cmpFn : BitVec w → BitVec w → Bool}
    (hok : EnvCompileOk g ρ envBv envLit)
    (hc : Option.map (fun x => (x.1, bitToVec1 x.2)) res = some (g', out))
    (hblast : ∀ {g1 : Aig} {bit : UInt32},
      VecWf g w (lookupLitVec envLit w a) → VecWf g w (lookupLitVec envLit w b) →
      res = some (g1, bit) →
      g ≤ g1 ∧ BlastAigWf g1 ∧ LitWf g1 bit ∧
      ∀ ρ (va vb : BitVec w),
        VecEval g ρ (lookupLitVec envLit w a) va →
        VecEval g ρ (lookupLitVec envLit w b) vb → g1.evalLit ρ bit = cmpFn va vb) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' 1 out ∧
    VecEval g' ρ out (if cmpFn (lookupBv envBv w a) (lookupBv envBv w b) then 1#1 else 0#1) := by
  cases h1 : res with
  | none => rw [h1] at hc; cases hc
  | some p =>
    rw [h1] at hc
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg1, hbit, hev1⟩ := hblast hwa hwb h1
    obtain ⟨hwfb, hevb⟩ := bitToVec1_ok hbit
    exact ⟨he, hg1, hwfb, hevb ρ _ (hev1 ρ _ _ hea heb)⟩

private theorem compilePureOp_ok {g g' : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    {wIn wOut a : Nat} {out : Array UInt32}
    {blastFn : Array UInt32 → Array UInt32} {evalFn : BitVec wIn → BitVec wOut}
    (hg : BlastAigWf g) (hok : EnvCompileOk g ρ envBv envLit)
    (hblast : ∀ {la : Array UInt32}, VecWf g wIn la →
      VecWf g wOut (blastFn la) ∧
      ∀ ρ (va : BitVec wIn), VecEval g ρ la va → VecEval g ρ (blastFn la) (evalFn va))
    (hc : (some (g, blastFn (lookupLitVec envLit wIn a)) : Option (Aig × Array UInt32)) =
      some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' wOut out ∧
    VecEval g' ρ out (evalFn (lookupBv envBv wIn a)) := by
  rcases Option.some.inj hc with ⟨rfl, rfl⟩
  obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok wIn a
  obtain ⟨hwf, hev⟩ := hblast hwa
  exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ hea⟩

/-- Soundness of compiling a single `WordOp`. -/
theorem compileWordOp_sound {g g' : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    {out : Array UInt32} (hg : BlastAigWf g)
    (hok : EnvCompileOk g ρ envBv envLit) (op : WordOp)
    (hc : compileWordOp g envLit op = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' op.outWidth out ∧
    VecEval g' ρ out (evalWordOp envBv op) := by
  cases op <;> dsimp only [compileWordOp, WordOp.outWidth, evalWordOp] at hc ⊢
  case const w val =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    obtain ⟨hwf, hev⟩ := blastConstVec_ok g w val
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ⟩
  case not => exact compilePureOp_ok hg hok blastNotVec_ok hc
  case and => exact compileBinOp_ok hok (blastAndVec_ok hg · · hc)
  case or => exact compileBinOp_ok hok (blastOrVec_ok hg · · hc)
  case xor => exact compileBinOp_ok hok (blastXorVec_ok hg · · hc)
  case add => exact compileBinOp_ok hok (blastAddVec_ok hg · · hc)
  case sub => exact compileBinOp_ok hok (blastSubVec_ok hg · · hc)
  case mul => exact compileBinOp_ok hok (blastMulVec_ok hg · · hc)
  case shl => exact compileBinOp_ok hok (blastVarShiftVec_ok .shl hg · · hc)
  case lshr => exact compileBinOp_ok hok (blastVarShiftVec_ok .ushr hg · · hc)
  case ashr => exact compileBinOp_ok hok (blastVarShiftVec_ok .ashr hg · · hc)
  case eq => exact compileCmpOp_ok hok hc (blastEqVec_ok hg)
  case ult =>
    rw [← bv_ult_eq_decide_lt]; exact compileCmpOp_ok hok hc (blastUltVec_ok hg)
  case slt => exact compileCmpOp_ok hok hc (blastSltVec_ok hg)
  case extract lo len _ => exact compilePureOp_ok hg hok (blastExtractVec_ok lo len) hc
  case concat w1 w2 hi lo =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    obtain ⟨hwhi, hehi⟩ := lookupLitVec_ok hok w1 hi
    obtain ⟨hwlo, helo⟩ := lookupLitVec_ok hok w2 lo
    obtain ⟨hwf, hev⟩ := blastAppendVec_ok hwhi hwlo
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ _ hehi helo⟩
  case zext w' _ => exact compilePureOp_ok hg hok (blastZextVec_ok w') hc
  case sext w' _ => exact compilePureOp_ok hg hok (blastSextVec_ok w') hc
  case rep n _ => exact compilePureOp_ok hg hok (blastReplicateVec_ok (n := n)) hc
  case ite w c t f =>
    obtain ⟨hwc, hec⟩ := lookupLitVec_ok hok 1 c
    obtain ⟨hwt, het⟩ := lookupLitVec_ok hok w t
    obtain ⟨hwf_f, hef⟩ := lookupLitVec_ok hok w f
    obtain ⟨he, hg', hwf', hev'⟩ := blastMuxVec_ok hg (hwc.bd 0 Nat.zero_lt_one) hwt hwf_f hc
    have hm := hev' ρ _ _ het hef
    rw [hec 0 Nat.zero_lt_one, ← bv1_beq_one] at hm
    exact ⟨he, hg', hwf', hm⟩

/-- Soundness of `compileWordRange` by direct structural induction on `List WordOp`. -/
theorem compileWordRange_sound (ops : List WordOp) {g g' : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit envLit' : Array (Σ w : Nat, LitVec w)}
    (hg : BlastAigWf g) (hok : EnvCompileOk g ρ envBv envLit)
    (hc : compileWordRange ops g envLit = some (g', envLit')) :
    g ≤ g' ∧ BlastAigWf g' ∧ EnvCompileOk g' ρ (evalWordOps envBv ops) envLit' := by
  induction ops generalizing g envBv envLit with
  | nil =>
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl _, hg, hok⟩
  | cons op rest ih =>
    dsimp only [compileWordRange] at hc
    cases h1 : compileWordOp _ envLit op with
    | none => rw [h1] at hc; cases hc
    | some p =>
      rw [h1] at hc; dsimp only at hc
      obtain ⟨he1, hg1, hwf1, hev1⟩ := compileWordOp_sound hg hok op h1
      have hok1 := (hok.extend he1).push (evalWordOp envBv op) p.2 hwf1 hev1
      obtain ⟨he2, hg', hok'⟩ := ih hg1 hok1 hc
      exact ⟨Aig.extends_trans he1 he2, hg', hok'⟩

/-! ## 4. Atom Allocation, Flattening & Bad-Property Lemmas -/

private theorem litWf_atom_two_mul {g : Aig} {n : Nat}
    (hn : n < g.A + 1) (h32 : 2 * n < 2 ^ 32) :
    LitWf g (UInt32.ofNat (2 * n)) := by
  unfold LitWf
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h32,
    show (1 : UInt32).toNat % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow,
    show (2 ^ 1 : Nat) = 2 from rfl, Nat.mul_div_right n (by decide)]
  exact Nat.lt_of_lt_of_le hn (Nat.le_add_right _ _)

private theorem envCompileOk_pushHVec {g : Aig} {ρ : Nat → Bool} (hg : BlastAigWf g)
    {ws : List Nat} (base : Nat) (xs : BitVecs ws)
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (h1 : 1 ≤ base) (hhi : base + ws.sum ≤ g.A + 1)
    (hρ : ∀ (j : Nat) (hj : j < ws.sum), ρ (base + j) = packBits xs ⟨j, hj⟩)
    (hok : EnvCompileOk g ρ envBv envLit) :
    EnvCompileOk g ρ (pushHVec xs envBv) (pushHVec (allocHVec base ws) envLit) := by
  induction ws generalizing base envBv envLit with
  | nil => exact hok
  | cons w ws ih =>
    rcases xs with ⟨v, rest⟩
    rw [List.sum_cons] at hhi
    have hhi' : base + w + ws.sum ≤ g.A + 1 := Nat.add_assoc base w ws.sum ▸ hhi
    have hbj_le (j : Nat) (hj : j < w) : base + j < g.A + 1 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj base)
        (Nat.le_trans (Nat.le_add_right _ _) hhi')
    have h2 (j : Nat) (hj : j < w) : 2 * (base + j) < 2 ^ 32 := by
      have hga : g.A + 1 ≤ aigerMaxM := Nat.le_trans (Nat.le_add_right _ _) hg.len_le
      have hlt : base + j < aigerMaxM := Nat.lt_of_lt_of_le (hbj_le j hj) hga
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hlt (by decide)) (by decide)
    have hwf_v : VecWf g w (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (base + j.val))) :=
      ⟨Array.size_ofFn, fun j hj => by
        rw [array_ofFn_getD_lt _ _ hj]
        exact litWf_atom_two_mul (hbj_le j hj) (h2 j hj)⟩
    have hev_v : VecEval g ρ
        (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (base + j.val))) v := fun j hj => by
      have hlt_sum : j < (w :: ws).sum := by
        rw [List.sum_cons]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
      rw [array_ofFn_getD_lt _ _ hj,
        evalLit_atom_two_mul g ρ (Nat.le_trans h1 (Nat.le_add_right base j))
          (Nat.le_of_lt_succ (hbj_le j hj)) (h2 j hj),
        hρ j hlt_sum]
      dsimp only [packBits]; simp only [hj, ↓reduceDIte]
    refine ih (base + w) rest (Nat.le_trans h1 (Nat.le_add_right base w)) hhi'
      (fun j hj => ?_) (hok.push v _ hwf_v hev_v)
    have hwj : w + j < (w :: ws).sum := by rw [List.sum_cons]; exact Nat.add_lt_add_left hj w
    rw [Nat.add_assoc, hρ (w + j) hwj]
    dsimp only [packBits]
    simp only [Nat.not_lt_of_ge (Nat.le_add_right w j), ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem readHVecLits_ok {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) (slots : Array Nat) (ws : List Nat) (k : Nat) :
    HVecCompileOk g ρ (readHVecBv envBv slots ws k) (readHVecLits envLit slots ws k) := by
  induction ws generalizing k with
  | nil => trivial
  | cons w ws ih => exact ⟨lookupLitVec_ok hok w (slots.getD k 0), ih (k + 1)⟩

private theorem flattenHVecLits_ok {g : Aig} {ρ : Nat → Bool}
    {ws : List Nat} {xs : BitVecs ws} {ls : HVec LitVec ws}
    (h : HVecCompileOk g ρ xs ls) :
    (flattenHVecLits ls).size = ws.sum ∧
    (∀ i < ws.sum, LitWf g ((flattenHVecLits ls).getD i 0)) ∧
    (∀ i : Fin ws.sum, g.evalLit ρ ((flattenHVecLits ls).getD i.val 0) = packBits xs i) := by
  induction ws with
  | nil => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun i => Fin.elim0 i⟩
  | cons w ws ih =>
    rcases xs with ⟨v, xrest⟩
    rcases ls with ⟨lv, lrest⟩
    rcases h with ⟨⟨hwf, hev⟩, htail⟩
    obtain ⟨hsz, hbd, hevt⟩ := ih htail
    refine ⟨?_, fun i hi => ?_, fun i => ?_⟩
    · dsimp only [flattenHVecLits]
      rw [Array.size_append, hwf.sz, hsz, List.sum_cons]
    · rw [List.sum_cons] at hi
      dsimp only [flattenHVecLits]
      rw [array_append_getD, hwf.sz]
      by_cases hlt : i < w
      · simp only [hlt, ↓reduceIte]; exact hwf.bd i hlt
      · simp only [hlt, ↓reduceIte]
        exact hbd (i - w) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hi)
    · dsimp only [flattenHVecLits, packBits]
      rw [array_append_getD, hwf.sz]
      by_cases hlt : i.val < w
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]; exact hev i.val hlt
      · simp only [hlt, ↓reduceIte, ↓reduceDIte]
        have hi' : i.val < w + ws.sum := List.sum_cons (a := w) (l := ws) ▸ i.isLt
        exact hevt ⟨i.val - w, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hi'⟩

private theorem readBadLits_ok {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) (badSlots : Array Nat) :
    (readBadLits envLit badSlots).size = badSlots.size ∧
    (∀ i (hi : i < (readBadLits envLit badSlots).size),
      LitWf g ((readBadLits envLit badSlots)[i]'hi)) ∧
    (∀ i (hi : i < badSlots.size),
      g.evalLit ρ
          ((readBadLits envLit badSlots)[i]'(by rw [readBadLits, Array.size_map]; exact hi)) =
        (lookupBv envBv 1 (badSlots.getD i 0) == 1#1)) := by
  refine ⟨by unfold readBadLits; exact Array.size_map, fun i hi => ?_, fun i hi => ?_⟩
  · simp only [readBadLits, Array.size_map] at hi
    simp only [readBadLits, Array.getElem_map]
    exact (lookupLitVec_ok hok 1 badSlots[i]).1.bd 0 Nat.zero_lt_one
  · simp only [readBadLits, Array.getElem_map]
    rw [(lookupLitVec_ok hok 1 badSlots[i]).2 0 Nat.zero_lt_one, bv1_beq_one,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

/-! ## 5. Main Lowering Soundness (`compileWordToAigSeq_sound`, `compileWordToAig19_sound`) -/

private theorem compileWordCore_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g' : Aig} {env' : Array (Σ w : Nat, LitVec w)}
    (hc : compileWordCore m = some (g', env')) :
    g'.A = In.sum + Reg.sum ∧ BlastAigWf g' ∧
    ∀ (ins : BitVecs In) (regs : BitVecs Reg),
      EnvCompileOk g' (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (m.evalEnv ins regs) env' := by
  unfold compileWordCore at hc; dsimp only at hc
  cases hle : Nat.ble (In.sum + Reg.sum + 1) aigerMaxM
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hc; cases hc
  simp only [hle, ↓reduceIte] at hc
  have hle' : In.sum + Reg.sum + 1 ≤ aigerMaxM := Nat.ble_eq.mp hle
  let g0 : Aig := { A := In.sum + Reg.sum, nodes := #[] }
  have hg0 : BlastAigWf g0 := ⟨fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _),
    by dsimp only [g0]; rw [Array.size_empty, Nat.add_zero]; exact hle'⟩
  have hAll (ins : BitVecs In) (regs : BitVecs Reg) :
      g0 ≤ g' ∧ BlastAigWf g' ∧
      EnvCompileOk g' (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (m.evalEnv ins regs) env' := by
    have hEmpty : EnvCompileOk g0 (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (#[] : Array (Σ w, BitVec w)) (#[] : Array (Σ w, LitVec w)) :=
      ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    have hIn := envCompileOk_pushHVec hg0
      (ρ := AigerSeq.aigEnv (packBits ins) (packBits regs)) 1 ins
      (Nat.le_refl 1)
      (by dsimp only [g0]; rw [Nat.add_comm 1 In.sum]
          exact Nat.add_le_add_right (Nat.le_add_right _ _) 1)
      (fun j hj => by
        have hlo : 1 ≤ 1 + j := Nat.le_add_right 1 j
        have hhi : 1 + j ≤ In.sum := Nat.add_comm 1 j ▸ hj
        dsimp only [AigerSeq.aigEnv]
        simp only [hlo, hhi, and_self, ↓reduceDIte, Nat.add_sub_cancel_left])
      hEmpty
    have hReg := envCompileOk_pushHVec hg0
      (ρ := AigerSeq.aigEnv (packBits ins) (packBits regs)) (1 + In.sum) regs
      (Nat.le_add_right 1 In.sum)
      (by dsimp only [g0]; rw [Nat.add_assoc, Nat.add_comm 1 _]; exact Nat.le_refl _)
      (fun j hj => by
        have hnotIn : ¬ (1 ≤ 1 + In.sum + j ∧ 1 + In.sum + j ≤ In.sum) := fun h =>
          Nat.not_lt_of_ge h.2 (Nat.lt_of_lt_of_le (Nat.add_comm 1 In.sum ▸ Nat.lt_succ_self In.sum)
            (Nat.le_add_right _ j))
        have hlo : In.sum + 1 ≤ 1 + In.sum + j :=
          Nat.add_comm 1 In.sum ▸ Nat.le_add_right _ j
        have hhi : 1 + In.sum + j ≤ In.sum + Reg.sum := by
          rw [Nat.add_comm 1 In.sum, Nat.add_assoc, Nat.add_comm 1 j]
          exact Nat.add_le_add_left hj In.sum
        have hsub : 1 + In.sum + j - (In.sum + 1) = j := by
          rw [Nat.add_comm 1 In.sum, Nat.add_sub_cancel_left]
        dsimp only [AigerSeq.aigEnv]
        simp only [hnotIn, ↓reduceDIte, hlo, hhi, and_self, hsub])
      hIn
    exact compileWordRange_sound m.stmts.toList hg0 hReg hc
  have h0 := hAll (unpackBits (Bits.zero In.sum)) (unpackBits (Bits.zero Reg.sum))
  exact ⟨h0.1.1.symm, h0.2.1, fun ins regs => (hAll ins regs).2.2⟩

private theorem mkAigerSeqOfEnv_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g' : Aig} {env' : Array (Σ w : Nat, LitVec w)}
    (hg'A : g'.A = In.sum + Reg.sum) (hg' : BlastAigWf g')
    (hEnv : ∀ (ins : BitVecs In) (regs : BitVecs Reg),
      EnvCompileOk g' (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (m.evalEnv ins regs) env') :
    let g := mkAigerSeqOfEnv m g' env'
    g.Wf ∧ g.I = In.sum ∧ g.L = Reg.sum ∧ g.O = Out.sum ∧
    g.latchReset = m.latchReset ∧
    (∀ pc : List (Nat × Bool), g.toSeqCircuit pc = m.toSeqCircuit pc) := by
  intro g
  have hEnv0 := hEnv (unpackBits (Bits.zero In.sum)) (unpackBits (Bits.zero Reg.sum))
  have hnr := flattenHVecLits_ok (readHVecLits_ok hEnv0 m.nextRegSlots Reg 0)
  have hout := flattenHVecLits_ok (readHVecLits_ok hEnv0 m.outSlots Out 0)
  have hM_eq : g'.A + 1 + g'.nodes.size - 1 = In.sum + Reg.sum + g'.nodes.size := by
    rw [hg'A, Nat.add_right_comm, Nat.add_sub_cancel]
  have hwfSeq : g.Wf := {
    m_le := by
      dsimp only [g, AigerSeq.M, mkAigerSeqOfEnv]
      have hlen := hg'.len_le
      rw [hg'A, Nat.add_right_comm] at hlen
      exact Nat.le_trans (Nat.le_succ _) hlen
    latchNext_sz := hnr.1
    latchReset_sz := m.checkWf_latchReset_size hwf
    outs_sz := hout.1
    ands_sz := rfl
    latchNext_bd := fun i hi => by
      dsimp only [g, mkAigerSeqOfEnv] at hi
      have h := litWf_toNat_le (hnr.2.1 i (hnr.1 ▸ hi))
      rw [hM_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at h
      exact h
    outs_bd := fun j hj => by
      dsimp only [g, mkAigerSeqOfEnv] at hj
      have h := litWf_toNat_le (hout.2.1 j (hout.1 ▸ hj))
      rw [hM_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at h
      exact h
    ands_wf := fun j hj =>
      have hw := hg'A ▸ hg'.wf j hj
      ⟨hw.1, hw.2, hg'.sorted j hj⟩
  }
  refine ⟨hwfSeq, rfl, rfl, rfl, rfl, fun pc => ?_⟩
  have hToAig : ({ A := In.sum + Reg.sum, nodes := g'.nodes } : Aig) = g' := by
    cases g'; cases hg'A; rfl
  dsimp only [g, AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, mkAigerSeqOfEnv, latchResetsMatch]
  congr 1 <;> funext inp st k
  · have hk := (flattenHVecLits_ok (readHVecLits_ok (hEnv (unpackBits inp) (unpackBits st))
      m.nextRegSlots Reg 0)).2.2 k
    dsimp only [AigerSeq.evalLit, AigerSeq.toAig, WordModule.step]
    rw [hToAig]; rw [packBits_unpackBits, packBits_unpackBits] at hk; exact hk
  · have hk := (flattenHVecLits_ok (readHVecLits_ok (hEnv (unpackBits inp) (unpackBits st))
      m.outSlots Out 0)).2.2 k
    dsimp only [AigerSeq.evalLit, AigerSeq.toAig, WordModule.step]
    rw [hToAig]; rw [packBits_unpackBits, packBits_unpackBits] at hk; exact hk

/-- Full soundness of `compileWordToAigSeq`: well-formed `AigerSeq`, exact dimensions, and
propositional equality of `SeqCircuit` semantics (`g.toSeqCircuit pc = m.toSeqCircuit pc`). -/
theorem compileWordToAigSeq_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) :
    g.Wf ∧ g.I = In.sum ∧ g.L = Reg.sum ∧ g.O = Out.sum ∧
    g.latchReset = m.latchReset ∧
    (∀ pc : List (Nat × Bool), g.toSeqCircuit pc = m.toSeqCircuit pc) := by
  dsimp only [compileWordToAigSeq] at hc
  cases hcore : compileWordCore m with
  | none => rw [hcore] at hc; cases hc
  | some p =>
    rw [hcore] at hc; dsimp only at hc
    have hcs := compileWordCore_sound m hcore
    cases Option.some.inj hc
    exact mkAigerSeqOfEnv_sound m hwf hcs.1 hcs.2.1 hcs.2.2

private theorem seqCircuit_step_eq {c1 c2 : SeqCircuit} (h : c1 = c2)
    {nI nR nO : Nat} (hI : c1.nIn = nI) (hR : c1.nReg = nR) (hO : c1.nOut = nO)
    (inp : Bits nI) (st : Bits nR) :
    Bits.cast hR (c1.nextState (Bits.cast hI.symm inp) (Bits.cast hR.symm st)) =
      Bits.cast (h ▸ hR) (c2.nextState (Bits.cast (h ▸ hI).symm inp) (Bits.cast (h ▸ hR).symm st)) ∧
    Bits.cast hO (c1.outFn (Bits.cast hI.symm inp) (Bits.cast hR.symm st)) =
      Bits.cast (h ▸ hO) (c2.outFn (Bits.cast (h ▸ hI).symm inp) (Bits.cast (h ▸ hR).symm st)) := by
  subst h; exact ⟨rfl, rfl⟩

private theorem eval_eq_of_toSeqCircuit_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (g : AigerSeq)
    (hI : g.I = In.sum) (hL : g.L = Reg.sum) (hO : g.O = Out.sum)
    (heq : g.toSeqCircuit [] = m.toSeqCircuit [])
    (ins : BitVecs In) (regs : BitVecs Reg) :
    let (nr, out) := m.step ins regs
    (fun i : Fin g.L =>
      g.evalLit (Bits.cast hI.symm (packBits ins)) (Bits.cast hL.symm (packBits regs))
        (g.latchNext.getD i.val 0)) = Bits.cast hL.symm (packBits nr) ∧
    (fun j : Fin g.O =>
      g.evalLit (Bits.cast hI.symm (packBits ins)) (Bits.cast hL.symm (packBits regs))
        (g.outs.getD j.val 0)) = Bits.cast hO.symm (packBits out) := by
  cases g; dsimp only at hI hL hO; subst hI hL hO
  have hst := seqCircuit_step_eq heq rfl rfl rfl (packBits ins) (packBits regs)
  dsimp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit] at hst
  simp only [Bits.cast_rfl] at hst ⊢
  rw [unpackBits_packBits, unpackBits_packBits] at hst
  exact hst

/-- Direct `packBits` evaluation corollary of `compileWordToAigSeq_sound`. -/
theorem compileWordToAigSeq_eval_eq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) :
    ∃ (hI : g.I = In.sum) (hL : g.L = Reg.sum) (hO : g.O = Out.sum),
      ∀ (ins : BitVecs In) (regs : BitVecs Reg),
        let (nr, out) := m.step ins regs
        (fun i : Fin g.L =>
          g.evalLit (Bits.cast hI.symm (packBits ins)) (Bits.cast hL.symm (packBits regs))
            (g.latchNext.getD i.val 0)) = Bits.cast hL.symm (packBits nr) ∧
        (fun j : Fin g.O =>
          g.evalLit (Bits.cast hI.symm (packBits ins)) (Bits.cast hL.symm (packBits regs))
            (g.outs.getD j.val 0)) = Bits.cast hO.symm (packBits out) :=
  have hs := compileWordToAigSeq_sound m hwf hc
  ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1,
    eval_eq_of_toSeqCircuit_eq m g hs.2.1 hs.2.2.1 hs.2.2.2.1 (hs.2.2.2.2.2 [])⟩

/-- The `.base` of `compileWordToAig19 m` agrees identically with `compileWordToAigSeq m`. -/
theorem compileWordToAig19_base {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h : Aiger19}
    (hc : compileWordToAig19 m = some h) :
    compileWordToAigSeq m = some h.base := by
  dsimp only [compileWordToAig19] at hc; dsimp only [compileWordToAigSeq]
  cases hcore : compileWordCore m with
  | none => rw [hcore] at hc; cases hc
  | some p => rw [hcore] at hc; dsimp only at hc; cases Option.some.inj hc; rfl

/-- When `m.badSlots = #[]`, `compileWordToAig19 m` equals
`(compileWordToAigSeq m).map Aiger19.ofSeq`. -/
theorem compileWordToAig19_of_badSlots_empty {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hb : m.badSlots = #[]) :
    compileWordToAig19 m = (compileWordToAigSeq m).map Aiger19.ofSeq := by
  dsimp only [compileWordToAig19, compileWordToAigSeq]
  cases compileWordCore m with
  | none => rfl
  | some p =>
    dsimp only [Option.map, Aiger19.ofSeq, readBadLits]
    simp only [hb, Array.map_empty, Array.size_empty, beq_self_eq_true, ↓reduceIte]

theorem compileWordToAig19_bad_size {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h : Aiger19}
    (hc : compileWordToAig19 m = some h) : h.bad.size = m.badSlots.size := by
  dsimp only [compileWordToAig19] at hc
  cases hcore : compileWordCore m with
  | none => rw [hcore] at hc; cases hc
  | some p =>
    rw [hcore] at hc; dsimp only at hc; cases Option.some.inj hc
    unfold readBadLits; exact Array.size_map

private theorem aiger19_wf_of_fields {base : AigerSeq} {bad : Array UInt32} {nf : Nat}
    (hbase : base.Wf)
    (hbad : ∀ i (hi : i < bad.size), bad[i].toNat ≤ 2 * base.M + 1) :
    ({ base := base, bad := bad, cons := #[], justice := #[], fair := #[],
       nFields := nf } : Aiger19).Wf := {
  base_wf := hbase
  bad_bd := hbad
  cons_bd := fun _ hi => absurd hi (Nat.not_lt_zero _)
  justice_bd := fun _ hi => absurd hi (Nat.not_lt_zero _)
  fair_bd := fun _ hi => absurd hi (Nat.not_lt_zero _)
}

private theorem compileWordToAig19_sound_core {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true)
    {g' : Aig} {env' : Array (Σ w : Nat, LitVec w)}
    (hcore : compileWordCore m = some (g', env'))
    {h : Aiger19} (hbase : h.base = mkAigerSeqOfEnv m g' env')
    (hbad : h.bad = readBadLits env' m.badSlots)
    (hcons : h.cons = #[]) (hjust : h.justice = #[]) (hfair : h.fair = #[])
    (hsz_eq : h.bad.size = m.badSlots.size) :
    h.Wf ∧ h.cons.size = 0 ∧ h.bad.size = m.badSlots.size ∧
    ∃ (hI : h.base.I = In.sum) (hL : h.base.L = Reg.sum) (_hO : h.base.O = Out.sum),
      (∀ pc : List (Nat × Bool), h.base.toSeqCircuit pc = m.toSeqCircuit pc) ∧
      (∀ (ins : BitVecs In) (regs : BitVecs Reg),
        let (nr, out) := m.step ins regs
        (fun i : Fin Reg.sum =>
          h.base.evalLit (Bits.cast hI.symm (packBits ins))
            (Bits.cast hL.symm (packBits regs)) (h.base.latchNext.getD i.val 0)) =
          packBits nr ∧
        (fun j : Fin Out.sum =>
          h.base.evalLit (Bits.cast hI.symm (packBits ins))
            (Bits.cast hL.symm (packBits regs)) (h.base.outs.getD j.val 0)) =
          packBits out) ∧
      (∀ (prop : Nat) (hp : prop < m.badSlots.size)
         (ins : BitVecs In) (regs : BitVecs Reg),
        h.base.evalLit (Bits.cast hI.symm (packBits ins))
          (Bits.cast hL.symm (packBits regs))
          (h.bad[prop]'(hsz_eq ▸ hp)) =
          m.evalBad ins regs prop) := by
  have hcs := compileWordCore_sound m hcore
  have hseq := mkAigerSeqOfEnv_sound m hwf hcs.1 hcs.2.1 hcs.2.2
  have hbad0 := readBadLits_ok
    (hcs.2.2 (unpackBits (Bits.zero In.sum)) (unpackBits (Bits.zero Reg.sum))) m.badSlots
  have hToAig : ({ A := In.sum + Reg.sum, nodes := g'.nodes } : Aig) = g' := by
    cases g'; cases hcs.1; rfl
  cases h with
  | mk hb_ b_ c_ j_ f_ nf_ =>
    dsimp only at hbase hbad hcons hjust hfair hsz_eq ⊢
    have hwf19 : (Aiger19.mk hb_ b_ c_ j_ f_ nf_).Wf := {
      base_wf := hbase.symm ▸ hseq.1
      bad_bd := fun i hi => by
        subst hbase hbad
        have h1 := litWf_toNat_le (hbad0.2.1 i hi)
        rw [hcs.1, Nat.add_right_comm, Nat.add_sub_cancel] at h1; exact h1
      cons_bd := fun _ hi => absurd (hcons ▸ hi) (Nat.not_lt_zero _)
      justice_bd := fun _ hi => absurd (hjust ▸ hi) (Nat.not_lt_zero _)
      fair_bd := fun _ hi => absurd (hfair ▸ hi) (Nat.not_lt_zero _)
    }
    refine ⟨hwf19, by rw [hcons]; rfl, hsz_eq, hbase ▸ rfl, hbase ▸ rfl, hbase ▸ rfl,
      fun pc => hbase.symm ▸ hseq.2.2.2.2.2 pc, fun ins regs => ?_, fun prop hp ins regs => ?_⟩
    · subst hbase
      exact eval_eq_of_toSeqCircuit_eq m (mkAigerSeqOfEnv m g' env') rfl rfl rfl
        (hseq.2.2.2.2.2 []) ins regs
    · subst hbase hbad
      have hbadEv := (readBadLits_ok (hcs.2.2 ins regs) m.badSlots).2.2 prop hp
      dsimp only [AigerSeq.evalLit, AigerSeq.toAig, mkAigerSeqOfEnv, WordModule.evalBad]
      rw [hToAig]; exact hbadEv

/-- Full soundness of `compileWordToAig19`: `Aiger19.Wf`, `h.cons.size = 0`,
`h.bad.size = m.badSlots.size`, exact `SeqCircuit` agreement, direct `packBits` step evaluation,
and bit-exact `h.bad` evaluation matching `m.evalBad`. -/
theorem compileWordToAig19_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {h : Aiger19}
    (hc : compileWordToAig19 m = some h) :
    h.Wf ∧ h.cons.size = 0 ∧ h.bad.size = m.badSlots.size ∧
    ∃ (hI : h.base.I = In.sum) (hL : h.base.L = Reg.sum) (_hO : h.base.O = Out.sum),
      (∀ pc : List (Nat × Bool), h.base.toSeqCircuit pc = m.toSeqCircuit pc) ∧
      (∀ (ins : BitVecs In) (regs : BitVecs Reg),
        let (nr, out) := m.step ins regs
        (fun i : Fin Reg.sum =>
          h.base.evalLit (Bits.cast hI.symm (packBits ins))
            (Bits.cast hL.symm (packBits regs)) (h.base.latchNext.getD i.val 0)) =
          packBits nr ∧
        (fun j : Fin Out.sum =>
          h.base.evalLit (Bits.cast hI.symm (packBits ins))
            (Bits.cast hL.symm (packBits regs)) (h.base.outs.getD j.val 0)) =
          packBits out) ∧
      (∀ (prop : Nat) (hp : prop < m.badSlots.size)
         (ins : BitVecs In) (regs : BitVecs Reg),
        h.base.evalLit (Bits.cast hI.symm (packBits ins))
          (Bits.cast hL.symm (packBits regs))
          (h.bad[prop]'(compileWordToAig19_bad_size m hc ▸ hp)) =
          m.evalBad ins regs prop) := by
  have hsz := compileWordToAig19_bad_size m hc
  dsimp only [compileWordToAig19] at hc
  cases hcore : compileWordCore m with
  | none => rw [hcore] at hc; cases hc
  | some p =>
    rw [hcore] at hc; dsimp only at hc
    have heq := (Option.some.inj hc).symm
    exact compileWordToAig19_sound_core m hwf hcore (congrArg Aiger19.base heq)
      (congrArg Aiger19.bad heq) (congrArg Aiger19.cons heq)
      (congrArg Aiger19.justice heq) (congrArg Aiger19.fair heq) hsz

/-! ## 6. Symbolic AIGER & `RMAP1` Round-Trip Corollaries -/

/-- Symbolic AIGER 1.0 parser round-trip on `encodeAigerSeq` of any compiled `WordModule`. -/
theorem parseAigerSeq_encode_compileWordToAigSeq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) (hO : Out.sum < 2 ^ 32) :
    parseAigerSeq (encodeAigerSeq g) = some g := by
  obtain ⟨hwfG, _, _, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  exact parseAigerSeq_encodeAigerSeq hwfG (hOg.symm ▸ hO)

/-- Symbolic AIGER 1.9 parser round-trip on `encodeAigerSeq` of any compiled `WordModule`. -/
theorem parseAiger19_encode_compileWordToAigSeq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) (hO : Out.sum < 2 ^ 32) :
    parseAiger19 (encodeAigerSeq g) = some (Aiger19.ofSeq g) := by
  obtain ⟨hwfG, _, _, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  exact parseAiger19_encodeAigerSeq hwfG (hOg.symm ▸ hO)

/-- Symbolic ARiSCA AIGER parser round-trip on `encodeAigerSeq` of any compiled `WordCombModule`. -/
theorem arisca_parseAig_encode_compileWordToAigSeq {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) (hO : Out.sum < 2 ^ 32) :
    LeanQbe.T.Examples.Arisca.parseAig ((encodeAigerSeq g).map UInt8.toNat) = some g.toArisca := by
  obtain ⟨hwfG, _, hLg, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  exact arisca_parseAig_encodeAigerSeq hwfG (hLg.trans List.sum_nil) (hOg.symm ▸ hO)

/-- Symbolic `RMAP1` parser round-trip for a compiled `WordModule` against `L1` impl latches. -/
theorem parseRMap_encodeRMapFull_word {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) {rm : RMap} {L1 : Nat}
    (hrm : rm.Wf In.sum Reg.sum L1)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32) :
    parseRMap (encodeRMapFull rm) g.I g.L L1 = some rm := by
  obtain ⟨hwfG, hI, hL, _, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  have hM : In.sum + Reg.sum + g.A ≤ aigerMaxM := hI ▸ hL ▸ hwfG.m_le
  have hIL : In.sum + Reg.sum ≤ aigerMaxM := Nat.le_trans (Nat.le_add_right _ _) hM
  rw [hI, hL]
  exact parseRMap_encodeRMapFull hrm
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hIL) (by decide))
    (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hIL) (by decide))
    hL1 hNP

end

end LeanQbe.T.Examples.Quartz.Backend
