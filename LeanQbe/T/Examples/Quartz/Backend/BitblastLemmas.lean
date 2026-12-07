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

namespace LeanQbe.T.Examples.Quartz.Backend

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Seq

@[expose] public section

/-! ## 1. Slot-Environment & Tuple Compilation Invariants -/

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

/-- Tuple invariant for compiled `HVec` results. -/
def HVecCompileOk (g : Aig) (ρ : Nat → Bool) :
    {ws : List Nat} → BitVecs ws → HVec LitVec ws → Prop :=
  HVecRel fun w v lv => VecWf g w lv ∧ VecEval g ρ lv v

end

public section

/-! ## 2. Operator Soundness (`slt`, `zext`, `sext`, `sub`, `ofBool`, 1-bit helpers) -/

private theorem array_ofFn_getD_lt_loc {α : Type} {n : Nat} (f : Fin n → α) (d : α)
    {j : Nat} (hj : j < n) :
    (Array.ofFn f).getD j d = f ⟨j, hj⟩ := by
  have hsz : j < (Array.ofFn f).size := by simp [hj]
  change (if h : j < (Array.ofFn f).size then (Array.ofFn f)[j] else d) = _
  simp only [hsz, ↓reduceDIte, Array.getElem_ofFn]

private theorem evalLit_ofNat_two_mul_loc {g : Aig} {k : Nat} (ρ : Nat → Bool)
    (hk1 : 1 ≤ k) (hk2 : k ≤ g.A) (h2 : 2 * k < 2 ^ 32) :
    LitWf g (UInt32.ofNat (2 * k)) ∧ g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k := by
  have hlsr := u32_ofNat_two_mul_lsr1 h2
  have hand := u32_ofNat_two_mul_and1 h2
  refine ⟨by unfold LitWf; rw [hlsr]; omega, ?_⟩
  unfold Aig.evalLit
  rw [hlsr, hand, Aig.evalNode_atom g ρ hk1 hk2]
  simp

private theorem flipMsb_getLsbD {w : Nat} (hw : 0 < w) (v : BitVec w) {j : Nat} (hj : j < w) :
    (v ^^^ (1#w <<< (w - 1))).getLsbD j =
      if j == w - 1 then !(v.getLsbD j) else v.getLsbD j := by
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, decide_eq_true hj, Bool.true_and]
  by_cases heq : j = w - 1
  · subst heq
    simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self,
      BitVec.getLsbD_one, hw, decide_true, beq_self_eq_true, ↓reduceIte, Bool.xor_true]
  · have hlt : j < w - 1 := by omega
    simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.xor_false,
      beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]

private theorem flipMsb_eq_add {w : Nat} (hw : 0 < w) (v : BitVec w) :
    v ^^^ (1#w <<< (w - 1)) = v + (1#w <<< (w - 1)) := by
  have hpow : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2pow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hm_nat : (1#w <<< (w - 1) : BitVec w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  have hbit_of_lt : ∀ (n : Nat), n < 2 ^ w → n.testBit (w - 1) = decide (2 ^ (w - 1) ≤ n) := by
    intro n hn
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases hle : 2 ^ (w - 1) ≤ n
    · have hq : n / 2 ^ (w - 1) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by rw [Nat.two_mul]; omega)
      simp [hle, hq]
    · have hq : n / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hle, hq]
  have htb_add : ∀ (a j q : Nat), (a + 2 ^ (j + 1) * q).testBit j = a.testBit j := by
    intro a j q
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h2j : 2 ^ (j + 1) * q = (2 * q) * 2 ^ j := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, Nat.mul_comm (2 ^ j) q,
        ← Nat.mul_assoc]
    rw [h2j, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_left]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [flipMsb_getLsbD hw v hj]
  change _ = (v + (1#w <<< (w - 1))).toNat.testBit j
  rw [BitVec.toNat_add, hm_nat]
  by_cases hmsb : 2 ^ (w - 1) ≤ v.toNat
  · have hadd : (v.toNat + 2 ^ (w - 1)) % 2 ^ w = v.toNat - 2 ^ (w - 1) := by
      have hv := v.isLt
      have h1 : v.toNat + 2 ^ (w - 1) = (v.toNat - 2 ^ (w - 1)) + 2 ^ w := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    by_cases heq : j = w - 1
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      have h1 : v.getLsbD (w - 1) = true := by
        change v.toNat.testBit (w - 1) = true
        rw [hbit_of_lt v.toNat v.isLt]; exact decide_eq_true hmsb
      have h2 : (v.toNat - 2 ^ (w - 1)).testBit (w - 1) = false := by
        rw [hbit_of_lt _ (by have := v.isLt; omega)]
        exact decide_eq_false (by have := v.isLt; omega)
      rw [h1, h2]; rfl
    · have hjlt : j < w - 1 := by omega
      simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ (w - 1) := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hsplit : v.toNat = (v.toNat - 2 ^ (w - 1)) + 2 ^ (j + 1) * q := by omega
      change v.toNat.testBit j = (v.toNat - 2 ^ (w - 1)).testBit j
      conv => lhs; rw [hsplit]
      exact htb_add _ j q
  · have hlt_m : v.toNat < 2 ^ (w - 1) := Nat.lt_of_not_le hmsb
    have hadd : (v.toNat + 2 ^ (w - 1)) % 2 ^ w = v.toNat + 2 ^ (w - 1) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hadd]
    by_cases heq : j = w - 1
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      have h1 : v.getLsbD (w - 1) = false := by
        change v.toNat.testBit (w - 1) = false
        rw [hbit_of_lt v.toNat v.isLt]; exact decide_eq_false hmsb
      have h2 : (v.toNat + 2 ^ (w - 1)).testBit (w - 1) = true := by
        rw [hbit_of_lt _ (by omega)]; exact decide_eq_true (by omega)
      rw [h1, h2]; rfl
    · have hjlt : j < w - 1 := by omega
      simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ (w - 1) := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      change v.toNat.testBit j = (v.toNat + 2 ^ (w - 1)).testBit j
      rw [hq]
      exact (htb_add v.toNat j q).symm

private theorem slt_eq_ult_flipMsb {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    (a ^^^ (1#w <<< (w - 1))).ult (b ^^^ (1#w <<< (w - 1))) = a.slt b := by
  have hpow : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2pow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  have h1lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hm_nat : (1#w <<< (w - 1) : BitVec w).toNat = 2 ^ (w - 1) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  have hrel : ∀ x : BitVec w,
      ((x ^^^ (1#w <<< (w - 1))).toNat : Int) = x.toInt + (2 ^ (w - 1) : Int) := by
    intro x
    rw [flipMsb_eq_add hw x, BitVec.toNat_add, hm_nat, BitVec.toInt_eq_toNat_cond]
    have hx := x.isLt
    have h2I : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
    have h2powI : ((2 ^ w : Nat) : Int) = 2 * ((2 ^ (w - 1) : Nat) : Int) := by
      rw [h2pow]; push_cast; omega
    by_cases hlt : 2 * x.toNat < 2 ^ w
    · simp only [hlt, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      push_cast; omega
    · simp only [hlt, ↓reduceIte]
      have hge : 2 ^ (w - 1) ≤ x.toNat := by omega
      have hmod : (x.toNat + 2 ^ (w - 1)) % 2 ^ w = x.toNat - 2 ^ (w - 1) := by
        have h1 : x.toNat + 2 ^ (w - 1) = (x.toNat - 2 ^ (w - 1)) + 2 ^ w := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, ← h2I]
      omega
  unfold BitVec.ult BitVec.slt
  have ha := hrel a
  have hb := hrel b
  exact decide_eq_decide.mpr (by omega)

theorem flipMsbVec_ok {g : Aig} {w : Nat} (hw : 0 < w) {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (flipMsbVec w src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (flipMsbVec w src) (v ^^^ (1#w <<< (w - 1))) := by
  refine ⟨⟨by simp [flipMsbVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
  · unfold flipMsbVec; rw [array_ofFn_getD_lt_loc _ _ hj]
    split
    · exact (hs.bd j hj).xor1
    · exact hs.bd j hj
  · unfold flipMsbVec; rw [array_ofFn_getD_lt_loc _ _ hj, flipMsb_getLsbD hw v hj]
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
  by_cases hw0 : w == 0
  · have h0 : w = 0 := beq_iff_eq.mp hw0
    subst h0
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    refine ⟨Aig.extends_rfl g, hg, LitWf.zero g, fun ρ vl vr _ _ => ?_⟩
    rw [Aig.evalLit_zero, BitVec.slt]
    have hv1 : vl = 0#0 := Subsingleton.elim _ _
    have hv2 : vr = 0#0 := Subsingleton.elim _ _
    subst hv1 hv2; decide
  · have hw_pos : 0 < w := by simp only [beq_iff_eq] at hw0; omega
    simp only [hw0, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hlf_wf, hlf_ev⟩ := flipMsbVec_ok hw_pos hl
    obtain ⟨hrf_wf, hrf_ev⟩ := flipMsbVec_ok hw_pos hr
    obtain ⟨he, hg', hout, hev⟩ := blastUltVec_ok hg hlf_wf hrf_wf hm
    refine ⟨he, hg', hout, fun ρ vl vr hvl hvr => ?_⟩
    rw [hev ρ _ _ (hlf_ev ρ vl hvl) (hrf_ev ρ vr hvr), slt_eq_ult_flipMsb hw_pos vl vr]

/-- Soundness of `blastZextVec` (`BitVec.setWidth w'`). -/
theorem blastZextVec_ok {g : Aig} {w : Nat} (w' : Nat) {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w' (blastZextVec w' src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (blastZextVec w' src) (v.setWidth w') := by
  obtain ⟨hwf, hev⟩ := blastExtractVec_ok 0 w' hs
  refine ⟨hwf, fun ρ v hv j hj => ?_⟩
  rw [blastZextVec, hev ρ v hv j hj, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    Nat.zero_add]

/-- Soundness of `blastSextVec` (`BitVec.signExtend w'`). -/
theorem blastSextVec_ok {g : Aig} {w : Nat} (w' : Nat) {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w' (blastSextVec w w' src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (blastSextVec w w' src) (v.signExtend w') := by
  refine ⟨⟨by simp [blastSextVec], fun j hj => ?_⟩, fun ρ v hv j hj => ?_⟩
  · unfold blastSextVec; rw [array_ofFn_getD_lt_loc _ _ hj]
    split
    · exact hs.bd j (by assumption)
    · split
      · exact hs.bd (w - 1) (by omega)
      · exact LitWf.zero g
  · unfold blastSextVec; rw [array_ofFn_getD_lt_loc _ _ hj, BitVec.getLsbD_signExtend,
      decide_eq_true hj, Bool.true_and]
    split
    · next hlt => exact hv j hlt
    · next hge =>
      split
      · next hw_pos =>
        rw [BitVec.msb_eq_getLsbD_last]
        exact hv (w - 1) (by omega)
      · next hw0 =>
        have h0 : w = 0 := by omega
        subst h0
        have hv0 : v = 0#0 := Subsingleton.elim _ _
        subst hv0
        simp [Aig.evalLit_zero]

/-- Soundness of `blastSubVec` (`lhs - rhs`). -/
theorem blastSubVec_ok {g g' : Aig} {w : Nat} {lhs rhs out : Array UInt32}
    (hg : BlastAigWf g) (hl : VecWf g w lhs) (hr : VecWf g w rhs)
    (hm : blastSubVec g w lhs rhs = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' w out ∧
    ∀ ρ (vl vr : BitVec w), VecEval g ρ lhs vl → VecEval g ρ rhs vr →
      VecEval g' ρ out (vl - vr) := by
  unfold blastSubVec at hm
  rcases h1 : blastSubBorrow g w lhs rhs with _ | ⟨g1, d, u⟩
  · simp [h1] at hm
  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  obtain ⟨he, hg', hd, _, hev⟩ := blastSubBorrow_ok hg hl hr h1
  exact ⟨he, hg', hd, fun ρ vl vr hvl hvr => (hev ρ vl vr hvl hvr).1⟩

/-- Soundness of `bitToVec1` (`#[lit]` ↔ `if b then 1#1 else 0#1`). -/
theorem bitToVec1_ok {g : Aig} {lit : UInt32} (hl : LitWf g lit) :
    VecWf g 1 (bitToVec1 lit) ∧
    ∀ ρ b, g.evalLit ρ lit = b → VecEval g ρ (bitToVec1 lit) (if b then 1#1 else 0#1) := by
  refine ⟨⟨rfl, fun j hj => by
      have h0 : j = 0 := by omega
      subst h0; simpa [bitToVec1] using hl⟩,
    fun ρ b hb j hj => by
      have h0 : j = 0 := by omega
      subst h0
      cases b <;> simpa [bitToVec1] using hb⟩

/-- Soundness of `blastOfBoolVec`. -/
theorem blastOfBoolVec_ok (g : Aig) (b : Bool) :
    VecWf g 1 (blastOfBoolVec b) ∧ ∀ ρ, VecEval g ρ (blastOfBoolVec b) (BitVec.ofBool b) := by
  cases b
  · exact ⟨(bitToVec1_ok (LitWf.zero g)).1, fun ρ => (bitToVec1_ok (LitWf.zero g)).2 ρ false
      (Aig.evalLit_zero g ρ)⟩
  · exact ⟨(bitToVec1_ok (LitWf.one g)).1, fun ρ => (bitToVec1_ok (LitWf.one g)).2 ρ true
      (Aig.evalLit_one g ρ)⟩

private theorem bv1_beq_one_eq_getLsbD0 (c : BitVec 1) : (c == 1#1) = c.getLsbD 0 := by
  cases hc : c.getLsbD 0
  · have h0 : c = 0#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simpa using hc
    subst h0; decide
  · have h1 : c = 1#1 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : i = 0 := by omega
      subst this; simpa using hc
    subst h1; decide

private theorem bv_ult_eq_decide_lt {w : Nat} (a b : BitVec w) :
    (if a.ult b then (1#1 : BitVec 1) else 0#1) = (if a < b then 1#1 else 0#1) := by
  have h : a.ult b = decide (a < b) := by rw [BitVec.ult]; simp [BitVec.lt_def]
  rw [h]
  by_cases hlt : a < b <;> simp [hlt]

/-! ## 3. Direct `WordOp` & `List WordOp` Inductive Compiler Soundness -/

/-- Sharded composition theorem: compiling `xs ++ ys` equals threading `compileWordRange` across
each chunk sequentially. -/
theorem compileWordRange_append :
    ∀ (xs ys : List WordOp) (g : Aig) (env : Array (Σ w : Nat, LitVec w)),
      compileWordRange (xs ++ ys) g env =
        (compileWordRange xs g env).bind fun (g1, env1) => compileWordRange ys g1 env1
  | [], _, _, _ => rfl
  | op :: xs, ys, g, env => by
    simp only [List.cons_append, compileWordRange]
    cases compileWordOp g env op with
    | none => rfl
    | some p => exact compileWordRange_append xs ys p.1 (env.push ⟨op.outWidth, p.2⟩)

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
  sz := by simp [hok.sz]
  at_ k hk := by
    have hsz := hok.sz
    simp only [Array.size_push] at hk
    by_cases hlt : k < envBv.size
    · have hlt2 : k < envLit.size := by omega
      obtain ⟨w', v', lv', h1, h2, hwf', hev'⟩ := hok.at_ k hlt
      exact ⟨w', v', lv',
        by simp [Array.getElem_push_lt hlt, h1],
        by simp [Array.getElem_push_lt hlt2, h2], hwf', hev'⟩
    · have hk1 : k = envBv.size := by omega
      have hk2 : k = envLit.size := by omega
      refine ⟨w, v, lv, ?_, ?_, hwf, hev⟩
      · simp [hk1]
      · simp [hk2]

theorem HVecCompileOk.extend {g g' : Aig} {ρ : Nat → Bool} {ws : List Nat}
    {xs : BitVecs ws} {ls : HVec LitVec ws}
    (hext : g ≤ g') (h : HVecCompileOk g ρ xs ls) : HVecCompileOk g' ρ xs ls :=
  HVecRel.mono (fun _ _ _ ⟨hwf, hev⟩ => ⟨hwf.extend hext, hev.extend hext hwf⟩) h

theorem lookupLitVec_ok {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) (w idx : Nat) :
    VecWf g w (lookupLitVec envLit w idx) ∧
    VecEval g ρ (lookupLitVec envLit w idx) (lookupBv envBv w idx) := by
  unfold lookupLitVec lookupBv
  have hsz := hok.sz
  by_cases hlt : idx < envBv.size
  · have hlt2 : idx < envLit.size := by omega
    obtain ⟨w', v, lv, h1, h2, hwf, hev⟩ := hok.at_ idx hlt
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hlt2, h1, h2]
    dsimp only
    by_cases hw : w' = w
    · subst hw
      simp only [↓reduceIte, ↓reduceDIte]
      exact ⟨hwf, hev⟩
    · simp only [hw, ↓reduceIte, ↓reduceDIte]
      obtain ⟨hcwf, hcev⟩ := blastConstVec_ok g w 0#w
      exact ⟨hcwf, hcev ρ⟩
  · have hge1 : envBv.size ≤ idx := Nat.le_of_not_lt hlt
    have hge2 : envLit.size ≤ idx := by omega
    rw [Array.getElem?_eq_none hge1, Array.getElem?_eq_none hge2]
    obtain ⟨hcwf, hcev⟩ := blastConstVec_ok g w 0#w
    exact ⟨hcwf, hcev ρ⟩

/-- Soundness of compiling a single `WordOp`. -/
theorem compileWordOp_sound {g g' : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    {out : Array UInt32} (hg : BlastAigWf g)
    (hok : EnvCompileOk g ρ envBv envLit) (op : WordOp)
    (hc : compileWordOp g envLit op = some (g', out)) :
    g ≤ g' ∧ BlastAigWf g' ∧ VecWf g' op.outWidth out ∧
    VecEval g' ρ out (evalWordOp envBv op) := by
  cases op with
  | const w val =>
    simp only [compileWordOp, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwf, hev⟩ := blastConstVec_ok g w val
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ⟩
  | not w a =>
    simp only [compileWordOp, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwf, hev⟩ := blastNotVec_ok hwa
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ hea⟩
  | and w a b =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg', hwf, hev⟩ := blastAndVec_ok hg hwa hwb hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea heb⟩
  | or w a b =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg', hwf, hev⟩ := blastOrVec_ok hg hwa hwb hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea heb⟩
  | xor w a b =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg', hwf, hev⟩ := blastXorVec_ok hg hwa hwb hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea heb⟩
  | add w a b =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg', hwf, hev⟩ := blastAddVec_ok hg hwa hwb hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea heb⟩
  | sub w a b =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg', hwf, hev⟩ := blastSubVec_ok hg hwa hwb hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea heb⟩
  | mul w a b =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg', hwf, hev⟩ := blastMulVec_ok hg hwa hwb hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea heb⟩
  | shl w nw a s =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hws, hes⟩ := lookupLitVec_ok hok nw s
    obtain ⟨he, hg', hwf, hev⟩ := blastVarShiftVec_ok .shl hg hwa hws hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea hes⟩
  | lshr w nw a s =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hws, hes⟩ := lookupLitVec_ok hok nw s
    obtain ⟨he, hg', hwf, hev⟩ := blastVarShiftVec_ok .ushr hg hwa hws hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea hes⟩
  | ashr w nw a s =>
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hws, hes⟩ := lookupLitVec_ok hok nw s
    obtain ⟨he, hg', hwf, hev⟩ := blastVarShiftVec_ok .ashr hg hwa hws hc
    exact ⟨he, hg', hwf, hev ρ _ _ hea hes⟩
  | eq w a b =>
    dsimp only [compileWordOp, WordOp.outWidth, evalWordOp] at hc ⊢
    rcases h1 : blastEqVec g w (lookupLitVec envLit w a) (lookupLitVec envLit w b) with
      _ | ⟨g1, bit⟩
    · simp [h1] at hc
    simp only [h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg1, hbit, hev1⟩ := blastEqVec_ok hg hwa hwb h1
    obtain ⟨hwfb, hevb⟩ := bitToVec1_ok hbit
    exact ⟨he, hg1, hwfb, hevb ρ _ (hev1 ρ _ _ hea heb)⟩
  | ult w a b =>
    dsimp only [compileWordOp, WordOp.outWidth, evalWordOp] at hc ⊢
    rcases h1 : blastUltVec g w (lookupLitVec envLit w a) (lookupLitVec envLit w b) with
      _ | ⟨g1, bit⟩
    · simp [h1] at hc
    simp only [h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg1, hbit, hev1⟩ := blastUltVec_ok hg hwa hwb h1
    obtain ⟨hwfb, hevb⟩ := bitToVec1_ok hbit
    have hev := hevb ρ _ (hev1 ρ _ _ hea heb)
    rw [bv_ult_eq_decide_lt] at hev
    exact ⟨he, hg1, hwfb, hev⟩
  | slt w a b =>
    dsimp only [compileWordOp, WordOp.outWidth, evalWordOp] at hc ⊢
    rcases h1 : blastSltVec g w (lookupLitVec envLit w a) (lookupLitVec envLit w b) with
      _ | ⟨g1, bit⟩
    · simp [h1] at hc
    simp only [h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok w a
    obtain ⟨hwb, heb⟩ := lookupLitVec_ok hok w b
    obtain ⟨he, hg1, hbit, hev1⟩ := blastSltVec_ok hg hwa hwb h1
    obtain ⟨hwfb, hevb⟩ := bitToVec1_ok hbit
    exact ⟨he, hg1, hwfb, hevb ρ _ (hev1 ρ _ _ hea heb)⟩
  | extract aw lo len a =>
    simp only [compileWordOp, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok aw a
    obtain ⟨hwf, hev⟩ := blastExtractVec_ok lo len hwa
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ hea⟩
  | concat w1 w2 hi lo =>
    simp only [compileWordOp, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwhi, hehi⟩ := lookupLitVec_ok hok w1 hi
    obtain ⟨hwlo, helo⟩ := lookupLitVec_ok hok w2 lo
    obtain ⟨hwf, hev⟩ := blastAppendVec_ok hwhi hwlo
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ _ hehi helo⟩
  | zext aw w' a =>
    simp only [compileWordOp, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok aw a
    obtain ⟨hwf, hev⟩ := blastZextVec_ok w' hwa
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ hea⟩
  | sext aw w' a =>
    simp only [compileWordOp, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok aw a
    obtain ⟨hwf, hev⟩ := blastSextVec_ok w' hwa
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ hea⟩
  | rep ew n a =>
    simp only [compileWordOp, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hwa, hea⟩ := lookupLitVec_ok hok ew a
    obtain ⟨hwf, hev⟩ := blastReplicateVec_ok (n := n) hwa
    exact ⟨Aig.extends_rfl g, hg, hwf, hev ρ _ hea⟩
  | ite w c t f =>
    dsimp only [compileWordOp, WordOp.outWidth, evalWordOp] at hc ⊢
    obtain ⟨hwc, hec⟩ := lookupLitVec_ok hok 1 c
    obtain ⟨hwt, het⟩ := lookupLitVec_ok hok w t
    obtain ⟨hwf_f, hef⟩ := lookupLitVec_ok hok w f
    have hc_bd : LitWf g ((lookupLitVec envLit 1 c).getD 0 0) := hwc.bd 0 (by decide)
    obtain ⟨he, hg', hwf', hev'⟩ := blastMuxVec_ok hg hc_bd hwt hwf_f hc
    refine ⟨he, hg', hwf', ?_⟩
    have hm := hev' ρ _ _ het hef
    have hc_ev : g.evalLit ρ ((lookupLitVec envLit 1 c).getD 0 0) =
        (lookupBv envBv 1 c == 1#1) := by
      rw [hec 0 (by decide), bv1_beq_one_eq_getLsbD0]
    rwa [hc_ev] at hm

/-- Soundness of `compileWordRange` by direct structural induction on `List WordOp`. -/
theorem compileWordRange_sound :
    ∀ (ops : List WordOp) {g g' : Aig} {ρ : Nat → Bool}
      {envBv : Array (Σ w : Nat, BitVec w)}
      {envLit envLit' : Array (Σ w : Nat, LitVec w)},
      BlastAigWf g →
      EnvCompileOk g ρ envBv envLit →
      compileWordRange ops g envLit = some (g', envLit') →
      g ≤ g' ∧ BlastAigWf g' ∧ EnvCompileOk g' ρ (evalWordOps envBv ops) envLit'
  | [], g, _, _, _, _, _, hg, hok, hc => by
    simp only [compileWordRange, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hok⟩
  | op :: rest, g, _, _, envBv, envLit, _, hg, hok, hc => by
    unfold compileWordRange at hc
    rcases h1 : compileWordOp g envLit op with _ | ⟨g1, lv⟩
    · rw [h1] at hc; cases hc
    rw [h1] at hc; dsimp only at hc
    obtain ⟨he1, hg1, hwf1, hev1⟩ := compileWordOp_sound hg hok op h1
    have hok1 := (hok.extend he1).push (evalWordOp envBv op) lv hwf1 hev1
    obtain ⟨he2, hg', hok'⟩ := compileWordRange_sound rest hg1 hok1 hc
    exact ⟨Aig.extends_trans he1 he2, hg', hok'⟩

/-! ## 4. Atom Allocation, Flattening & Bad-Property Lemmas -/

private theorem envCompileOk_pushHVec {g : Aig} {ρ : Nat → Bool} (hg : BlastAigWf g) :
    ∀ {ws : List Nat} (base : Nat) (xs : BitVecs ws)
      {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)},
      1 ≤ base →
      base + ws.sum ≤ g.A + 1 →
      (∀ (j : Nat) (hj : j < ws.sum), ρ (base + j) = packBits xs ⟨j, hj⟩) →
      EnvCompileOk g ρ envBv envLit →
      EnvCompileOk g ρ (pushHVec xs envBv) (pushHVec (allocHVec base ws) envLit)
  | [], _, (), _, _, _, _, _, hok => hok
  | w :: ws, base, (v, rest), _, _, h1, hhi, hρ, hok => by
    simp only [List.sum_cons] at hhi
    simp only [allocHVec, pushHVec]
    have hwf_v : VecWf g w (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (base + j.val))) := by
      refine ⟨by simp, fun j hj => ?_⟩
      rw [array_ofFn_getD_lt_loc _ _ hj]
      have h2 : 2 * (base + j) < 2 ^ 32 := by
        have := hg.len_le; unfold aigerMaxM at this; omega
      exact (evalLit_ofNat_two_mul_loc ρ (by omega) (by omega) h2).1
    have hev_v : VecEval g ρ
        (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (base + j.val))) v := by
      intro j hj
      rw [array_ofFn_getD_lt_loc _ _ hj]
      have h2 : 2 * (base + j) < 2 ^ 32 := by
        have := hg.len_le; unfold aigerMaxM at this; omega
      rw [(evalLit_ofNat_two_mul_loc ρ (by omega) (by omega) h2).2,
        hρ j (by simp [List.sum_cons]; omega)]
      simp [packBits, hj]
    refine envCompileOk_pushHVec hg (base + w) rest (by omega) (by omega) (fun j hj => ?_)
      (hok.push v _ hwf_v hev_v)
    have hρ' := hρ (w + j) (by simp [List.sum_cons]; omega)
    rw [show base + w + j = base + (w + j) by omega, hρ']
    simp [packBits, show ¬ (w + j < w) by omega]

private theorem readHVecLits_ok {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) (slots : Array Nat) :
    ∀ (ws : List Nat) (k : Nat),
      HVecCompileOk g ρ (readHVecBv envBv slots ws k) (readHVecLits envLit slots ws k)
  | [], _ => trivial
  | w :: ws, k =>
    ⟨lookupLitVec_ok hok w (slots.getD k 0), readHVecLits_ok hok slots ws (k + 1)⟩

private theorem array_append_getD {α : Type} (a b : Array α) (d : α) (i : Nat) :
    (a ++ b).getD i d = if i < a.size then a.getD i d else b.getD (i - a.size) d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.size
  · have hlt : i < (a ++ b).size := by simp; omega
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hi, Array.getElem_append_left hi]
    simp [hi]
  · simp only [hi, ↓reduceIte]
    have hge : a.size ≤ i := Nat.le_of_not_lt hi
    by_cases h2 : i - a.size < b.size
    · have hlt : i < (a ++ b).size := by simp; omega
      rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem h2,
        Array.getElem_append_right hge]
    · have hge2 : b.size ≤ i - a.size := Nat.le_of_not_lt h2
      have hge1 : (a ++ b).size ≤ i := by simp; omega
      rw [Array.getElem?_eq_none hge1, Array.getElem?_eq_none hge2]

private theorem flattenHVecLits_ok {g : Aig} {ρ : Nat → Bool} :
    {ws : List Nat} → {xs : BitVecs ws} → {ls : HVec LitVec ws} →
      HVecCompileOk g ρ xs ls →
      (flattenHVecLits ls).size = ws.sum ∧
      (∀ i < ws.sum, LitWf g ((flattenHVecLits ls).getD i 0)) ∧
      (∀ i : Fin ws.sum, g.evalLit ρ ((flattenHVecLits ls).getD i.val 0) = packBits xs i)
  | [], (), (), _ => ⟨rfl, fun _ h => by simp at h, fun i => Fin.elim0 i⟩
  | w :: ws, (_, _), (_, _), ⟨⟨hwf, hev⟩, htail⟩ => by
    obtain ⟨hsz, hbd, hevt⟩ := flattenHVecLits_ok htail
    refine ⟨by simp [flattenHVecLits, hwf.sz, hsz, List.sum_cons], fun i hi => ?_, fun i => ?_⟩
    · simp only [List.sum_cons] at hi
      rw [flattenHVecLits, array_append_getD, hwf.sz]
      split
      · exact hwf.bd i (by assumption)
      · exact hbd (i - w) (by omega)
    · rw [flattenHVecLits, array_append_getD, hwf.sz]
      simp only [packBits]
      split
      · next hlt => exact hev i.val hlt
      · next hge =>
        exact hevt ⟨i.val - w, by have := i.isLt; simp only [List.sum_cons] at this; omega⟩

private theorem readBadLits_ok {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) (badSlots : Array Nat) :
    (readBadLits envLit badSlots).size = badSlots.size ∧
    (∀ i (hi : i < (readBadLits envLit badSlots).size),
      LitWf g ((readBadLits envLit badSlots)[i]'hi)) ∧
    (∀ i (hi : i < badSlots.size),
      g.evalLit ρ ((readBadLits envLit badSlots)[i]'(by simp [readBadLits, hi])) =
        (lookupBv envBv 1 (badSlots.getD i 0) == 1#1)) := by
  refine ⟨by simp [readBadLits], fun i hi => ?_, fun i hi => ?_⟩
  · simp only [readBadLits, Array.size_map] at hi
    simp only [readBadLits, Array.getElem_map]
    exact (lookupLitVec_ok hok 1 badSlots[i]).1.bd 0 (by decide)
  · simp only [readBadLits, Array.getElem_map]
    rw [(lookupLitVec_ok hok 1 badSlots[i]).2 0 (by decide), bv1_beq_one_eq_getLsbD0]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

/-! ## 5. Main Lowering Soundness (`compileWordToAigSeq_sound`, `compileWordToAig19_sound`) -/

private theorem litWf_toNat_le_two_mul {g : Aig} {l : UInt32} (hl : LitWf g l) :
    l.toNat ≤ 2 * (g.A + g.nodes.size) + 1 := by
  unfold LitWf at hl
  rw [u32_lsr1_toNat] at hl
  omega

private theorem compileWordCore_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g' : Aig} {env' : Array (Σ w : Nat, LitVec w)}
    (hc : compileWordCore m = some (g', env')) :
    g'.A = In.sum + Reg.sum ∧ BlastAigWf g' ∧
    ∀ (ins : BitVecs In) (regs : BitVecs Reg),
      EnvCompileOk g' (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (m.evalEnv ins regs) env' := by
  unfold compileWordCore at hc
  dsimp only at hc
  rcases hle : Nat.ble (In.sum + Reg.sum + 1) aigerMaxM with _ | _
  · rw [hle] at hc; cases hc
  rw [hle] at hc; simp only [↓reduceIte] at hc
  have hle' : In.sum + Reg.sum + 1 ≤ aigerMaxM := Nat.ble_eq.mp hle
  let g0 : Aig := { A := In.sum + Reg.sum, nodes := #[] }
  have hg0 : BlastAigWf g0 := ⟨fun _ h => by simp [g0] at h,
    fun _ h => by simp [g0] at h, by simpa [g0] using hle'⟩
  have hAll : ∀ (ins : BitVecs In) (regs : BitVecs Reg),
      g0 ≤ g' ∧ BlastAigWf g' ∧
      EnvCompileOk g' (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (m.evalEnv ins regs) env' := by
    intro ins regs
    have hEmpty : EnvCompileOk g0 (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (#[] : Array (Σ w, BitVec w)) (#[] : Array (Σ w, LitVec w)) :=
      ⟨rfl, fun _ hk => by simp at hk⟩
    have hIn := envCompileOk_pushHVec hg0
      (ρ := AigerSeq.aigEnv (packBits ins) (packBits regs)) 1 ins
      (by omega) (by simp [g0]; omega)
      (fun j hj => by simp [AigerSeq.aigEnv, show 1 ≤ 1 + j ∧ 1 + j ≤ In.sum by omega]) hEmpty
    have hReg := envCompileOk_pushHVec hg0
      (ρ := AigerSeq.aigEnv (packBits ins) (packBits regs)) (1 + In.sum) regs
      (by omega) (by simp [g0]; omega)
      (fun j hj => by
        have hnot : ¬ (1 ≤ 1 + In.sum + j ∧ 1 + In.sum + j ≤ In.sum) := by omega
        have hyes : In.sum + 1 ≤ 1 + In.sum + j ∧ 1 + In.sum + j ≤ In.sum + Reg.sum := by omega
        simp [AigerSeq.aigEnv, hnot, hyes, show 1 + In.sum + j - (In.sum + 1) = j by omega]) hIn
    exact compileWordRange_sound m.stmts.toList hg0 hReg hc
  let zeroBV : ∀ ws : List Nat, BitVecs ws := fun ws => unpackBits (Bits.zero ws.sum)
  obtain ⟨he0, hg', _⟩ := hAll (zeroBV In) (zeroBV Reg)
  exact ⟨he0.1.symm, hg', fun ins regs => (hAll ins regs).2.2⟩

/-- Full soundness of `compileWordToAigSeq`: well-formed `AigerSeq`, exact dimensions, and
propositional equality of `SeqCircuit` semantics (`g.toSeqCircuit pc = m.toSeqCircuit pc`). -/
theorem compileWordToAigSeq_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) :
    g.Wf ∧ g.I = In.sum ∧ g.L = Reg.sum ∧ g.O = Out.sum ∧
    g.latchReset = m.latchReset ∧
    (∀ pc : List (Nat × Bool), g.toSeqCircuit pc = m.toSeqCircuit pc) := by
  unfold compileWordToAigSeq at hc
  rcases hcore : compileWordCore m with _ | ⟨g', env'⟩
  · simp [hcore] at hc
  simp only [hcore, Option.some.injEq] at hc
  subst hc
  obtain ⟨hg'A, hg', hEnv⟩ := compileWordCore_sound m hcore
  let zeroBV : ∀ ws : List Nat, BitVecs ws := fun ws => unpackBits (Bits.zero ws.sum)
  have hEnv0 := hEnv (zeroBV In) (zeroBV Reg)
  obtain ⟨hnr_sz, hnr_bd, _⟩ := flattenHVecLits_ok (readHVecLits_ok hEnv0 m.nextRegSlots Reg 0)
  obtain ⟨hout_sz, hout_bd, _⟩ := flattenHVecLits_ok (readHVecLits_ok hEnv0 m.outSlots Out 0)
  have hwfSeq : (mkAigerSeqOfEnv m g' env').Wf := {
    m_le := by
      dsimp only [AigerSeq.M, mkAigerSeqOfEnv]
      have := hg'.len_le; unfold aigerMaxM at this; rw [hg'A] at this; omega
    latchNext_sz := hnr_sz
    latchReset_sz := m.checkWf_latchReset_size hwf
    outs_sz := hout_sz
    ands_sz := rfl
    latchNext_bd := fun i hi => by
      dsimp only [mkAigerSeqOfEnv] at hi
      have hi' : i < Reg.sum := by omega
      have h := litWf_toNat_le_two_mul (hnr_bd i hi')
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at h
      simpa [AigerSeq.M, mkAigerSeqOfEnv, hg'A] using h
    outs_bd := fun j hj => by
      dsimp only [mkAigerSeqOfEnv] at hj
      have hj' : j < Out.sum := by omega
      have h := litWf_toNat_le_two_mul (hout_bd j hj')
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some] at h
      simpa [AigerSeq.M, mkAigerSeqOfEnv, hg'A] using h
    ands_wf := fun j hj => by
      have h1 := hg'.wf j hj
      have h2 := hg'.sorted j hj
      rw [hg'A] at h1
      exact ⟨h1.1, h1.2, h2⟩
  }
  refine ⟨hwfSeq, rfl, rfl, rfl, rfl, fun pc => ?_⟩
  have hToAig : ({ A := In.sum + Reg.sum, nodes := g'.nodes } : Aig) = g' := by
    cases g'; dsimp only at hg'A; subst hg'A; rfl
  simp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, mkAigerSeqOfEnv, latchResetsMatch]
  congr 1
  · funext inp st i
    have hok := hEnv (unpackBits inp) (unpackBits st)
    have hfl := (flattenHVecLits_ok (readHVecLits_ok hok m.nextRegSlots Reg 0)).2.2 i
    simpa [AigerSeq.evalLit, AigerSeq.toAig, hToAig, packBits_unpackBits, WordModule.step] using hfl
  · funext inp st j
    have hok := hEnv (unpackBits inp) (unpackBits st)
    have hfl := (flattenHVecLits_ok (readHVecLits_ok hok m.outSlots Out 0)).2.2 j
    simpa [AigerSeq.evalLit, AigerSeq.toAig, hToAig, packBits_unpackBits, WordModule.step] using hfl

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
            (g.outs.getD j.val 0)) = Bits.cast hO.symm (packBits out) := by
  obtain ⟨_, hI, hL, hO, _, hcirc⟩ := compileWordToAigSeq_sound m hwf hc
  refine ⟨hI, hL, hO, fun ins regs => ?_⟩
  have heq := hcirc []
  cases g
  dsimp only at hI hL hO
  subst hI hL hO
  simp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, SeqCircuit.mk.injEq,
    true_and, heq_eq_eq] at heq
  rcases heq with ⟨_, hNext, hOutF, _⟩
  simp only [Bits.cast_rfl]
  constructor
  · have h1 := congrFun (congrFun hNext (packBits ins)) (packBits regs)
    simpa [unpackBits_packBits] using h1
  · have h2 := congrFun (congrFun hOutF (packBits ins)) (packBits regs)
    simpa [unpackBits_packBits] using h2

/-- The `.base` of `compileWordToAig19 m` agrees identically with `compileWordToAigSeq m`. -/
theorem compileWordToAig19_base {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h : Aiger19}
    (hc : compileWordToAig19 m = some h) :
    compileWordToAigSeq m = some h.base := by
  unfold compileWordToAig19 at hc
  unfold compileWordToAigSeq
  rcases hcore : compileWordCore m with _ | ⟨g', env'⟩
  · simp [hcore] at hc
  simp only [hcore, Option.some.injEq] at hc ⊢
  rw [← hc]

/-- When `m.badSlots = #[]`, `compileWordToAig19 m` equals
`(compileWordToAigSeq m).map Aiger19.ofSeq`. -/
theorem compileWordToAig19_of_badSlots_empty {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hb : m.badSlots = #[]) :
    compileWordToAig19 m = (compileWordToAigSeq m).map Aiger19.ofSeq := by
  unfold compileWordToAig19 compileWordToAigSeq
  rcases compileWordCore m with _ | ⟨g', env'⟩
  · rfl
  simp [hb, readBadLits, Aiger19.ofSeq]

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
          (h.bad[prop]'(by
            have : h.bad.size = m.badSlots.size := by
              unfold compileWordToAig19 at hc
              rcases hcore : compileWordCore m with _ | ⟨g', env'⟩
              · simp [hcore] at hc
              simp only [hcore, Option.some.injEq] at hc
              rw [← hc]; simp [readBadLits]
            omega)) = m.evalBad ins regs prop) := by
  have hbase := compileWordToAig19_base m hc
  obtain ⟨hwfG, hI, hL, hO, _, hcirc⟩ := compileWordToAigSeq_sound m hwf hbase
  obtain ⟨_, _, _, heval⟩ := compileWordToAigSeq_eval_eq m hwf hbase
  unfold compileWordToAig19 at hc
  rcases hcore : compileWordCore m with _ | ⟨g', env'⟩
  · simp [hcore] at hc
  simp only [hcore, Option.some.injEq] at hc
  subst hc
  obtain ⟨hg'A, _, hEnv⟩ := compileWordCore_sound m hcore
  let zeroBV : ∀ ws : List Nat, BitVecs ws := fun ws => unpackBits (Bits.zero ws.sum)
  obtain ⟨hbad_sz, hbad_wf, _⟩ := readBadLits_ok (hEnv (zeroBV In) (zeroBV Reg)) m.badSlots
  have hwf19 : ({
      base := mkAigerSeqOfEnv m g' env'
      bad := readBadLits env' m.badSlots
      cons := #[]
      justice := #[]
      fair := #[]
      nFields := if (readBadLits env' m.badSlots).size == 0 then 5 else 6 } : Aiger19).Wf := {
    base_wf := hwfG
    bad_bd := fun i hi => by
      have h := litWf_toNat_le_two_mul (hbad_wf i hi)
      simpa [AigerSeq.M, mkAigerSeqOfEnv, hg'A] using h
    cons_bd := fun _ hi => by simp at hi
    justice_bd := fun _ hi => by simp at hi
    fair_bd := fun _ hi => by simp at hi
  }
  have hToAig : ({ A := In.sum + Reg.sum, nodes := g'.nodes } : Aig) = g' := by
    cases g'; dsimp only at hg'A; subst hg'A; rfl
  refine ⟨hwf19, rfl, hbad_sz, hI, hL, hO, hcirc, ⟨fun ins regs => ?_, fun prop hp ins regs => ?_⟩⟩
  · have ⟨h1, h2⟩ := heval ins regs
    constructor
    · funext i
      have hi := congrFun h1 (i.cast hL.symm)
      simpa [Bits.cast] using hi
    · funext j
      have hj := congrFun h2 (j.cast hO.symm)
      simpa [Bits.cast] using hj
  · have hbad_ev := (readBadLits_ok (hEnv ins regs) m.badSlots).2.2 prop hp
    simpa [AigerSeq.evalLit, AigerSeq.toAig, mkAigerSeqOfEnv, hToAig, Bits.cast_rfl,
      WordModule.evalBad] using hbad_ev

/-! ## 6. Symbolic AIGER & `RMAP1` Round-Trip Corollaries -/

/-- Symbolic AIGER 1.0 parser round-trip on `encodeAigerSeq` of any compiled `WordModule`. -/
theorem parseAigerSeq_encode_compileWordToAigSeq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) (hO : Out.sum < 2 ^ 32) :
    parseAigerSeq (encodeAigerSeq g) = some g := by
  obtain ⟨hwfG, _, _, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  exact parseAigerSeq_encodeAigerSeq hwfG (by omega)

/-- Symbolic AIGER 1.9 parser round-trip on `encodeAigerSeq` of any compiled `WordModule`. -/
theorem parseAiger19_encode_compileWordToAigSeq {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) (hO : Out.sum < 2 ^ 32) :
    parseAiger19 (encodeAigerSeq g) = some (Aiger19.ofSeq g) := by
  obtain ⟨hwfG, _, _, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  exact parseAiger19_encodeAigerSeq hwfG (by omega)

/-- Symbolic ARiSCA AIGER parser round-trip on `encodeAigerSeq` of any compiled `WordCombModule`. -/
theorem arisca_parseAig_encode_compileWordToAigSeq {In Out : List Nat}
    (m : WordCombModule In Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) (hO : Out.sum < 2 ^ 32) :
    LeanQbe.T.Examples.Arisca.parseAig ((encodeAigerSeq g).map UInt8.toNat) = some g.toArisca := by
  obtain ⟨hwfG, _, hLg, hOg, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  exact arisca_parseAig_encodeAigerSeq hwfG (by simpa using hLg) (by omega)

/-- Symbolic `RMAP1` parser round-trip for a compiled `WordModule` against `L1` impl latches. -/
theorem parseRMap_encodeRMapFull_word {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) {rm : RMap} {L1 : Nat}
    (hrm : rm.Wf In.sum Reg.sum L1)
    (hL1 : L1 < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32) :
    parseRMap (encodeRMapFull rm) g.I g.L L1 = some rm := by
  obtain ⟨hwfG, hI, hL, _, _, _⟩ := compileWordToAigSeq_sound m hwf hc
  have hM := hwfG.m_le
  unfold AigerSeq.M at hM
  rw [hI, hL]
  exact parseRMap_encodeRMapFull hrm (by omega) (by omega) hL1 hNP

end

end LeanQbe.T.Examples.Quartz.Backend
