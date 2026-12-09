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
import LeanQbe.T.Examples.Quartz.Grind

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
open LeanQbe.T.Examples.Cec.Seq.AigGrind
open LeanQbe.T.Examples.Quartz.Grind
open scoped LeanQbe.T.Examples.Cec.Seq.AigGrind LeanQbe.T.Examples.Quartz.Grind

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

private theorem flipMsb_getLsbD {w : Nat} (v : BitVec w) {j : Nat} (hj : j < w) :
    (v ^^^ (1#w <<< (w - 1))).getLsbD j =
      if j == w - 1 then !(v.getLsbD j) else v.getLsbD j := by
  quartz_bv_grind

private theorem toNat_split_msb {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toNat = (if x.msb then 2 ^ (w - 1) else 0) + (x.setWidth (w - 1)).toNat := by
  have h2pow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hx := x.isLt
  have hdm := Nat.div_add_mod x.toNat (2 ^ (w - 1))
  rw [BitVec.msb_eq_getLsbD_last, BitVec.toNat_setWidth]
  change x.toNat = (if x.toNat.testBit (w - 1) then 2 ^ (w - 1) else 0) + x.toNat % 2 ^ (w - 1)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hge : 2 ^ (w - 1) ≤ x.toNat
  · have hq : x.toNat / 2 ^ (w - 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hq] at hdm ⊢; simp; omega
  · have hq : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq] at hdm ⊢; simp; omega

private theorem slt_eq_ult_flipMsb {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    (a ^^^ (1#w <<< (w - 1))).ult (b ^^^ (1#w <<< (w - 1))) = a.slt b := by
  have h2pow : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
    conv => lhs; rw [show w = (w - 1) + 1 by omega, Int.pow_succ]
    omega
  have hrel (x : BitVec w) :
      ((x ^^^ (1#w <<< (w - 1))).toNat : Int) = x.toInt + (2 : Int) ^ (w - 1) := by
    let y := x ^^^ (1#w <<< (w - 1))
    have hlo : y.setWidth (w - 1) = x.setWidth (w - 1) := by quartz_bv_grind
    have hmsb : y.msb = !x.msb := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
      simpa [y] using flipMsb_getLsbD x (j := w - 1) (by omega)
    rw [BitVec.toInt_eq_msb_cond, toNat_split_msb hw y, hlo, hmsb, toNat_split_msb hw x]
    cases x.msb <;> simp <;> push_cast <;> omega
  unfold BitVec.ult BitVec.slt
  have := hrel a; have := hrel b
  exact decide_eq_decide.mpr (by omega)

theorem flipMsbVec_ok {g : Aig} {w : Nat} (_hw : 0 < w) {src : Array UInt32} (hs : VecWf g w src) :
    VecWf g w (flipMsbVec w src) ∧
    ∀ ρ (v : BitVec w), VecEval g ρ src v →
      VecEval g ρ (flipMsbVec w src) (v ^^^ (1#w <<< (w - 1))) := by
  refine ⟨⟨by simp [flipMsbVec], fun j hj => ?_⟩, fun ρ v hev j hj => ?_⟩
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
  refine ⟨⟨by simp [blastSextVec], fun j hj => ?_⟩, fun ρ v hv j hj => ?_⟩
  · unfold blastSextVec; rw [array_ofFn_getD_lt _ _ hj]
    split
    · exact hs.bd j (by assumption)
    · split
      · exact hs.bd (w - 1) (by omega)
      · exact LitWf.zero g
  · unfold blastSextVec; rw [array_ofFn_getD_lt _ _ hj, BitVec.getLsbD_signExtend,
      decide_eq_true hj, Bool.true_and]
    split
    · exact hv j (by assumption)
    · split
      · rw [BitVec.msb_eq_getLsbD_last]; exact hv (w - 1) (by omega)
      · cases (show w = 0 by omega)
        rw [Subsingleton.elim v 0#0]; simp [Aig.evalLit_zero]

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
  rcases (by simpa [h1] using hm : g1 = g' ∧ d = out) with ⟨rfl, rfl⟩
  obtain ⟨he, hg', hd, _, hev⟩ := blastSubBorrow_ok hg hl hr h1
  exact ⟨he, hg', hd, fun ρ vl vr hvl hvr => (hev ρ vl vr hvl hvr).1⟩

/-- Soundness of `bitToVec1` (`#[lit]` ↔ `if b then 1#1 else 0#1`). -/
theorem bitToVec1_ok {g : Aig} {lit : UInt32} (hl : LitWf g lit) :
    VecWf g 1 (bitToVec1 lit) ∧
    ∀ ρ b, g.evalLit ρ lit = b → VecEval g ρ (bitToVec1 lit) (if b then 1#1 else 0#1) :=
  ⟨⟨rfl, fun j hj => by cases (show j = 0 by omega); simpa [bitToVec1] using hl⟩,
   fun ρ b hb j hj => by cases (show j = 0 by omega); cases b <;> simpa [bitToVec1] using hb⟩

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
  rw [show a.ult b = decide (a < b) by rw [BitVec.ult]; simp [BitVec.lt_def]]
  split <;> simp_all

/-! ## 3. Direct `WordOp` & `List WordOp` Inductive Compiler Soundness -/

/-- Sharded composition theorem: compiling `xs ++ ys` equals threading `compileWordRange` across
each chunk sequentially. -/
theorem compileWordRange_append :
    ∀ (xs ys : List WordOp) (g : Aig) (env : Array (Σ w : Nat, LitVec w)),
      compileWordRange (xs ++ ys) g env =
        (compileWordRange xs g env).bind fun (g1, env1) => compileWordRange ys g1 env1
  | [], _, _, _ => rfl
  | op :: xs, ys, g, env => by
    dsimp only [List.cons_append, compileWordRange]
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
    have hsz := hok.sz; simp only [Array.size_push] at hk
    by_cases hlt : k < envBv.size
    · obtain ⟨w', v', lv', h1, h2, hwf', hev'⟩ := hok.at_ k hlt
      exact ⟨w', v', lv', by simp [Array.getElem_push_lt hlt, h1],
        by simp [Array.getElem_push_lt (hsz ▸ hlt), h2], hwf', hev'⟩
    · cases (show k = envBv.size by omega)
      exact ⟨w, v, lv, by simp, by simp [hsz], hwf, hev⟩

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
  obtain ⟨hcwf, hcev⟩ := blastConstVec_ok g w 0#w
  have hsz := hok.sz
  by_cases hlt : idx < envBv.size
  · obtain ⟨w', v, lv, h1, h2, hwf, hev⟩ := hok.at_ idx hlt
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem (hsz ▸ hlt), h1, h2]
    dsimp only
    by_cases hw : w' = w
    · subst hw; simpa using ⟨hwf, hev⟩
    · simpa [hw] using ⟨hcwf, hcev ρ⟩
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt), Array.getElem?_eq_none (by omega)]
    exact ⟨hcwf, hcev ρ⟩

private theorem bv1_beq_one (c : BitVec 1) : (c == 1#1) = c.getLsbD 0 := by
  cases hc : c.getLsbD 0
  · rw [show c = 0#1 by quartz_bv_grind]; decide
  · rw [show c = 1#1 by quartz_bv_grind]; decide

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
  rcases h1 : res with _ | ⟨g1, bit⟩
  · simp [h1] at hc
  rcases (by simpa [h1] using hc : g1 = g' ∧ bitToVec1 bit = out) with ⟨rfl, rfl⟩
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
  case ult => simpa only [← bv_ult_eq_decide_lt] using compileCmpOp_ok hok hc (blastUltVec_ok hg)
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
    obtain ⟨he, hg', hwf', hev'⟩ := blastMuxVec_ok hg (hwc.bd 0 (by decide)) hwt hwf_f hc
    have hm := hev' ρ _ _ het hef
    rw [hec 0 (by decide), ← bv1_beq_one] at hm
    exact ⟨he, hg', hwf', hm⟩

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
    dsimp only [compileWordRange] at hc
    rcases Option.some.inj hc with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hg, hok⟩
  | op :: rest, g, _, _, envBv, envLit, _, hg, hok, hc => by
    dsimp only [compileWordRange] at hc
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
    have h2 (j : Nat) (hj : j < w) : 2 * (base + j) < 2 ^ 32 := by
      have := hg.len_le; unfold aigerMaxM at this; omega
    have hwf_v : VecWf g w (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (base + j.val))) :=
      ⟨by simp, fun j hj => by
        rw [array_ofFn_getD_lt _ _ hj]; unfold LitWf; have := h2 j hj; aig_step_grind⟩
    have hev_v : VecEval g ρ
        (Array.ofFn fun j : Fin w => UInt32.ofNat (2 * (base + j.val))) v := fun j hj => by
      rw [array_ofFn_getD_lt _ _ hj, evalLit_atom_two_mul g ρ (by omega) (by omega) (h2 j hj),
        hρ j (by simp; omega)]
      simp [packBits, hj]
    refine envCompileOk_pushHVec hg (base + w) rest (by omega) (by omega) (fun j hj => ?_)
      (hok.push v _ hwf_v hev_v)
    rw [show base + w + j = base + (w + j) by omega, hρ (w + j) (by simp; omega)]
    simp [packBits, show ¬ (w + j < w) by omega]

private theorem readHVecLits_ok {g : Aig} {ρ : Nat → Bool}
    {envBv : Array (Σ w : Nat, BitVec w)} {envLit : Array (Σ w : Nat, LitVec w)}
    (hok : EnvCompileOk g ρ envBv envLit) (slots : Array Nat) :
    ∀ (ws : List Nat) (k : Nat),
      HVecCompileOk g ρ (readHVecBv envBv slots ws k) (readHVecLits envLit slots ws k)
  | [], _ => trivial
  | w :: ws, k =>
    ⟨lookupLitVec_ok hok w (slots.getD k 0), readHVecLits_ok hok slots ws (k + 1)⟩

private theorem flattenHVecLits_ok {g : Aig} {ρ : Nat → Bool} :
    {ws : List Nat} → {xs : BitVecs ws} → {ls : HVec LitVec ws} →
      HVecCompileOk g ρ xs ls →
      (flattenHVecLits ls).size = ws.sum ∧
      (∀ i < ws.sum, LitWf g ((flattenHVecLits ls).getD i 0)) ∧
      (∀ i : Fin ws.sum, g.evalLit ρ ((flattenHVecLits ls).getD i.val 0) = packBits xs i)
  | [], (), (), _ => ⟨rfl, fun _ h => by simp at h, fun i => Fin.elim0 i⟩
  | w :: ws, (_, _), (_, _), ⟨⟨hwf, hev⟩, htail⟩ => by
    obtain ⟨hsz, hbd, hevt⟩ := flattenHVecLits_ok htail
    refine ⟨by dsimp only [flattenHVecLits]; simp [hwf.sz, hsz, List.sum_cons],
      fun i hi => ?_, fun i => ?_⟩
    · simp only [List.sum_cons] at hi
      dsimp only [flattenHVecLits]
      rw [array_append_getD, hwf.sz]
      split
      · exact hwf.bd i (by assumption)
      · exact hbd (i - w) (by omega)
    · dsimp only [flattenHVecLits]
      rw [array_append_getD, hwf.sz]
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
    rw [(lookupLitVec_ok hok 1 badSlots[i]).2 0 (by decide), bv1_beq_one]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

/-! ## 5. Main Lowering Soundness (`compileWordToAigSeq_sound`, `compileWordToAig19_sound`) -/

private theorem compileWordCore_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {g' : Aig} {env' : Array (Σ w : Nat, LitVec w)}
    (hc : compileWordCore m = some (g', env')) :
    g'.A = In.sum + Reg.sum ∧ BlastAigWf g' ∧
    ∀ (ins : BitVecs In) (regs : BitVecs Reg),
      EnvCompileOk g' (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (m.evalEnv ins regs) env' := by
  unfold compileWordCore at hc; dsimp only at hc
  rcases hle : Nat.ble (In.sum + Reg.sum + 1) aigerMaxM with _ | _
  · simp [hle] at hc
  rw [hle] at hc; simp only [↓reduceIte] at hc
  have hle' : In.sum + Reg.sum + 1 ≤ aigerMaxM := Nat.ble_eq.mp hle
  let g0 : Aig := { A := In.sum + Reg.sum, nodes := #[] }
  have hg0 : BlastAigWf g0 := ⟨fun _ h => by simp [g0] at h,
    fun _ h => by simp [g0] at h, by simpa [g0] using hle'⟩
  have hAll (ins : BitVecs In) (regs : BitVecs Reg) :
      g0 ≤ g' ∧ BlastAigWf g' ∧
      EnvCompileOk g' (AigerSeq.aigEnv (packBits ins) (packBits regs))
        (m.evalEnv ins regs) env' := by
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
        simp [AigerSeq.aigEnv, show ¬ (1 ≤ 1 + In.sum + j ∧ 1 + In.sum + j ≤ In.sum) by omega,
          show In.sum + 1 ≤ 1 + In.sum + j ∧ 1 + In.sum + j ≤ In.sum + Reg.sum by omega,
          show 1 + In.sum + j - (In.sum + 1) = j by omega]) hIn
    exact compileWordRange_sound m.stmts.toList hg0 hReg hc
  obtain ⟨he0, hg', _⟩ := hAll (unpackBits (Bits.zero In.sum)) (unpackBits (Bits.zero Reg.sum))
  exact ⟨he0.1.symm, hg', fun ins regs => (hAll ins regs).2.2⟩

/-- Full soundness of `compileWordToAigSeq`: well-formed `AigerSeq`, exact dimensions, and
propositional equality of `SeqCircuit` semantics (`g.toSeqCircuit pc = m.toSeqCircuit pc`). -/
theorem compileWordToAigSeq_sound {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hwf : m.checkWf = true) {g : AigerSeq}
    (hc : compileWordToAigSeq m = some g) :
    g.Wf ∧ g.I = In.sum ∧ g.L = Reg.sum ∧ g.O = Out.sum ∧
    g.latchReset = m.latchReset ∧
    (∀ pc : List (Nat × Bool), g.toSeqCircuit pc = m.toSeqCircuit pc) := by
  dsimp only [compileWordToAigSeq] at hc
  rcases hcore : compileWordCore m with _ | ⟨g', env'⟩
  · rw [hcore] at hc; cases hc
  rw [hcore] at hc; dsimp only at hc; cases Option.some.inj hc
  obtain ⟨hg'A, hg', hEnv⟩ := compileWordCore_sound m hcore
  have hEnv0 := hEnv (unpackBits (Bits.zero In.sum)) (unpackBits (Bits.zero Reg.sum))
  obtain ⟨hnr_sz, hnr_bd, _⟩ := flattenHVecLits_ok (readHVecLits_ok hEnv0 m.nextRegSlots Reg 0)
  obtain ⟨hout_sz, hout_bd, _⟩ := flattenHVecLits_ok (readHVecLits_ok hEnv0 m.outSlots Out 0)
  have hwfSeq : (mkAigerSeqOfEnv m g' env').Wf := {
    m_le := by
      dsimp only [AigerSeq.M, mkAigerSeqOfEnv]
      have := hg'.len_le; unfold aigerMaxM at this; omega
    latchNext_sz := hnr_sz
    latchReset_sz := m.checkWf_latchReset_size hwf
    outs_sz := hout_sz
    ands_sz := rfl
    latchNext_bd := fun i hi => by
      dsimp only [mkAigerSeqOfEnv] at hi
      have h := litWf_toNat_le (hnr_bd i (hnr_sz ▸ hi))
      simpa [AigerSeq.M, mkAigerSeqOfEnv, hg'A, hi] using h
    outs_bd := fun j hj => by
      dsimp only [mkAigerSeqOfEnv] at hj
      have h := litWf_toNat_le (hout_bd j (hout_sz ▸ hj))
      simpa [AigerSeq.M, mkAigerSeqOfEnv, hg'A, hj] using h
    ands_wf := fun j hj => by
      obtain ⟨h1, h2⟩ := hg'A ▸ hg'.wf j hj
      exact ⟨h1, h2, hg'.sorted j hj⟩
  }
  refine ⟨hwfSeq, rfl, rfl, rfl, rfl, fun pc => ?_⟩
  have hToAig : ({ A := In.sum + Reg.sum, nodes := g'.nodes } : Aig) = g' := by
    cases g'; cases hg'A; rfl
  dsimp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, mkAigerSeqOfEnv, latchResetsMatch]
  congr 1 <;> funext inp st k
  · simpa [AigerSeq.evalLit, AigerSeq.toAig, hToAig, packBits_unpackBits, WordModule.step] using
      (flattenHVecLits_ok (readHVecLits_ok (hEnv (unpackBits inp) (unpackBits st))
        m.nextRegSlots Reg 0)).2.2 k
  · simpa [AigerSeq.evalLit, AigerSeq.toAig, hToAig, packBits_unpackBits, WordModule.step] using
      (flattenHVecLits_ok (readHVecLits_ok (hEnv (unpackBits inp) (unpackBits st))
        m.outSlots Out 0)).2.2 k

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
  cases g; dsimp only at hI hL hO; subst hI hL hO
  simp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit, SeqCircuit.mk.injEq,
    true_and, heq_eq_eq] at heq
  rcases heq with ⟨_, hNext, hOutF, _⟩
  simp only [Bits.cast_rfl]
  exact ⟨by simpa [unpackBits_packBits] using
              congrFun (congrFun hNext (packBits ins)) (packBits regs),
         by simpa [unpackBits_packBits] using
              congrFun (congrFun hOutF (packBits ins)) (packBits regs)⟩

/-- The `.base` of `compileWordToAig19 m` agrees identically with `compileWordToAigSeq m`. -/
theorem compileWordToAig19_base {In Reg Out : List Nat}
    (m : WordModule In Reg Out) {h : Aiger19}
    (hc : compileWordToAig19 m = some h) :
    compileWordToAigSeq m = some h.base := by
  dsimp only [compileWordToAig19] at hc; dsimp only [compileWordToAigSeq]
  rcases hcore : compileWordCore m with _ | ⟨g', env'⟩
  · rw [hcore] at hc; cases hc
  rw [hcore] at hc; dsimp only at hc; cases Option.some.inj hc; rfl

/-- When `m.badSlots = #[]`, `compileWordToAig19 m` equals
`(compileWordToAigSeq m).map Aiger19.ofSeq`. -/
theorem compileWordToAig19_of_badSlots_empty {In Reg Out : List Nat}
    (m : WordModule In Reg Out) (hb : m.badSlots = #[]) :
    compileWordToAig19 m = (compileWordToAigSeq m).map Aiger19.ofSeq := by
  dsimp only [compileWordToAig19, compileWordToAigSeq]
  rcases compileWordCore m with _ | ⟨g', env'⟩
  · rfl
  · dsimp only [Option.map, Aiger19.ofSeq]
    simp [hb, readBadLits]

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
            dsimp only [compileWordToAig19] at hc
            rcases h1 : compileWordCore m with _ | ⟨_, _⟩
            · rw [h1] at hc; cases hc
            rw [h1] at hc; dsimp only at hc; cases Option.some.inj hc
            simpa [readBadLits] using hp)) =
          m.evalBad ins regs prop) := by
  have hbase := compileWordToAig19_base m hc
  dsimp only [compileWordToAig19] at hc
  rcases hcore : compileWordCore m with _ | ⟨g', env'⟩
  · rw [hcore] at hc; cases hc
  rw [hcore] at hc; dsimp only at hc; cases Option.some.inj hc
  obtain ⟨hwfG, _, _, _, _, hcirc⟩ := compileWordToAigSeq_sound m hwf hbase
  obtain ⟨hI', hL', hO', heval⟩ := compileWordToAigSeq_eval_eq m hwf hbase
  rw [Subsingleton.elim hI' rfl, Subsingleton.elim hL' rfl, Subsingleton.elim hO' rfl] at heval
  obtain ⟨hg'A, _, hEnv⟩ := compileWordCore_sound m hcore
  obtain ⟨hbad_sz, hbad_wf, _⟩ := readBadLits_ok
    (hEnv (unpackBits (Bits.zero In.sum)) (unpackBits (Bits.zero Reg.sum))) m.badSlots
  have hwf19 : ({
      base := mkAigerSeqOfEnv m g' env', bad := readBadLits env' m.badSlots,
      cons := #[], justice := #[], fair := #[],
      nFields := if (readBadLits env' m.badSlots).size == 0 then 5 else 6 } : Aiger19).Wf := {
    base_wf := hwfG
    bad_bd := fun i hi => by
      simpa [AigerSeq.M, mkAigerSeqOfEnv, hg'A] using litWf_toNat_le (hbad_wf i hi)
    cons_bd := fun _ hi => by simp at hi
    justice_bd := fun _ hi => by simp at hi
    fair_bd := fun _ hi => by simp at hi
  }
  have hToAig : ({ A := In.sum + Reg.sum, nodes := g'.nodes } : Aig) = g' := by
    cases g'; cases hg'A; rfl
  refine ⟨hwf19, rfl, hbad_sz, rfl, rfl, rfl, hcirc, fun ins regs => heval ins regs,
    fun prop hp ins regs => ?_⟩
  simpa [AigerSeq.evalLit, AigerSeq.toAig, mkAigerSeqOfEnv, hToAig, Bits.cast_rfl,
    WordModule.evalBad] using (readBadLits_ok (hEnv ins regs) m.badSlots).2.2 prop hp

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
