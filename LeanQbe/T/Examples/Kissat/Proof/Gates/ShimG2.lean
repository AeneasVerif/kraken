/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Gates.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Gates.ShimG1
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Spec.Gates
public import LeanQbe.T.Examples.Kissat.Src.Gates
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Gates.WpHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Gates
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge & Refinement Adapters for `Gates` G2 (`Proof.Gates.ShimG2`)

Bridges the `5` Gates-G2 (`M8`) legacy `FullMem` / `FullDenseInvW` contracts in
`Proof.Gates.Spec` to the canonical minimal-footprint FrameCalc proofs in `Proofs.Gates.*`
via `LegacyBridge` and `Proof.Gates.WpHelpers` using `FullDenseInvW` directly (never rebuilding
witness invariants in shims).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Gates.ShimG2

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Gates
open LeanQbe.T.Examples.Kissat.Proofs.Gates
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Gates
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Legacy-to-Canonical Projection Helpers -/

private theorem hole_with_scr (c : FullCfg) (s : FullState) (as : List ArrayField)
    (hmem : ArrayField.scratch_buf ∈ as) (scr' : List (BitVec 32)) :
    hole c { s with scratch := { s.scratch with scratch_buf := scr' } } as = hole c s as :=
  hole_congr fun a ha => by
    cases a <;> first | exact absurd hmem ha | rfl

private theorem gateClauseOk_of_legacy {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} {cr : BitVec 32}
    (hlen : s.LengthsOk c) (ha : FullArenaClausesInv c F_cur s.core)
    (href : cr.toNat ∈ fullArenaClauseRefs s) (hng : fullArenaClauseGarb s cr.toNat = false) :
    GateClauseOk s.core.arena s.core.cur_vars cr.toNat := by
  have hwf := ha.refs_wf cr.toNat href
  have hal_le := hlen.core_ok.arena_len_le
  have har_len := hlen.core_ok.arena_len_arr
  have hsz_bd : cr.toNat + 3 + (s.core.arena[cr.toNat + 2]?.getD 0#32).toNat ≤
      s.core.arena.length := by
    have h1 := hwf.2.2.1; have h2 := hwf.2.2.2.1
    change cr.toNat + 3 + fullArenaClauseSizeCore s.core cr.toNat ≤ s.core.arena.length
    omega
  refine ⟨hsz_bd, fun i hi => ?_⟩
  have hmem : (s.core.arena[cr.toNat + 3 + i]?.getD 0#32).toNat ∈
      fullArenaClauseLitsCore s.core cr.toNat := by
    have hsz_bd' : cr.toNat + 3 + fullArenaClauseSizeCore s.core cr.toNat ≤
        s.core.arena.length := hsz_bd
    rw [mem_fullArenaClauseLitsCore_iff hsz_bd']
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact ha.lits_lt cr.toNat href hng _ hmem

private theorem gateEntryOk_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {lit : Nat} {w : BitVec 32}
    (hdw : FullDenseInvW c F0 F_cur s) (he : FullBveEntryOkW F_cur s lit w) :
    GateEntryOk s.core.arena s.core.cur_vars w := by
  unfold GateEntryOk
  unfold FullBveEntryOkW at he
  by_cases hb : (w &&& 0x80000000#32) ≠ 0#32
  · rw [ite_eq_left hb] at he ⊢; exact he.1
  · rw [ite_eq_right hb] at he ⊢
    exact gateClauseOk_of_legacy hdw.1 hdw.2.1.arena he.1 he.2

private theorem hdr_arena (c : FullCfg) (s : FullState) :
    (toFullHdr c s).arena = c.pArena := rfl
private theorem hdr_values (c : FullCfg) (s : FullState) :
    (toFullHdr c s).values = c.pVals := rfl
private theorem hdr_litMark (c : FullCfg) (s : FullState) :
    (toFullHdr c s).lit_mark = c.pLitMark := rfl
private theorem hdr_scratchBuf (c : FullCfg) (s : FullState) :
    (toFullHdr c s).scratch_buf = c.pScratchBuf := rfl

private theorem toFullHdr_with_scr (c : FullCfg) (s : FullState) (scr' : List (BitVec 32)) :
    toFullHdr c { s with scratch := { s.scratch with scratch_buf := scr' } } = toFullHdr c s := rfl

private theorem bv32_even_xor1 (v : BitVec 32) (hv : v.toNat < 2 ^ 29) :
    ((v <<< (1 : Nat)) ^^^ 1#32).toNat = 2 * v.toNat + 1 := by
  have he : ((v <<< (1 : Nat)) ^^^ 1#32) = ((v <<< (1 : Nat)) ||| 1#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    cases k with
    | zero => simp
    | succ k' => simp
  rw [he]
  exact (pl_nl_eq v hv).2

private theorem bv32_odd_xor1 (v : BitVec 32) (hv : v.toNat < 2 ^ 29) :
    (((v <<< (1 : Nat)) ||| 1#32) ^^^ 1#32).toNat = 2 * v.toNat := by
  have he : (((v <<< (1 : Nat)) ||| 1#32) ^^^ 1#32) = (v <<< (1 : Nat)) := by
    apply BitVec.eq_of_getLsbD_eq; intro k
    cases k with
    | zero => simp
    | succ k' => simp
  rw [he]
  exact (pl_nl_eq v hv).1

private theorem scrFrame_to_legacy {c : FullCfg} {scr scr' : List (BitVec 32)} {lo hi : Nat}
    (hscr : scr.length = c.scratch_cap) (hf : ScrFrame scr scr' lo hi) :
    scr'.length = c.scratch_cap ∧
    ∀ i < c.scratch_cap, (i < lo ∨ hi ≤ i) → scr'[i]? = scr[i]? :=
  ⟨hf.1.trans hscr, fun i hi_lt hor => hf.2 i (hscr.symm ▸ hi_lt) hor⟩

/-! ## 2. Row Refinement Theorems (`Spec.Le`, All `5` G2 Functions) -/

public theorem findEquivalenceGate_legacy_le :
    m8BveFindEquivSpec.Le findEquivalenceGateSpec := by
  rintro ⟨hp, np, nn, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hdw, hsc, hnp, hnn, hp_ok, hn_ok, hm, hQ⟩
  have hcv := hdw.1.core_ok.cur_vars_le
  have hvl := hdw.1.core_ok.vals_len
  have hll := hdw.1.core_ok.lit_mark_len
  have hsl := hdw.1.scratch_ok.scratch_buf_len
  legacy_open [.vals, .lit_mark, .scratch_buf] at hm
  refine ⟨toFullHdr c s, s.core.vals, s.core.lit_mark, s.scratch.scratch_buf, s.core.cur_vars,
    hole c s [.vals, .lit_mark, .scratch_buf] ⋆ R, by omega, by omega,
    fun x hx => hdw.2.2.1.2 x (by omega), hsl.symm ▸ hsc, hnp, hnn, hp_ok, hn_ok,
    by simpa only [sep_assoc, hdr_values, hdr_litMark, hdr_scratchBuf] using hm, ?_⟩
  intro ok lm' scr' m' hlm' hclr' hf' hm'
  have ⟨hsc', hout'⟩ := scrFrame_to_legacy hsl hf'
  have hdw' := fullDenseInvW_lm_scr hdw (hlm'.trans hll)
    (fun l hl => hclr' l (by omega)) hsc'
  refine hQ ok lm' scr' m' hdw' hsc' hout' ?_
  let s' : FullState :=
    { s with core := { s.core with lit_mark := lm' }
             scratch := { s.scratch with scratch_buf := scr' } }
  legacy_close [.vals, .lit_mark, .scratch_buf] (s := s') at hm'

public theorem findAndGate_legacy_le :
    m8BveFindAndSpec.Le findAndGateSpec := by
  rintro ⟨hp, lit, lit_n, opp_n, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, hsc, hln, hon, hp_ok, hn_ok, hm, hQ⟩
  have hcv := hdw.1.core_ok.cur_vars_le
  have hvl := hdw.1.core_ok.vals_len
  have hll := hdw.1.core_ok.lit_mark_len
  have hsl := hdw.1.scratch_ok.scratch_buf_len
  legacy_open [.arena, .vals, .lit_mark, .scratch_buf] at hm
  refine ⟨toFullHdr c s, s.core.arena, s.scratch.scratch_buf, s.core.vals, s.core.lit_mark,
    s.core.cur_vars, hole c s [.arena, .vals, .lit_mark, .scratch_buf] ⋆ R,
    by omega, by omega, fun x hx => hdw.2.2.1.2 x (by omega), hsl.symm ▸ hsc, hln, hon,
    fun i hi => gateEntryOk_of_legacy hdw (hp_ok i hi),
    fun j hj => gateEntryOk_of_legacy hdw (hn_ok j hj),
    by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_litMark, hdr_scratchBuf] using hm, ?_⟩
  intro ok lm' scr' m' hlm' hclr' hf' hm'
  have ⟨hsc', hout'⟩ := scrFrame_to_legacy hsl hf'
  have hdw' := fullDenseInvW_lm_scr hdw (hlm'.trans hll)
    (fun l hl => hclr' l (by omega)) hsc'
  refine hQ ok lm' scr' m' hdw' hsc' hout' ?_
  let s' : FullState :=
    { s with core := { s.core with lit_mark := lm' }
             scratch := { s.scratch with scratch_buf := scr' } }
  legacy_close [.arena, .vals, .lit_mark, .scratch_buf] (s := s') at hm'

public theorem matchTernaryClause_legacy_le :
    m8BveMatchTernSpec.Le matchTernaryClauseSpec := by
  rintro ⟨hp, opp_lit, _x, _y, opp_off, opp_n, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, hsc, hoff, hon, hn_ok, hm, hQ⟩
  have hcv := hdw.1.core_ok.cur_vars_le
  have hvl := hdw.1.core_ok.vals_len
  have hsl := hdw.1.scratch_ok.scratch_buf_len
  legacy_open [.arena, .vals, .scratch_buf] at hm
  refine ⟨toFullHdr c s, s.core.arena, s.scratch.scratch_buf, s.core.vals, s.core.cur_vars,
    hole c s [.arena, .vals, .scratch_buf] ⋆ R, by omega, hsl.symm ▸ hsc, hoff, hon,
    fun j hj => gateEntryOk_of_legacy hdw (hn_ok j hj),
    by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm, ?_⟩
  intro r scr' m' hf' hrb hm'
  have ⟨hsc', hout'⟩ := scrFrame_to_legacy hsl hf'
  refine hQ r scr' m' hsc' hout' hrb ?_
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  legacy_close [.arena, .vals, .scratch_buf] (s := s') at hm'

public theorem findIteGateSide_legacy_le :
    m8BveFindIteSideSpec.Le findIteGateSideSpec := by
  rintro ⟨hp, v, np, nn, _neg, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, hsc, hv, hnp, hnn, hp_ok, hn_ok, hm, hQ⟩
  have hcv := hdw.1.core_ok.cur_vars_le
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hvl := hdw.1.core_ok.vals_len
  have hsl := hdw.1.scratch_ok.scratch_buf_len
  legacy_open [.arena, .vals, .scratch_buf] at hm
  refine ⟨toFullHdr c s, s.core.arena, s.scratch.scratch_buf, s.core.vals, s.core.cur_vars,
    hole c s [.arena, .vals, .scratch_buf] ⋆ R, by omega, by omega, hv, hsl.symm ▸ hsc, hnp, hnn,
    fun i hi => gateEntryOk_of_legacy hdw (hp_ok i hi),
    fun j hj => gateEntryOk_of_legacy hdw (hn_ok j hj),
    by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm, ?_⟩
  intro ok scr' m' hf' hm'
  have ⟨hsc', hout'⟩ := scrFrame_to_legacy hsl hf'
  refine hQ ok scr' m' hsc' hout' ?_
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  legacy_close [.arena, .vals, .scratch_buf] (s := s') at hm'

public theorem findIfThenElseGate_legacy_le :
    m8BveFindIteSpec.Le findIfThenElseGateSpec := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, hsc, hv, hnp, hnn, hp_ok, hn_ok, hm, hQ⟩
  have hcv := hdw.1.core_ok.cur_vars_le
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hvl := hdw.1.core_ok.vals_len
  have hsl := hdw.1.scratch_ok.scratch_buf_len
  legacy_open [.arena, .vals, .scratch_buf] at hm
  refine ⟨toFullHdr c s, s.core.arena, s.scratch.scratch_buf, s.core.vals, s.core.cur_vars,
    hole c s [.arena, .vals, .scratch_buf] ⋆ R, by omega, by omega, hv, hsl.symm ▸ hsc, hnp, hnn,
    fun i hi => gateEntryOk_of_legacy hdw (hp_ok i hi),
    fun j hj => gateEntryOk_of_legacy hdw (hn_ok j hj),
    by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm, ?_⟩
  intro ok scr' m' hf' hm'
  have ⟨hsc', hout'⟩ := scrFrame_to_legacy hsl hf'
  refine hQ ok scr' m' hsc' hout' ?_
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  legacy_close [.arena, .vals, .scratch_buf] (s := s') at hm'

public theorem g2_specRowsLe :
    SpecRowsLe (Proof.Gates.specs.drop 8) (Spec.Gates.specs.drop 8) :=
  .cons (.of_same findEquivalenceGate_legacy_le) <|
  .cons (.of_same findAndGate_legacy_le) <|
  .cons (.of_same matchTernaryClause_legacy_le) <|
  .cons (.of_same findIteGateSide_legacy_le) <|
  .cons (.of_same findIfThenElseGate_legacy_le) .nil

private theorem specRowsLe_append {xs ys xs' ys' : List SpecEntry}
    (hx : SpecRowsLe xs xs') (hy : SpecRowsLe ys ys') :
    SpecRowsLe (xs ++ ys) (xs' ++ ys') := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => exact .cons h ih

public theorem gates_specRowsLe : SpecRowsLe Proof.Gates.specs Spec.Gates.specs := by
  rw [← List.take_append_drop 8 Proof.Gates.specs, ← List.take_append_drop 8 Spec.Gates.specs]
  exact specRowsLe_append ShimG1.g1_specRowsLe g2_specRowsLe

/-! ## 3. Legacy `SpecEntry.Impl` Adapters for `Proof.Gates.Cert` -/

private theorem close_scr_mem (c : FullCfg) (s : FullState) (R : Mem 64 → Prop)
    (scr' : List (BitVec 32)) (m' : Mem 64)
    (hm' : (Eq ((toFullHdr c s).At c.hdr) ⋆ array (t := i32) (toFullHdr c s).arena s.core.arena ⋆
      array (t := i8) (toFullHdr c s).values s.core.vals ⋆
      array (t := i32) (toFullHdr c s).scratch_buf scr' ⋆
      (hole c s [.arena, .vals, .scratch_buf] ⋆ R)) m') :
    (FullMem c { s with scratch := { s.scratch with scratch_buf := scr' } } ⋆ R) m' := by
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  legacy_close [.arena, .vals, .scratch_buf] (s := s') at hm'

public theorem g2_equiv_impl (Γ : Env) :
    ∀ a m Q X, m8BveFindEquivSpec a m Q X →
      Func.wp Γ Src.Gates.kissat_find_equivalence_gate_body a m Q X :=
  fun a m Q X h =>
    kissat_find_equivalence_gate_wp Γ a m Q X (findEquivalenceGate_legacy_le a m Q X h)

public theorem g2_and_impl (Γ : Env) :
    ∀ a m Q X, m8BveFindAndSpec a m Q X →
      Func.wp Γ Src.Gates.kissat_find_and_gate_body a m Q X :=
  fun a m Q X h =>
    kissat_find_and_gate_wp Γ a m Q X (findAndGate_legacy_le a m Q X h)

public theorem g2_matchTern_impl (Γ : Env) :
    ∀ a m Q X, m8BveMatchTernSpec a m Q X →
      Func.wp Γ Src.Gates.kissat_match_ternary_clause_body a m Q X :=
  fun a m Q X h =>
    kissat_match_ternary_clause_wp Γ a m Q X (matchTernaryClause_legacy_le a m Q X h)

public theorem g2_iteSide_impl (Γ : Env)
    (hGetTern : Γ.Has "kissat_get_ternary_clause" fullBveGetTernM7Spec)
    (hMatchTern : Γ.Has "kissat_match_ternary_clause" m8BveMatchTernSpec) :
    ∀ a m Q X, m8BveFindIteSideSpec a m Q X →
      Func.wp Γ Src.Gates.kissat_find_ite_gate_side_body a m Q X := by
  rintro ⟨hp, v, np, nn, neg, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, hsc, hv, hnp, hnn, hp_ok, hn_ok, hm, hQ⟩
  have hcv := hdw.1.core_ok.cur_vars_le
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hsl := hdw.1.scratch_ok.scratch_buf_len
  have ⟨hpl_val, hnl_val⟩ := pl_nl_eq v (by omega)
  legacy_open [.arena, .vals, .scratch_buf] at hm
  refine kissat_find_ite_gate_side_wp_framed Γ c.hdr v np nn neg m Q X
    (toFullHdr c s) s.core.arena s.core.vals s.scratch.scratch_buf
    (hole c s [.arena, .vals, .scratch_buf] ⋆ R) (by omega) hnp hnn
    (by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm) ?_ ?_ ?_
  · intro v_lit cr out_off scr_c m_c Qc Xc _ ⟨i, hi, hcr_eq⟩ hnb hout hf hm_c hQc
    let s_c : FullState := { s with scratch := { s.scratch with scratch_buf := scr_c } }
    have hdw_c := fullDenseInvW_scr hdw (hf.1.trans hsl)
    have hcl_ent : cr.toNat ∈ fullArenaClauseRefs s_c ∧
        fullArenaClauseGarb s_c cr.toNat = false := by
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hi hcr_eq
        have he := hp_ok i hi; rw [hcr_eq] at he; unfold FullBveEntryOkW at he
        rw [ite_eq_right (fun h => h hnb)] at he; exact he
      · simp only [↓reduceIte] at hi hcr_eq
        have he := hn_ok i hi; rw [hcr_eq] at he; unfold FullBveEntryOkW at he
        rw [ite_eq_right (fun h => h hnb)] at he; exact he
    refine hGetTern (c.hdr, v_lit, cr, out_off, ()) m_c Qc Xc
      ⟨c, F0, F_cur, s_c, R, rfl, hdw_c, hcl_ent.1, hcl_ent.2,
        by rcases hout with rfl | rfl <;> (simp; omega), close_scr_mem c s R scr_c m_c hm_c, ?_⟩
    intro ok scr' m'; dsimp only; intro hsc' hout' hm'
    legacy_open [.arena, .vals, .scratch_buf] at hm'
    have hhole : hole c { s_c with scratch := { s_c.scratch with scratch_buf := scr' } }
        [.arena, .vals, .scratch_buf] = hole c s [.arena, .vals, .scratch_buf] :=
      (hole_with_scr c s_c _ (by decide) scr').trans (hole_with_scr c s _ (by decide) scr_c)
    rw [hhole, toFullHdr_with_scr, toFullHdr_with_scr] at hm'
    exact hQc ok scr' m' ⟨hsc'.trans (hf.1.trans hsl).symm,
      fun idx hidx hor => hout' idx (by rw [← hsl, ← hf.1]; exact hidx) hor⟩
      (by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm')
  · intro opp_lit x y scr_c m_c Qc Xc hopp hf hm_c hQc
    let s_c : FullState := { s with scratch := { s.scratch with scratch_buf := scr_c } }
    have hdw_c := fullDenseInvW_scr hdw (hf.1.trans hsl)
    have hoo_bd : (if neg then 0#32 else 2001#32).toNat + (if neg then np else nn).toNat ≤
        4002 := by
      cases neg <;> simp <;> omega
    have hon_le : (if neg then np else nn).toNat ≤ 2001 := by cases neg <;> simp <;> omega
    have hopp_ok : ∀ j < (if neg then np else nn).toNat,
        FullBveEntryOkW F_cur s_c opp_lit.toNat
          (s_c.scratch.scratch_buf[(if neg then 0#32 else 2001#32).toNat + j]?.getD 0#32) := by
      intro j hj
      have hsc_j : s_c.scratch.scratch_buf[(if neg then 0#32 else 2001#32).toNat + j]? =
          s.scratch.scratch_buf[(if neg then 0#32 else 2001#32).toNat + j]? :=
        hf.2 _ (by omega) (Or.inl (by omega))
      rw [hsc_j]
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat] at hj hopp ⊢
        have hopp_nat : opp_lit.toNat = 2 * v.toNat + 1 := by
          rw [hopp, BitVec.or_zero]; exact bv32_even_xor1 v (by omega)
        rw [hopp_nat]; exact hn_ok j hj
      · simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at hj hopp ⊢
        have hopp_nat : opp_lit.toNat = 2 * v.toNat := by
          rw [hopp]; exact bv32_odd_xor1 v (by omega)
        rw [hopp_nat]; exact hp_ok j hj
    refine hMatchTern (c.hdr, opp_lit, x, y, if neg then 0#32 else 2001#32,
        if neg then np else nn, ()) m_c Qc Xc
      ⟨c, F0, F_cur, s_c, R, rfl, hdw_c, hsc, hoo_bd, hon_le, hopp_ok,
        close_scr_mem c s R scr_c m_c hm_c, ?_⟩
    intro r scr' m'; dsimp only; intro hsc' hout' hrb hm'
    legacy_open [.arena, .vals, .scratch_buf] at hm'
    have hhole : hole c { s_c with scratch := { s_c.scratch with scratch_buf := scr' } }
        [.arena, .vals, .scratch_buf] = hole c s [.arena, .vals, .scratch_buf] :=
      (hole_with_scr c s_c _ (by decide) scr').trans (hole_with_scr c s _ (by decide) scr_c)
    rw [hhole, toFullHdr_with_scr, toFullHdr_with_scr] at hm'
    exact hQc r scr' m' ⟨hsc'.trans (hf.1.trans hsl).symm,
      fun idx hidx hor => hout' idx (by rw [← hsl, ← hf.1]; exact hidx) hor⟩ hrb
      (by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm')
  · intro ok scr' m' hf' hm'
    have ⟨hsc', hout'⟩ := scrFrame_to_legacy hsl hf'
    exact hQ ok scr' m' hsc' hout' (close_scr_mem c s R scr' m' hm')

public theorem g2_ite_impl (Γ : Env)
    (hSide : Γ.Has "kissat_find_ite_gate_side" m8BveFindIteSideSpec) :
    ∀ a m Q X, m8BveFindIteSpec a m Q X →
      Func.wp Γ Src.Gates.kissat_find_if_then_else_gate_body a m Q X := by
  rintro ⟨hp, v, np, nn, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hdw, hsc, hv, hnp, hnn, hp_ok, hn_ok, hm, hQ⟩
  have hsl := hdw.1.scratch_ok.scratch_buf_len
  legacy_open [.arena, .vals, .scratch_buf] at hm
  refine kissat_find_if_then_else_gate_wp_framed Γ c.hdr v np nn m Q X
    (toFullHdr c s) s.core.arena s.core.vals s.scratch.scratch_buf
    (hole c s [.arena, .vals, .scratch_buf] ⋆ R)
    (by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm) ?_ ?_
  · intro neg scr_c m_c Qc Xc hf hm_c hQc
    let s_c : FullState := { s with scratch := { s.scratch with scratch_buf := scr_c } }
    have hdw_c := fullDenseInvW_scr hdw (hf.1.trans hsl)
    refine hSide (c.hdr, v, np, nn, neg, ()) m_c Qc Xc
      ⟨c, F0, F_cur, s_c, R, rfl, hdw_c, hsc, hv, hnp, hnn,
        fun i hi => by
          dsimp only [s_c]; rw [hf.2 i (by omega) (Or.inl (by omega))]; exact hp_ok i hi,
        fun j hj => by
          dsimp only [s_c]; rw [hf.2 (2001 + j) (by omega) (Or.inl (by omega))]; exact hn_ok j hj,
        close_scr_mem c s R scr_c m_c hm_c, ?_⟩
    intro ok scr' m'; dsimp only; intro hsc' hout' hm'
    legacy_open [.arena, .vals, .scratch_buf] at hm'
    have hhole : hole c { s_c with scratch := { s_c.scratch with scratch_buf := scr' } }
        [.arena, .vals, .scratch_buf] = hole c s [.arena, .vals, .scratch_buf] :=
      (hole_with_scr c s_c _ (by decide) scr').trans (hole_with_scr c s _ (by decide) scr_c)
    rw [hhole, toFullHdr_with_scr, toFullHdr_with_scr] at hm'
    exact hQc ok scr' m' ⟨hsc'.trans (hf.1.trans hsl).symm,
      fun idx hidx hor => hout' idx (by rw [← hsl, ← hf.1]; exact hidx) hor⟩
      (by simpa only [sep_assoc, hdr_arena, hdr_values, hdr_scratchBuf] using hm')
  · intro ok scr' m' hf' hm'
    have ⟨hsc', hout'⟩ := scrFrame_to_legacy hsl hf'
    exact hQ ok scr' m' hsc' hout' (close_scr_mem c s R scr' m' hm')

end LeanQbe.T.Examples.Kissat.Proof.Gates.ShimG2
