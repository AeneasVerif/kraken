/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# Clause Hash-Table & Watch-Scan Helpers (`Proofs.Congruence.HckHelpers`)

Modular helper definitions, CAS-network lemmas, and loop WP lemmas for
`kissat_congruence_has_clause_k`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. Separation-Logic Memory Footprints -/

public abbrev HckMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (lm : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i8) h.values vs.values ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R

fc_unfold HckMem

public abbrev HckHtMem (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R

fc_unfold HckHtMem

private abbrev HckClMem (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆ R

fc_unfold HckClMem

private abbrev HckWsMem (h : FullHdr) (vs : ArrVals) (lm : List (BitVec 8))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.tmp_lits vs.tmp_lits ⋆ array (t := i8) h.lit_mark lm ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
    array (t := i8) h.values vs.values ⋆ R

fc_unfold HckWsMem

public theorem hckMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs ⋆ R) m) :
    HckMem hp h vs vs.lit_mark R m := by
  simpa only [HckMem, congHasClauseKArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp,
    sep_assoc] using hm

public theorem hckMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : HckMem hp h vs lm R m) :
    (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs (vs.set .lit_mark lm) ⋆ R) m := by
  have harr : ArrSet h congHasClauseKArrs (vs.set .lit_mark lm) =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        (array (t := i8) h.lit_mark lm ⋆
        (array (t := i32) h.watch_vec vs.watch_vec ⋆
        (array (t := i32) h.watch_stk vs.watch_stk ⋆
        (array (t := i32) h.arena vs.arena ⋆
        (array (t := i8) h.values vs.values ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf)))))) := by
    simp only [congHasClauseKArrs, ArrSet, ArrSet.sepL, List.map, arrset_simp, sep_emp]
  rw [harr]
  simpa only [HckMem, sep_assoc] using hm

/-! ## 2. Pure Arena, Binary Subsumption & CAS Helpers -/

private theorem hck_arena_entails_false_step {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    (har : ArenaClausesInv F_cur cv alen ar)
    (hvf : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    {cr sz : BitVec 32} (hcr : cr.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr.toNat = false) (hsz_nat : sz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + sz.toNat ≤ ar.length) {unass : List Nat}
    (hcov : ∀ q < sz.toNat,
      let cl := (ar[cr.toNat + 3 + q]?.getD 0#32).toNat
      vals[cl]?.getD 0#8 = 0xFF#8 ∨ cl ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hsat := (clauseEvalVal_iff α _).mpr
    ((CNF.entails_clause_def.mp (har.entails cr.toNat hcr hng)) α hα)
  rw [clauseEvalVal, List.any_eq_true] at hsat
  obtain ⟨l, hl_mem, hl_t⟩ := hsat
  have hl_lt : l < 2 * cv := har.lits_lt cr.toNat hcr hng l hl_mem
  unfold arenaClauseLits at hl_mem
  rw [← hsz_nat, List.mem_map] at hl_mem
  obtain ⟨bv, hbv_mem, rfl⟩ := hl_mem
  have htake_len : ((ar.drop (cr.toNat + 3)).take sz.toNat).length = sz.toNat := by
    simp [List.length_take, List.length_drop]; omega
  obtain ⟨q, hq, hbq⟩ := List.getElem_of_mem hbv_mem
  rw [htake_len] at hq
  rw [List.getElem_take, List.getElem_drop] at hbq
  have hcl_eq : ar[cr.toNat + 3 + q]?.getD 0#32 = bv := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hbq]
  rcases hcov q hq with hff | hin
  · exfalso
    rw [hcl_eq] at hff
    have hfn := hvf bv.toNat hl_lt hff
    rw [show bv.toNat ^^^ 1 = litNeg bv.toNat from rfl] at hfn
    have hf := cg_entails_neg_eval_false hfn hα
    rw [hl_t] at hf; cases hf
  · rw [hcl_eq] at hin; exact ⟨bv.toNat, hin, hl_t⟩

private theorem hck_bin_subsumes_false_unass {F_cur : List (List Nat)} {cv : Nat}
    {vals : List (BitVec 8)}
    (hvf : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    {a b : Nat} {unass : List Nat} (hb_lt : b < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a, b]))
    (ha_in : a ∈ unass) (hb_cov : vals[b]?.getD 0#8 = 0xFF#8 ∨ b ∈ unass) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause unass) := by
  refine cg_entails_of_eval_mem fun α hα => ?_
  have hs := (clauseEvalVal_iff α _).mpr ((CNF.entails_clause_def.mp hent) α hα)
  rw [clauseEvalVal] at hs
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hs
  rcases hs with ha_t | hb_t
  · exact ⟨a, ha_in, ha_t⟩
  · rcases hb_cov with hff | hb_in
    · exfalso
      have hfn := hvf b hb_lt hff
      rw [show b ^^^ 1 = litNeg b from rfl] at hfn
      have hf := cg_entails_neg_eval_false hfn hα
      rw [hb_t] at hf; cases hf
    · exact ⟨b, hb_in, hb_t⟩

private theorem hck_match_arena_false_entails {max_vars : Nat} {F_cur : List (List Nat)}
    {cv alen : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {tmp : List (BitVec 32)} (har : ArenaClausesInv F_cur cv alen ar)
    (hvf : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    {k : BitVec 32} (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    {s0 s1 s2 s3 s4 : BitVec 32}
    (hs_mem : ∀ z, (z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ∨ z = s4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass tmp k.toNat)
    {cr csz c0 c1 c2 c3 c4 : BitVec 32}
    (hcr : cr.toNat ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr.toNat = false)
    (hsz_nat : csz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hcov : ∀ q < csz.toNat,
      let cl := (ar[cr.toNat + 3 + q]?.getD 0#32).toNat
      vals[cl]?.getD 0#8 = 0xFF#8 ∨
        (∃ r < k.toNat, cl = ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat))
    (hc_bd : ∀ r < k.toNat, ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv)
    {c0' c1' c2' c3' c4' : BitVec 32}
    (hc_perm : ∀ z, (z = c0' ∨ z = c1' ∨ z = c2' ∨ z = c3' ∨ z = c4') ↔
      (z = c0 ∨ z = c1 ∨ z = c2 ∨ z = c3 ∨ z = c4))
    (hc3_max : k.toNat = 3 → c3' = 0xFFFFFFFF#32 ∧ c4' = 0xFFFFFFFF#32)
    (hc4_max : k.toNat = 4 → c4' = 0xFFFFFFFF#32)
    (heq0 : c0' = s0) (heq1 : c1' = s1) (heq2 : c2' = s2)
    (heq3 : 4 ≤ k.toNat → c3' = s3) (heq4 : 5 ≤ k.toNat → c4' = s4)
    (hmaxv : max_vars < 2 * dimacsBound) (_hcv_le : cv ≤ max_vars) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass tmp k.toNat)) := by
  refine hck_arena_entails_false_step har hvf hcr hng hsz_nat hbd fun q hq => ?_
  rcases hcov q hq with hff | ⟨r, hr, hcl⟩
  · exact Or.inl hff
  · right
    let cr_bv := [c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32
    have hcr_lt : cr_bv.toNat < 2 * cv := hc_bd r hr
    have hcr_ne : cr_bv ≠ 0xFFFFFFFF#32 := by
      intro h; rw [h] at hcr_lt; unfold dimacsBound at hmaxv
      have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
    have hmem_pre : cr_bv = c0 ∨ cr_bv = c1 ∨ cr_bv = c2 ∨ cr_bv = c3 ∨ cr_bv = c4 := by
      dsimp only [cr_bv]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
        simp
    have hmem_post := (hc_perm cr_bv).mpr hmem_pre
    have hs_or : cr_bv = s0 ∨ cr_bv = s1 ∨ cr_bv = s2 ∨ cr_bv = s3 ∨ cr_bv = s4 := by
      rcases hmem_post with h | h | h | h | h
      · exact Or.inl (h.trans heq0)
      · exact Or.inr (Or.inl (h.trans heq1))
      · exact Or.inr (Or.inr (Or.inl (h.trans heq2)))
      · by_cases hk4 : 4 ≤ k.toNat
        · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans (heq3 hk4)))))
        · exfalso; have hk3' : k.toNat = 3 := by omega
          exact hcr_ne (h.trans (hc3_max hk3').1)
      · by_cases hk5' : 5 ≤ k.toNat
        · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (heq4 hk5')))))
        · rcases (by omega : k.toNat = 3 ∨ k.toNat = 4) with hk3' | hk4'
          · exact absurd (h.trans (hc3_max hk3').2) hcr_ne
          · exact absurd (h.trans (hc4_max hk4')) hcr_ne
    rcases hs_mem cr_bv hs_or with hbad | hin
    · exact absurd hbad hcr_ne
    · rwa [hcl]

private theorem hck_cl_elem_bounds {F_cur : List (List Nat)} {cv mv alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    (har : ArenaClausesInv F_cur cv alen ar) (hcv : cv ≤ mv) (hvl : vals.length = 2 * mv)
    {cr sz j : BitVec 32} (hcr : cr.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr.toNat = false) (hsz : sz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + sz.toNat ≤ ar.length) (hj : j.toNat < sz.toNat) :
    cr.toNat + 3 + j.toNat < ar.length ∧
    (ar[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat < 2 * cv ∧
    (ar[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat < vals.length := by
  have hlt_a : cr.toNat + 3 + j.toNat < ar.length := by omega
  let cl := ar[cr.toNat + 3 + j.toNat]?.getD 0#32
  have hcl_mem : cl.toNat ∈ arenaClauseLits ar cr.toNat := by
    unfold arenaClauseLits
    rw [← hsz, List.mem_map]
    refine ⟨cl, ?_, rfl⟩
    have htake : ((ar.drop (cr.toNat + 3)).take sz.toNat)[j.toNat]'(by
        simp [List.length_take, List.length_drop]; omega) = cl := by
      simp only [List.getElem_take, List.getElem_drop, cl]
      rw [List.getElem?_eq_getElem hlt_a, Option.getD_some]
    rw [← htake]; exact List.getElem_mem _
  have hcl_lt : cl.toNat < 2 * cv := har.lits_lt cr.toNat hcr hng cl.toNat hcl_mem
  have hcl_mv : cl.toNat < 2 * mv := Nat.lt_of_lt_of_le hcl_lt (by omega)
  exact ⟨hlt_a, hcl_lt, hvl ▸ hcl_mv⟩

private theorem hck_tuple5_set_step_val {cv : Nat}
    {c0 c1 c2 c3 c4 c0' c1' c2' c3' c4' cl : BitVec 32} {cn : Nat}
    (htup : (c0', c1', c2', c3', c4') = match cn with
      | 0 => (cl, c1, c2, c3, c4) | 1 => (c0, cl, c2, c3, c4)
      | 2 => (c0, c1, cl, c3, c4) | 3 => (c0, c1, c2, cl, c4)
      | _ => (c0, c1, c2, c3, cl))
    (hcn : cn < 5)
    (hc_bd : ∀ r < cn, ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv)
    (hcl_bd : cl.toNat < 2 * cv) :
    (∀ r < cn + 1, ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv) ∧
    (∀ r < cn, ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32) =
      ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32)) ∧
    ([c0', c1', c2', c3', c4'][cn]?.getD 0xFFFFFFFF#32) = cl ∧
    (cn ≤ 2 → c3' = c3 ∧ c4' = c4) ∧ (cn ≤ 3 → c4' = c4) := by
  rcases (by omega : cn = 0 ∨ cn = 1 ∨ cn = 2 ∨ cn = 3 ∨ cn = 4) with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    cases htup
    refine ⟨fun r hr => ?_, fun r hr => ?_, by simp, fun h => ?_, fun h => ?_⟩
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      all_goals first
        | omega | exact hcl_bd | exact hc_bd 0 (by omega) | exact hc_bd 1 (by omega)
        | exact hc_bd 2 (by omega) | exact hc_bd 3 (by omega)
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      all_goals first | omega | rfl
    · first | exact ⟨rfl, rfl⟩ | omega
    · first | rfl | omega

public abbrev hckCas9 (x0 x1 x2 x3 x4 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (a0, a1) := hckCas2 x0 x1
  let (b3, b4) := hckCas2 x3 x4
  let (c2, c4) := hckCas2 x2 b4
  let (d2, d3) := hckCas2 c2 b3
  let (e1, e4) := hckCas2 a1 c4
  let (f0, f3) := hckCas2 a0 d3
  let (g0, g2) := hckCas2 f0 d2
  let (h1, h3) := hckCas2 e1 f3
  let (i1, i2) := hckCas2 h1 g2
  (g0, i1, i2, h3, e4)

/-! ## 3. Extracted Loop ASTs -/

public noncomputable abbrev hckL1 {V : Ty → Type} {L : List Ty → Type} {t1 t2 : Ty}
    (op : OpCode [t1] [t2]) (x : Arg V t1) (k : V t2 → Expr V L [.bool]) :
    Expr V L [.bool] :=
  .let_ ⟨op, (x, ())⟩ fun (z, ()) => k z

public noncomputable abbrev hckL2 {V : Ty → Type} {L : List Ty → Type} {t1 t2 t3 : Ty}
    (op : OpCode [t1, t2] [t3]) (x : Arg V t1) (y : Arg V t2)
    (k : V t3 → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨op, (x, (y, ()))⟩ fun (z, ()) => k z

public noncomputable abbrev hckCmp32 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i32) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨.cmp op i32 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

private noncomputable abbrev hckCmp64 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x y : Arg V i64) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  .let_ ⟨.cmp op i64 .bool rfl, (x, (y, ()))⟩ fun (z, ()) => k z

public noncomputable abbrev hckLd32Idx {V : Ty → Type} {L : List Ty → Type}
    (arr idx : V i64) (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL2 (.mul i64) (.var idx) (.imm (4 : BitVec 64)) fun b =>
  hckL2 (.add i64) (.var arr) (.var b) fun c => .load i32 (.var c) k

public noncomputable abbrev hckLd32 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a => hckLd32Idx arr a k

public noncomputable abbrev hckLd32Off {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (off : BitVec 64)
    (k : V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a =>
  hckL2 (.add i64) (.var a) (.imm off) fun b => hckLd32Idx arr b k

private noncomputable abbrev hckLdWvec {V : Ty → Type} {L : List Ty → Type}
    (wvec : V i64) (sl : V i32) (isLen : Bool)
    (k : V i64 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var sl) fun a =>
  hckL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun b =>
  hckL2 (.shl i64) (.var a) (.var b) fun c =>
  let go := fun d => hckLd32Idx wvec d fun ld => hckL1 (.zext 32 64) (.var ld) k
  if isLen then hckL2 (.add i64) (.var c) (.imm (1 : BitVec 64)) go else go c

public noncomputable abbrev hckLd8 {V : Ty → Type} {L : List Ty → Type}
    (arr : V i64) (idx : V i32) (k : V i8 → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.zext 32 64) (.var idx) fun a =>
  hckL2 (.add i64) (.var arr) (.var a) fun b => .load i8 (.var b) k

public noncomputable abbrev hckSgn0 {V : Ty → Type} {L : List Ty → Type}
    (op : CmpOp) (x : V i8) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  hckL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  hckL1 (.sext 8 32) (.var x) fun b =>
  hckL1 (.sext 8 32) (.var a) fun c =>
  hckCmp32 op (.var b) (.var c) k

private noncomputable abbrev hckLmNe0 {V : Ty → Type} {L : List Ty → Type}
    (lm : V i64) (idx : V i32) (k : V .bool → Expr V L [.bool]) : Expr V L [.bool] :=
  hckLd8 lm idx fun x =>
  hckL1 (.trunc 32 8) (.imm (0 : BitVec 32)) fun a =>
  hckL1 (.zext 8 32) (.var x) fun b =>
  hckL1 (.zext 8 32) (.var a) fun c => hckCmp32 .ne (.var b) (.var c) k

@[expose] public noncomputable def hckCasHead {V : Ty → Type} {L : List Ty → Type}
    (sw x y : V i32) (k : V i32 → V i32 → V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J, ()) =>
    .cons (fun (sw', (x', (y', ()))) => k sw' x' y') .nil) fun (J, ()) =>
  hckCmp32 .ugt (.var x) (.var y) fun c => .jnz (.var c)
    (.jump J (.var x, (.var y, (.var x, ())))) (.jump J (.var sw, (.var x, (.var y, ()))))

@[expose] public noncomputable def hckCasSortHead {V : Ty → Type} {L : List Ty → Type}
    (sw0 x0 x1 x2 x3 x4 : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → Expr V L [.bool]) :
    Expr V L [.bool] :=
  hckCasHead sw0 x0 x1 fun sw1 a0 a1 =>
  hckCasHead sw1 x3 x4 fun sw2 b3 b4 =>
  hckCasHead sw2 x2 b4 fun sw3 c2 c4 =>
  hckCasHead sw3 c2 b3 fun sw4 d2 d3 =>
  hckCasHead sw4 a1 c4 fun sw5 e1 e4 =>
  hckCasHead sw5 a0 d3 fun sw6 f0 f3 =>
  hckCasHead sw6 f0 d2 fun sw7 g0 g2 =>
  hckCasHead sw7 e1 f3 fun sw8 h1 h3 =>
  hckCasHead sw8 h1 g2 fun sw9 i1 i2 => k sw9 g0 i1 i2 h3 e4

private noncomputable abbrev hckCasTail {V : Ty → Type} {L : List Ty → Type}
    (sw : Arg V i32) (x y : V i32)
    (k : V i32 → V i32 → V i32 → Expr V L [.bool]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32]]) (fun (_J, ()) =>
    .cons (fun (x', (y', (sw', ()))) => k x' y' sw') .nil) fun (J, ()) =>
  hckCmp32 .ugt (.var x) (.var y) fun c => .jnz (.var c)
    (.jump J (.var y, (.var x, (.var x, ())))) (.jump J (.var x, (.var y, (sw, ()))))

private noncomputable abbrev hckCasSortTail {V : Ty → Type} {L : List Ty → Type}
    (sw0 : Arg V i32) (x0 x1 x2 x3 x4 : V i32)
    (k : V i32 → V i32 → V i32 → V i32 → V i32 → V i32 → Expr V L [.bool]) :
    Expr V L [.bool] :=
  hckCasTail sw0 x0 x1 fun a0 a1 sw1 =>
  hckCasTail (.var sw1) x3 x4 fun b3 b4 sw2 =>
  hckCasTail (.var sw2) x2 b4 fun c2 c4 sw3 =>
  hckCasTail (.var sw3) c2 b3 fun d2 d3 sw4 =>
  hckCasTail (.var sw4) a1 c4 fun e1 e4 sw5 =>
  hckCasTail (.var sw5) a0 d3 fun f0 f3 sw6 =>
  hckCasTail (.var sw6) f0 d2 fun g0 g2 sw7 =>
  hckCasTail (.var sw7) e1 f3 fun h1 h3 sw8 =>
  hckCasTail (.var sw8) h1 g2 fun i1 i2 sw9 => k sw9 g0 i1 i2 h3 e4

@[expose] public noncomputable def hckHtPushLit {V : Ty → Type} {L : List Ty → Type}
    (c0 c1 c2 c3 c4 cn : V i32) (cl : V i32)
    (J : L [i32, i32, i32, i32, i32, i32, .bool]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32, i32, i32]]) (fun (_Jp5, ()) =>
    .cons (fun (a, (b, (c, (d, (e, ()))))) =>
      hckL2 (.add i32) (.var cn) (.imm (1 : BitVec 32)) fun cn1 =>
      .jump J (.var a, (.var b, (.var c, (.var d, (.var e,
        (.var cn1, (.imm (true : Bool), ()))))))))
    .nil) fun (Jp5, ()) =>
  hckCmp32 .eq (.var cn) (.imm (0 : BitVec 32)) fun c_0 => .jnz (.var c_0)
    (.jump Jp5 (.var cl, (.var c1, (.var c2, (.var c3, (.var c4, ())))))) (
  .group (sig := [[i32, i32, i32, i32]]) (fun (_Jp4, ()) =>
    .cons (fun (b, (c, (d, (e, ())))) =>
      .jump Jp5 (.var c0, (.var b, (.var c, (.var d, (.var e, ()))))))
    .nil) fun (Jp4, ()) =>
  hckCmp32 .eq (.var cn) (.imm (1 : BitVec 32)) fun c_1 => .jnz (.var c_1)
    (.jump Jp4 (.var cl, (.var c2, (.var c3, (.var c4, ()))))) (
  .group (sig := [[i32, i32, i32]]) (fun (_Jp3, ()) =>
    .cons (fun (c, (d, (e, ()))) =>
      .jump Jp4 (.var c1, (.var c, (.var d, (.var e, ())))))
    .nil) fun (Jp3, ()) =>
  hckCmp32 .eq (.var cn) (.imm (2 : BitVec 32)) fun c_2 => .jnz (.var c_2)
    (.jump Jp3 (.var cl, (.var c3, (.var c4, ())))) (
  .group (sig := [[i32, i32]]) (fun (_Jp2, ()) =>
    .cons (fun (d, (e, ())) =>
      .jump Jp3 (.var c2, (.var d, (.var e, ()))))
    .nil) fun (Jp2, ()) =>
  hckCmp32 .eq (.var cn) (.imm (3 : BitVec 32)) fun c_3 => .jnz (.var c_3)
    (.jump Jp2 (.var cl, (.var c4, ())))
    (.jump Jp2 (.var c3, (.var cl, ()))))))

@[expose] public noncomputable def hckHtMatchExpr {V : Ty → Type} {L : List Ty → Type}
    (sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 : V i32) (ok : V .bool)
    (J19 : L [i32]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32, i32, i32, i32]]) (fun (_J21, ()) =>
    .cons (fun (sw', (_, (_, (_, (_, (_, ())))))) =>
      .jump J19 (.var sw', ())) .nil) fun (J21, ()) =>
  .jnz (.var ok) (
    hckCmp32 .eq (.var cn) (.var k) fun v134 => .jnz (.var v134) (
      hckCasSortHead sw_a c0 c1 c2 c3 c4 fun sw9 g0 i1 i2 h3 e4 =>
      let failJ := .jump J21 (.var sw9, (.var g0, (.var i1, (.var i2,
        (.var h3, (.var e4, ()))))))
      hckCmp32 .eq (.var g0) (.var s0) fun e_0 => .jnz (.var e_0) (
      hckCmp32 .eq (.var i1) (.var s1) fun e_1 => .jnz (.var e_1) (
      hckCmp32 .eq (.var i2) (.var s2) fun e_2 => .jnz (.var e_2) (
        .group (sig := [[]]) (fun (_J31, ()) => .cons (fun () =>
          hckCmp32 .ult (.var k) (.imm (5 : BitVec 32)) fun k5 => .jnz (.var k5)
            (.ret (.imm (true : Bool), ())) (
          hckCmp32 .eq (.var e4) (.var s4) fun e_4 => .jnz (.var e_4)
            (.ret (.imm (true : Bool), ())) failJ))
          .nil) fun (J31, ()) =>
        hckCmp32 .ult (.var k) (.imm (4 : BitVec 32)) fun k4 => .jnz (.var k4)
          (.jump J31 ()) (
        hckCmp32 .eq (.var h3) (.var s3) fun e_3 => .jnz (.var e_3)
          (.jump J31 ()) failJ))
      failJ) failJ) failJ
    ) (.jump J21 (.var sw_a, (.var c0, (.var c1, (.var c2, (.var c3, (.var c4, ())))))))
  ) (.jump J21 (.var sw_a, (.var c0, (.var c1, (.var c2, (.var c3, (.var c4, ())))))))

@[expose] public noncomputable def hckHtCollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar vals : V i64) (cr csz k : V i32)
    (J20 : L [i32, i32, i32, i32, i32, i32, .bool, i32]) : Expr V L [.bool] :=
  .group (sig := [[i32, i32, i32, i32, i32, i32, i32]]) (fun (J21, ()) =>
    .cons (fun (c0, (c1, (c2, (c3, (c4, (cn, (j, ()))))))) =>
      hckCmp32 .ult (.var j) (.var csz) fun hj => .jnz (.var hj) (
        hckL1 (.zext 32 64) (.var cr) fun cr64 =>
        hckL2 (.add i64) (.var cr64) (.imm (3 : BitVec 64)) fun c3' =>
        hckL1 (.zext 32 64) (.var j) fun j64 =>
        hckL2 (.add i64) (.var c3') (.var j64) fun off =>
        hckLd32Idx ar off fun cl => hckLd8 vals cl fun lv =>
        hckSgn0 .sgt lv fun hp => .jnz (.var hp) (
          .jump J20 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
            (.var cn, (.imm (false : Bool), (.var j, ()))))))))) (
        .group (sig := [[i32, i32, i32, i32, i32, i32, .bool]]) (fun (_J22, ()) =>
          .cons (fun (c0', (c1', (c2', (c3', (c4', (cn', (_ok', ()))))))) =>
            hckL2 (.add i32) (.var j) (.imm (1 : BitVec 32)) fun j1 =>
            .jump J21 (.var c0', (.var c1', (.var c2', (.var c3', (.var c4',
              (.var cn', (.var j1, ())))))))) .nil) fun (J22, ()) =>
        hckSgn0 .eq lv fun hz => .jnz (.var hz) (
          hckCmp32 .eq (.var cn) (.var k) fun hck => .jnz (.var hck) (
            .jump J20 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
              (.var cn, (.imm (false : Bool), (.var j, ()))))))))) (
            hckHtPushLit c0 c1 c2 c3 c4 cn cl J22)
        ) (.jump J22 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
            (.var cn, (.imm (true : Bool), ()))))))))
      )) (.jump J20 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
            (.var cn, (.imm (true : Bool), (.var j, ()))))))))))
    .nil) fun (J21, ()) =>
  .jump J21 (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (4294967295 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (4294967295 : BitVec 32), (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))))))

@[expose] public noncomputable def hck_htProbeLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (ht_off ht_sz : V i64) (k s4 s0 s3 s1 s2 sw0 : V i32) (slot0 ar vals scr : V i64) :
    Expr V L [.bool] :=
  .group (sig := [[i32, i64]]) (fun (_J17, ()) =>
    .cons (fun (_, (_, ())) => .ret (.imm (false : Bool), ())) .nil) fun (J17, ()) =>
  .group (sig := [[i32, i64]]) (fun (J18, ()) =>
    .cons (fun (sw_a, (slot, ())) => .jnz (.imm (true : Bool)) (
      hckL2 (.add i64) (.var ht_off) (.var slot) fun v109 =>
      hckLd32Idx scr v109 fun cr =>
      hckCmp32 .eq (.var cr) (.imm (4294967295 : BitVec 32)) fun v113 =>
      .jnz (.var v113) (.jump J17 (.var sw_a, (.var slot, ()))) (
        hckLd32 ar cr fun hdr =>
        .group (sig := [[i32]]) (fun (_J19, ()) =>
          .cons (fun (a118, ()) =>
            hckL2 (.add i64) (.var slot) (.imm (1 : BitVec 64)) fun v119 =>
            hckL2 (.sub i64) (.var ht_sz) (.imm (1 : BitVec 64)) fun v120 =>
            hckL2 (.and i64) (.var v119) (.var v120) fun v121 =>
            .jump J18 (.var a118, (.var v121, ()))) .nil) fun (J19, ()) =>
        hckL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun v118 =>
        hckL2 (.and i32) (.var hdr) (.var v118) fun v119 =>
        hckCmp32 .eq (.var v119) (.imm (0 : BitVec 32)) fun v120 => .jnz (.var v120) (
          hckLd32Off ar cr (2 : BitVec 64) fun csz =>
          .group (sig := [[i32, i32, i32, i32, i32, i32, .bool, i32]]) (fun (_J20, ()) =>
            .cons (fun (c0, (c1, (c2, (c3, (c4, (cn, (ok, (_j, ())))))))) =>
              hckHtMatchExpr sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 ok J19)
            .nil) fun (J20, ()) =>
          hckHtCollectExpr ar vals cr csz k J20
        ) (.jump J19 (.var sw_a, ())))
    ) (.jump J17 (.var sw_a, (.var slot, ())))) .nil) fun (J18, ()) =>
  .jump J18 (.var sw0, (.var slot0, ()))

private noncomputable def hck_watchScanExpr {V : Ty → Type} {L : List Ty → Type}
    (i : V i32) (res : V .bool) (nlits tmp lm wvec wstk vals : V i64)
    (J3 : L [.bool]) : Expr V L [.bool] :=
  hckLd32 tmp i fun sl =>
  hckLdWvec wvec sl false fun off =>
  hckLdWvec wvec sl true fun len =>
  hckL2 (.add i64) (.var off) (.var len) fun wend =>
  .group (sig := [[.bool, i64]]) (fun (_J4, ()) =>
    .cons (fun (res', (_p, ())) => .jump J3 (.var res', ())) .nil) fun (J4, ()) =>
  .group (sig := [[i64]]) (fun (J5, ()) =>
    .cons (fun (p, ()) =>
      hckCmp64 .ult (.var p) (.var wend) fun hp => .jnz (.var hp) (
        hckLd32Idx wstk p fun w0 =>
        hckL2 (.add i64) (.var p) (.imm (1 : BitVec 64)) fun p1 =>
        .group (sig := [[.bool, i64]]) (fun (_J6, ()) =>
          .cons (fun (_res', (p', ())) => .jump J5 (.var p', ())) .nil) fun (J6, ()) =>
        hckL2 (.and i32) (.var w0) (.imm (2147483648 : BitVec 32)) fun b =>
        hckCmp32 .ne (.var b) (.imm (0 : BitVec 32)) fun hb => .jnz (.var hb) (
          hckL2 (.and i32) (.var w0) (.imm (2147483647 : BitVec 32)) fun ot =>
          .group (sig := [[.bool]]) (fun (_J7, ()) =>
            .cons (fun (r', ()) => .jump J6 (.var r', (.var p1, ()))) .nil) fun (J7, ()) =>
          hckL1 (.zext 32 64) (.var ot) fun ot64 =>
          hckCmp64 .ult (.var ot64) (.var nlits) fun hol => .jnz (.var hol) (
            hckLd8 vals ot fun ov =>
            hckSgn0 .slt ov fun hn =>
              .jnz (.var hn) (.jump J4 (.imm (true : Bool), (.var p1, ()))) (
            hckSgn0 .eq ov fun hz => .jnz (.var hz) (
              hckLmNe0 lm ot fun hm => .jnz (.var hm) (.jump J4 (.imm (true : Bool), (.var p1, ())))
                (.jump J7 (.var res, ()))) (.jump J7 (.var res, ())))
          ) (.jump J7 (.var res, ()))
        ) (hckCmp64 .uge (.var p1) (.var wend) fun hpe => .jnz (.var hpe)
          (.jump J4 (.var res, (.var p1, ())))
          (hckL2 (.add i64) (.var p1) (.imm (1 : BitVec 64)) fun p2 =>
            .jump J6 (.var res, (.var p2, ()))))
      ) (.jump J4 (.var res, (.var p, ())))) .nil) fun (J5, ()) =>
  .jump J5 (.var off, ())

/-! ## 4. CAS Network & Push-Literal Lemmas -/

private theorem hck_cas_head_wp {Γ : Env} {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {sw x y : BitVec 32} {mj : Mem 64}
    {k : Val i32 → Val i32 → Val i32 → Expr Val Cont [.bool]}
    (hk : ∀ sw' x' y', x' = (hckCas2 x y).1 → y' = (hckCas2 x y).2 →
      wp Γ Q X (k sw' x' y') mj) :
    wp Γ Q X (hckCasHead sw x y k) mj := by
  unfold hckCasHead
  refine wp_join_group (ts := [i32, i32, i32])
    (fun (_sw', x', y', ()) mp => mp = mj ∧ x' = (hckCas2 x y).1 ∧ y' = (hckCas2 x y).2)
    (by rintro _ ⟨sw', x', y', ⟨⟩⟩ mp ⟨rfl, hx, hy⟩; rw [Blocks.get_here]; exact hk sw' x' y' hx hy)
    (fun Jc hJc => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : y < x := BitVec.lt_def.mpr ‹_›
            exact ⟨rfl, by simp [hckCas2, hlt], by simp [hckCas2, hlt]⟩
        · ftactic =>
            have hnlt : ¬ y < x := fun h => absurd (BitVec.lt_def.mp h) ‹_›
            exact ⟨rfl, by simp [hckCas2, hnlt], by simp [hckCas2, hnlt]⟩)

private theorem hck_cas9_head_wp {Γ : Env} {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {sw0 x0 x1 x2 x3 x4 : BitVec 32} {mj : Mem 64}
    {k : Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont [.bool]}
    (hk : ∀ sw9 g0 i1 i2 h3 e4,
      g0 = (hckCas9 x0 x1 x2 x3 x4).1 → i1 = (hckCas9 x0 x1 x2 x3 x4).2.1 →
      i2 = (hckCas9 x0 x1 x2 x3 x4).2.2.1 → h3 = (hckCas9 x0 x1 x2 x3 x4).2.2.2.1 →
      e4 = (hckCas9 x0 x1 x2 x3 x4).2.2.2.2 → wp Γ Q X (k sw9 g0 i1 i2 h3 e4) mj) :
    wp Γ Q X (hckCasSortHead sw0 x0 x1 x2 x3 x4 k) mj := by
  unfold hckCasSortHead
  refine hck_cas_head_wp fun _ a0 a1 ha0 ha1 => ?_
  refine hck_cas_head_wp fun _ b3 b4 hb3 hb4 => ?_
  refine hck_cas_head_wp fun _ c2 c4 hc2 hc4 => ?_
  refine hck_cas_head_wp fun _ d2 d3 hd2 hd3 => ?_
  refine hck_cas_head_wp fun _ e1 e4 he1 he4 => ?_
  refine hck_cas_head_wp fun _ f0 f3 hf0 hf3 => ?_
  refine hck_cas_head_wp fun _ g0 g2 hg0 hg2 => ?_
  refine hck_cas_head_wp fun _ h1 h3 hh1 hh3 => ?_
  refine hck_cas_head_wp fun sw9 i1 i2 hi1 hi2 => ?_
  subst ha0 ha1 hb3 hb4 hc2 hc4 hd2 hd3 he1 he4 hf0 hf3 hg0 hg2 hh1 hh3 hi1 hi2
  exact hk sw9 _ _ _ _ _ rfl rfl rfl rfl rfl

private theorem hck_cas_tail_wp {Γ : Env} {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {sw : Arg Val i32} {x y : BitVec 32} {mj : Mem 64}
    {k : Val i32 → Val i32 → Val i32 → Expr Val Cont [.bool]}
    (hk : ∀ x' y' sw', x' = (hckCas2 x y).1 → y' = (hckCas2 x y).2 →
      wp Γ Q X (k x' y' sw') mj) :
    wp Γ Q X (hckCasTail sw x y k) mj := by
  dsimp only [hckCasTail]
  refine wp_join_group (ts := [i32, i32, i32])
    (fun (x', y', _sw', ()) mp => mp = mj ∧ x' = (hckCas2 x y).1 ∧ y' = (hckCas2 x y).2)
    (by rintro _ ⟨x', y', sw', ⟨⟩⟩ mp ⟨rfl, hx, hy⟩; rw [Blocks.get_here]; exact hk x' y' sw' hx hy)
    (fun Jc hJc => by
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hlt : y < x := BitVec.lt_def.mpr ‹_›
            exact ⟨rfl, by simp [hckCas2, hlt], by simp [hckCas2, hlt]⟩
        · ftactic =>
            have hnlt : ¬ y < x := fun h => absurd (BitVec.lt_def.mp h) ‹_›
            exact ⟨rfl, by simp [hckCas2, hnlt], by simp [hckCas2, hnlt]⟩)

private theorem hck_cas9_tail_wp {Γ : Env} {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {sw0 : Arg Val i32} {x0 x1 x2 x3 x4 : BitVec 32} {mj : Mem 64}
    {k : Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Expr Val Cont [.bool]}
    (hk : ∀ sw9 g0 i1 i2 h3 e4,
      g0 = (hckCas9 x0 x1 x2 x3 x4).1 → i1 = (hckCas9 x0 x1 x2 x3 x4).2.1 →
      i2 = (hckCas9 x0 x1 x2 x3 x4).2.2.1 → h3 = (hckCas9 x0 x1 x2 x3 x4).2.2.2.1 →
      e4 = (hckCas9 x0 x1 x2 x3 x4).2.2.2.2 → wp Γ Q X (k sw9 g0 i1 i2 h3 e4) mj) :
    wp Γ Q X (hckCasSortTail sw0 x0 x1 x2 x3 x4 k) mj := by
  dsimp only [hckCasSortTail]
  refine hck_cas_tail_wp fun a0 a1 _ ha0 ha1 => ?_
  refine hck_cas_tail_wp fun b3 b4 _ hb3 hb4 => ?_
  refine hck_cas_tail_wp fun c2 c4 _ hc2 hc4 => ?_
  refine hck_cas_tail_wp fun d2 d3 _ hd2 hd3 => ?_
  refine hck_cas_tail_wp fun e1 e4 _ he1 he4 => ?_
  refine hck_cas_tail_wp fun f0 f3 _ hf0 hf3 => ?_
  refine hck_cas_tail_wp fun g0 g2 _ hg0 hg2 => ?_
  refine hck_cas_tail_wp fun h1 h3 _ hh1 hh3 => ?_
  refine hck_cas_tail_wp fun i1 i2 sw9 hi1 hi2 => ?_
  subst ha0 ha1 hb3 hb4 hc2 hc4 hd2 hd3 he1 he4 hf0 hf3 hg0 hg2 hh1 hh3 hi1 hi2
  exact hk sw9 _ _ _ _ _ rfl rfl rfl rfl rfl

private theorem hck_ht_push_lit_wp {Γ : Env} {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {c0 c1 c2 c3 c4 cn cl : BitVec 32} {mj : Mem 64}
    {J : Cont [i32, i32, i32, i32, i32, i32, .bool]}
    (hcn : cn.toNat < 5)
    (hJ : ∀ c0' c1' c2' c3' c4',
      (c0', c1', c2', c3', c4') = (match cn.toNat with
        | 0 => (cl, c1, c2, c3, c4) | 1 => (c0, cl, c2, c3, c4)
        | 2 => (c0, c1, cl, c3, c4) | 3 => (c0, c1, c2, cl, c4)
        | _ => (c0, c1, c2, c3, cl)) →
      wp Γ Q X (.jump J (.var c0', (.var c1', (.var c2', (.var c3', (.var c4',
        (.var (cn + 1#32), (.imm true, ())))))))) mj) :
    wp Γ Q X (hckHtPushLit c0 c1 c2 c3 c4 cn cl J) mj := by
  unfold hckHtPushLit
  refine wp_join_group (ts := [i32, i32, i32, i32, i32])
    (fun (c0', c1', c2', c3', c4', ()) mp => mp = mj ∧
      (c0', c1', c2', c3', c4') = match cn.toNat with
        | 0 => (cl, c1, c2, c3, c4) | 1 => (c0, cl, c2, c3, c4)
        | 2 => (c0, c1, cl, c3, c4) | 3 => (c0, c1, c2, cl, c4)
        | _ => (c0, c1, c2, c3, cl))
    (fun _ ⟨c0', c1', c2', c3', c4', ⟨⟩⟩ mp ⟨rfl, htup⟩ => by
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic => exact hJ c0' c1' c2' c3' c4' htup) ?_
  intro Jp5 hJp5
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hc0 : cn.toNat = 0 := by bv_alg
        exact ⟨rfl, by simp [hc0]⟩
    · ftactic =>
        have hne0 : cn.toNat ≠ 0 := by bv_alg
        refine wp_join_group (ts := [i32, i32, i32, i32])
          (fun (c1', c2', c3', c4', ()) mp => mp = mj ∧
            (c1', c2', c3', c4') = match cn.toNat with
              | 1 => (cl, c2, c3, c4) | 2 => (c1, cl, c3, c4)
              | 3 => (c1, c2, cl, c4) | _ => (c1, c2, c3, cl))
          (fun _ ⟨c1', c2', c3', c4', ⟨⟩⟩ mp ⟨hm_eq, ht⟩ => by
            subst mp; rw [Blocks.get_here]
            exact hJp5 (c0, c1', c2', c3', c4', ()) mj
              ⟨rfl, by
                rcases (by omega : cn.toNat = 1 ∨ cn.toNat = 2 ∨ cn.toNat = 3 ∨ cn.toNat = 4)
                  with h | h | h | h <;> simp [h] at ht ⊢ <;> exact ht⟩) ?_
        intro Jp4 hJp4
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hc1 : cn.toNat = 1 := by bv_alg
              exact ⟨rfl, by simp [hc1]⟩
          · ftactic =>
              have hne1 : cn.toNat ≠ 1 := by bv_alg
              refine wp_join_group (ts := [i32, i32, i32])
                (fun (c2', c3', c4', ()) mp => mp = mj ∧
                  (c2', c3', c4') = match cn.toNat with
                    | 2 => (cl, c3, c4) | 3 => (c2, cl, c4) | _ => (c2, c3, cl))
                (fun _ ⟨c2', c3', c4', ⟨⟩⟩ mp ⟨hm_eq, ht⟩ => by
                  subst mp; rw [Blocks.get_here]
                  exact hJp4 (c1, c2', c3', c4', ()) mj
                    ⟨rfl, by
                      rcases (by omega : cn.toNat = 2 ∨ cn.toNat = 3 ∨ cn.toNat = 4)
                        with h | h | h <;> simp [h] at ht ⊢ <;> exact ht⟩) ?_
              intro Jp3 hJp3
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hc2 : cn.toNat = 2 := by bv_alg
                    exact ⟨rfl, by simp [hc2]⟩
                · ftactic =>
                    have hne2 : cn.toNat ≠ 2 := by bv_alg
                    refine wp_join_group (ts := [i32, i32])
                      (fun (c3', c4', ()) mp => mp = mj ∧
                        (c3', c4') = match cn.toNat with
                          | 3 => (cl, c4) | _ => (c3, cl))
                      (fun _ ⟨c3', c4', ⟨⟩⟩ mp ⟨hm_eq, ht⟩ => by
                        subst mp; rw [Blocks.get_here]
                        exact hJp3 (c2, c3', c4', ()) mj
                          ⟨rfl, by
                            rcases (by omega : cn.toNat = 3 ∨ cn.toNat = 4)
                              with h | h <;> simp [h] at ht ⊢ <;> exact ht⟩) ?_
                    intro Jp2 hJp2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hc3 : cn.toNat = 3 := by bv_alg
                          exact ⟨rfl, by simp [hc3]⟩
                      · ftactic =>
                          have hne3 : cn.toNat ≠ 3 := by bv_alg
                          have h4 : cn.toNat = 4 := by omega
                          exact ⟨rfl, by simp [h4]⟩

/-! ## 5. Clause Matching, Collection, Hash-Probe & Watch-Scan Lemmas -/

private theorem hck_ht_match_body_wp {Γ : Env} {F_cur : List (List Nat)}
    {max_vars cv alen : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {tmp : List (BitVec 32)} {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 cr csz : BitVec 32} {ok : Bool}
    {mj : Mem 64} {J19 : Cont [i32]}
    (har : ArenaClausesInv F_cur cv alen ar)
    (hvf : ∀ l < 2 * cv, vals[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hmaxv : max_vars < 2 * dimacsBound) (hcv_le : cv ≤ max_vars)
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    (hs_mem : ∀ z, (z = s0 ∨ z = s1 ∨ z = s2 ∨ z = s3 ∨ z = s4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass tmp k.toNat)
    (hcr : cr.toNat ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr.toNat = false)
    (hsz_nat : csz.toNat = arenaClauseSize ar cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ ar.length)
    (hok_c : ok = true → cn = k →
      (∀ q < csz.toNat,
        let cl := (ar[cr.toNat + 3 + q]?.getD 0#32).toNat
        vals[cl]?.getD 0#8 = 0xFF#8 ∨ ∃ r < k.toNat, cl =
          ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat) ∧
      (∀ r < k.toNat, ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat < 2 * cv) ∧
      (k.toNat = 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
      (k.toNat = 4 → c4 = 0xFFFFFFFF#32))
    (hRetTrue : (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass tmp k.toNat)) →
      wp Γ Q X (.ret (.imm (true : Bool), ())) mj)
    (hJ19 : ∀ sw', wp Γ Q X (.jump J19 (.var sw', ())) mj) :
    wp Γ Q X (hckHtMatchExpr sw_a c0 c1 c2 c3 c4 cn k s0 s1 s2 s3 s4 ok J19) mj := by
  unfold hckHtMatchExpr
  refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32])
    (fun (sw', _, _, _, _, _, ()) mp => mp = mj)
    (fun _ ⟨sw', _, _, _, _, _, ⟨⟩⟩ mp hm_eq => by
      subst mp; rw [Blocks.get_here]; dsimp only; exact hJ19 sw') ?_
  intro J21 hJ21
  sym =>
    fsteps_nogrp
    · ftactic =>
        obtain ⟨hcov_c, hcbd_c, hc3m, hc4m⟩ := hok_c ‹_› ‹_›
        refine hck_cas9_head_wp fun sw9 g0 i1 i2 h3 e4 hg0 hi1 hi2 hh3 he4 => ?_
        have hcas_c := hck_cas9_mem c0 c1 c2 c3 c4
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_join_group (ts := [])
                (fun () mk' => mk' = mj ∧ (4 ≤ k.toNat → h3 = s3))
                (fun _ ⟨⟩ mk' ⟨hmk', he3_fn⟩ => by
                  subst mk'; rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have he4_fn : 5 ≤ k.toNat → e4 = s4 :=
                          fun _ => by exfalso; bv_alg
                        have hg0' : (hckCas9 c0 c1 c2 c3 c4).1 = s0 := hg0.symm.trans (by bv_alg)
                        have hi1' : (hckCas9 c0 c1 c2 c3 c4).2.1 = s1 :=
                          hi1.symm.trans (by bv_alg)
                        have hi2' : (hckCas9 c0 c1 c2 c3 c4).2.2.1 = s2 :=
                          hi2.symm.trans (by bv_alg)
                        exact hRetTrue (hck_match_arena_false_entails har hvf hk3 hk5 hs_mem
                          hcr hng hsz_nat hbd hcov_c hcbd_c hcas_c.1
                          (fun hk3' => hcas_c.2.1 (hc3m hk3').1 (hc3m hk3').2)
                          (fun hk4' => hcas_c.2.2 (hc4m hk4'))
                          hg0' hi1' hi2'
                          (fun hk4 => hh3.symm.trans (he3_fn hk4))
                          (fun hk5' => he4.symm.trans (he4_fn hk5'))
                          hmaxv hcv_le)
                    · ftactic =>
                        have he4_eq : 5 ≤ k.toNat → e4 = s4 := fun _ => by bv_alg
                        have hg0' : (hckCas9 c0 c1 c2 c3 c4).1 = s0 := hg0.symm.trans (by bv_alg)
                        have hi1' : (hckCas9 c0 c1 c2 c3 c4).2.1 = s1 :=
                          hi1.symm.trans (by bv_alg)
                        have hi2' : (hckCas9 c0 c1 c2 c3 c4).2.2.1 = s2 :=
                          hi2.symm.trans (by bv_alg)
                        exact hRetTrue (hck_match_arena_false_entails har hvf hk3 hk5 hs_mem
                          hcr hng hsz_nat hbd hcov_c hcbd_c hcas_c.1
                          (fun hk3' => hcas_c.2.1 (hc3m hk3').1 (hc3m hk3').2)
                          (fun hk4' => hcas_c.2.2 (hc4m hk4'))
                          hg0' hi1' hi2'
                          (fun hk4 => hh3.symm.trans (he3_fn hk4))
                          (fun hk5' => he4.symm.trans (he4_eq hk5'))
                          hmaxv hcv_le)
                    · ftactic => rfl)
                (fun J31 hJ31 => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨rfl, fun _ => by exfalso; bv_alg⟩
                    · ftactic => exact ⟨rfl, fun _ => by bv_alg⟩
                    · ftactic => rfl)
          · ftactic => rfl
          · ftactic => rfl
          · ftactic => rfl
    · ftactic => rfl
    · ftactic => rfl

private theorem hck_ht_collect_lits_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    {cr csz k : BitVec 32} {mj : Mem 64}
    {J20 : Cont [i32, i32, i32, i32, i32, i32, .bool, i32]}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvdom : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena cr.toNat = false)
    (hsz_nat : csz.toNat = arenaClauseSize vs.arena cr.toNat)
    (hbd : cr.toNat + 3 + csz.toNat ≤ vs.arena.length)
    (hk5 : k.toNat ≤ 5) (hmj : HckClMem h vs R mj)
    (hJ20 : ∀ c0 c1 c2 c3 c4 cn ok j,
      (ok = true → cn = k →
        (∀ q < csz.toNat,
          let cl := (vs.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
          vs.values[cl]?.getD 0#8 = 0xFF#8 ∨ ∃ r < k.toNat, cl =
            ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat) ∧
        (∀ r < k.toNat, ([c0, c1, c2, c3, c4][r]?.getD
          0xFFFFFFFF#32).toNat < 2 * h.cur_vars.toNat) ∧
        (k.toNat = 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
        (k.toNat = 4 → c4 = 0xFFFFFFFF#32)) →
      wp Γ Q X (.jump J20 (.var c0, (.var c1, (.var c2, (.var c3, (.var c4,
        (.var cn, (.var ok, (.var j, ()))))))))) mj) :
    wp Γ Q X (hckHtCollectExpr h.arena h.values cr csz k J20) mj := by
  unfold hckHtCollectExpr
  refine wp_loop_inv (ts := [i32, i32, i32, i32, i32, i32, i32])
    (fun (c0, c1, c2, c3, c4, cn, j, ()) ml => ml = mj ∧
      j.toNat ≤ csz.toNat ∧ cn.toNat ≤ k.toNat ∧
      (∀ q < j.toNat,
        let cl := (vs.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
        vs.values[cl]?.getD 0#8 = 0xFF#8 ∨ ∃ r < cn.toNat, cl =
          ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat) ∧
      (∀ r < cn.toNat, ([c0, c1, c2, c3, c4][r]?.getD
        0xFFFFFFFF#32).toNat < 2 * h.cur_vars.toNat) ∧
      (cn.toNat ≤ 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
      (cn.toNat ≤ 4 → c4 = 0xFFFFFFFF#32))
    (fun (_, _, _, _, _, _, j, ()) _ => csz.toNat - j.toNat)
    (fun J21 hJ21 =>
      hJ21 (0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32,
        0xFFFFFFFF#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) mj
        ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ h => by simp at h,
          fun _ h => by simp at h, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩)
    (fun Lc ⟨c0, c1, c2, c3, c4, cn, j, ⟨⟩⟩ ml
      ⟨hml_eq, hj_le, hcn_le, hcov_j, hcbd_j, hc3_j, hc4_j⟩ hLc => by
    subst ml; rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hj_lt : j.toNat < csz.toNat := ‹_›
          obtain ⟨hcl_arr, hcl_lt', hcl_v⟩ :=
            hck_cl_elem_bounds har hcv_le hvals_len hcr hng hsz_nat hbd hj_lt
          have hcl_arr_norm : cr.toNat + j.toNat + 3 < vs.arena.length := by omega
          let cl := vs.arena[cr.toNat + j.toNat + 3]'hcl_arr_norm
          have hcl_eq : cl = vs.arena[cr.toNat + 3 + j.toNat]?.getD 0#32 := by
            dsimp only [cl]
            have hidx : cr.toNat + j.toNat + 3 = cr.toNat + 3 + j.toNat := by omega
            simp only [hidx]
            rw [List.getElem?_eq_getElem hcl_arr, Option.getD_some]
          have hcl_nat_eq : cl.toNat = (vs.arena[cr.toNat + 3 + j.toNat]?.getD 0#32).toNat :=
            congrArg BitVec.toNat hcl_eq
          have hcl_lt : cl.toNat < 2 * h.cur_vars.toNat := hcl_nat_eq ▸ hcl_lt'
          have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_alg
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hJ20 c0 c1 c2 c3 c4 cn false j (fun hf => absurd hf (by decide))
            · ftactic =>
                have hnsgt : ¬ (0#32 : BitVec 32).slt
                    (BitVec.signExtend 32 (vs.values[cl.toNat]'(hcl_nat_eq ▸ hcl_v))) = true := by
                  dsimp only [cl]; exact Bool.eq_false_iff.mp ‹_›
                refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32, .bool])
                  (fun (c0', c1', c2', c3', c4', cn', _ok', ()) mp => mp = mj ∧
                    cn'.toNat ≤ k.toNat ∧
                    (∀ q < j.toNat + 1,
                      let cl' := (vs.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
                      vs.values[cl']?.getD 0#8 = 0xFF#8 ∨ ∃ r < cn'.toNat, cl' =
                        ([c0', c1', c2', c3', c4'][r]?.getD 0xFFFFFFFF#32).toNat) ∧
                    (∀ r < cn'.toNat, ([c0', c1', c2', c3', c4'][r]?.getD
                      0xFFFFFFFF#32).toNat < 2 * h.cur_vars.toNat) ∧
                    (cn'.toNat ≤ 3 → c3' = 0xFFFFFFFF#32 ∧ c4' = 0xFFFFFFFF#32) ∧
                    (cn'.toNat ≤ 4 → c4' = 0xFFFFFFFF#32))
                  (fun _ ⟨c0', c1', c2', c3', c4', cn', _ok', ⟨⟩⟩ mp
                    ⟨hm_eq, hcn'_le, hcov', hbd', hc3', hc4'⟩ => by
                    subst mp; rw [Blocks.get_here]; dsimp only
                    exact hLc (c0', c1', c2', c3', c4', cn', j + 1, ()) mj
                      (by dsimp only; rw [hj1]; omega)
                      ⟨rfl, by rw [hj1]; omega, hcn'_le, by rw [hj1]; exact hcov',
                        hbd', hc3', hc4'⟩) ?_
                intro J22 hJ22
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hJ20 c0 c1 c2 c3 c4 cn false j (fun hf => absurd hf (by decide))
                  · ftactic =>
                      have hcn_lt : cn.toNat < k.toNat := by bv_alg
                      have hcn1 : (cn + 1#32).toNat = cn.toNat + 1 := by bv_alg
                      refine hck_ht_push_lit_wp (by omega) fun c0' c1' c2' c3' c4' htup => ?_
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            obtain ⟨hbd', hprev', hcurr', hc3_step, hc4_step⟩ :=
                              hck_tuple5_set_step_val htup (by omega) hcbd_j hcl_lt
                            refine ⟨rfl, by omega, fun q hq => ?_, by rw [hcn1]; exact hbd',
                              fun h => by
                                have h2 : cn.toNat ≤ 2 := by rw [hcn1] at h; omega
                                have h3 := hc3_j (by omega)
                                exact ⟨(hc3_step h2).1.trans h3.1, (hc3_step h2).2.trans h3.2⟩,
                              fun h => by
                                have h3 : cn.toNat ≤ 3 := by rw [hcn1] at h; omega
                                exact (hc4_step h3).trans (hc4_j (by omega))⟩
                            by_cases hqj : q = j.toNat
                            · subst hqj; right
                              exact ⟨cn.toNat, by omega,
                                ((congrArg BitVec.toNat hcurr').trans hcl_nat_eq).symm⟩
                            · rcases hcov_j q (by omega) with hff | ⟨r, hr, hcl_r⟩
                              · exact Or.inl hff
                              · right; exact ⟨r, by omega,
                                  hcl_r.trans (congrArg BitVec.toNat (hprev' r (by omega)).symm)⟩
                  · ftactic =>
                      have hv_ff : vs.values[cl.toNat]?.getD 0#8 = 0xFF#8 := by
                        have hdom := hvdom cl.toNat hcl_lt
                        rw [List.getElem?_eq_getElem (hcl_nat_eq ▸ hcl_v),
                          Option.getD_some] at hdom ⊢
                        have hne0 : ¬ BitVec.signExtend 32
                            (vs.values[cl.toNat]'(hcl_nat_eq ▸ hcl_v)) = 0#32 := by
                          dsimp only [cl]; bv_alg
                        exact hck_bv8_ne0_not_sext_sgt0_eqff hdom hnsgt hne0
                      refine ⟨rfl, hcn_le, fun q hq => ?_, hcbd_j, hc3_j, hc4_j⟩
                      by_cases hqj : q = j.toNat
                      · subst hqj; left; rwa [← hcl_eq]
                      · exact hcov_j q (by omega)
      · ftactic =>
          have hcj : ¬ j.toNat < csz.toNat := ‹_›
          have hj_eq : j.toNat = csz.toNat := by omega
          exact hJ20 c0 c1 c2 c3 c4 cn true j fun _ hcn_k =>
            ⟨by simpa [hj_eq, congrArg BitVec.toNat hcn_k] using hcov_j,
             by simpa [congrArg BitVec.toNat hcn_k] using hcbd_j,
             fun hk3' => hc3_j (by omega), fun hk4' => hc4_j (by omega)⟩)

public theorem hck_ht_probe_loop_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {k g0 i1 i2 h3 e4 sw0 : BitVec 32} {ht_off ht_sz slot0 : BitVec 64} {mj : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    (hwb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congHasClauseKArrs vs)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hvdom : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hvf : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5)
    (hht_lt : ht_sz.toNat < 2 ^ 30) (hht_bd : ht_off.toNat + ht_sz.toNat ≤ h.scratch_cap.toNat)
    (hpow : ∃ p, 6 ≤ p ∧ ht_sz.toNat = 2 ^ p)
    (he : ∃ e < ht_sz.toNat, vs.scratch_buf[ht_off.toNat + e]? = some 0xFFFFFFFF#32)
    (hht_refs : ∀ j < ht_sz.toNat,
      let cr := vs.scratch_buf[ht_off.toNat + j]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hs_mem : ∀ z, (z = g0 ∨ z = i1 ∨ z = i2 ∨ z = h3 ∨ z = e4) →
      z = 0xFFFFFFFF#32 ∨ z.toNat ∈ hckUnass vs.tmp_lits k.toNat)
    (hslot0 : slot0.toNat < ht_sz.toNat) (hmj : HckHtMem h vs R mj)
    (hRet : ∀ res : Bool,
      (res = true → (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass vs.tmp_lits k.toNat))) →
      wp Γ Q X (.ret (.imm res, ())) mj) :
    wp Γ Q X (hck_htProbeLoopExpr (V := Val) (L := Cont) ht_off ht_sz
      k e4 g0 h3 i1 i2 sw0 slot0 h.arena h.values h.scratch_buf) mj := by
  have hmx := hwb.max_vars_lt; have hsc := hcb.scratch_cap_lt; unfold dimacsBound at hmx hsc
  have hcv_le := hwb.cur_vars_le; have hal_le := hwb.arena_len_le
  have har_len := hlen .arena (by decide)
  have hvals_len := hlen .values (by decide)
  have hscr_len := hlen .scratch_buf (by decide)
  change vs.arena.length = h.arena_cap.toNat at har_len
  change vs.values.length = 2 * h.max_vars.toNat at hvals_len
  change vs.scratch_buf.length = h.scratch_cap.toNat at hscr_len
  obtain ⟨e, he_lt, he_empty⟩ := he
  unfold hck_htProbeLoopExpr
  refine wp_loop_break_group (brkTs := [i32, i64]) (lpTs := [i32, i64])
    (fun (_, _, ()) mb => mb = mj)
    (fun rem (sw_a, slot, ()) ms => ms = mj ∧
      rem = (e + ht_sz.toNat - slot.toNat) % ht_sz.toNat ∧ slot.toNat < ht_sz.toNat) ?_ ?_ ?_
  · rintro _ ⟨_, _, ⟨⟩⟩ mb rfl
    rw [Blocks.get_here]; exact hRet false (fun hf => absurd hf (by decide))
  · rintro Bs Ls rem ⟨sw_a, slot, ⟨⟩⟩ ms hBs hLs ⟨hms, rfl, hslot_lt⟩
    subst ms
    have hidx_eq : (ht_off + slot).toNat = ht_off.toNat + slot.toNat := by bv_alg
    have hidx_arr : (ht_off + slot).toNat < vs.scratch_buf.length := by omega
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic =>
          let cr := vs.scratch_buf[ht_off.toNat + slot.toNat]'(by omega)
          have hcr_ne : cr ≠ 0xFFFFFFFF#32 := by dsimp only [cr]; bv_alg
          have hslot_ne : slot.toNat ≠ e := fun hse => by
            apply hcr_ne
            have h1 : vs.scratch_buf[ht_off.toNat + slot.toNat]? = some cr :=
              List.getElem?_eq_getElem (by omega)
            rw [hse, he_empty] at h1; exact (Option.some.inj h1).symm
          have hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
            have h1 := hht_refs slot.toNat hslot_lt; dsimp only at h1
            rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
            exact h1.resolve_left hcr_ne
          have hwf := har.refs_wf cr.toNat hcr_ref
          have hcr_arr : cr.toNat < vs.arena.length := by omega
          have ⟨hstep_lt, hstep_dec⟩ := hck_slot_step_lt hpow hht_lt he_lt hslot_lt hslot_ne
          sym =>
            fsteps_nogrp
            · ftactic =>
                refine wp_join_group (ts := [i32]) (fun (sw_n, ()) mn => mn = mj)
                  (fun _ ⟨sw_n, ⟨⟩⟩ mn hm_eq => by
                    rw [hm_eq, Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hLs _ (sw_n, (slot + 1#64) &&& (ht_sz - 1#64), ()) mj hstep_dec
                            ⟨rfl, rfl, hstep_lt⟩) ?_
                intro Jn hJn
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hng_raw : vs.arena[cr.toNat]'(by omega) &&&
                            (524288#32 ||| 4194304#32) = 0#32 := by
                          simpa [cr] using (by assumption : _ = (0#32 : BitVec 32))
                      have hng : arenaClauseGarb vs.arena cr.toNat = false := by
                        unfold arenaClauseGarb arenaHdr
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                        exact hck_garb_false_of_and hng_raw
                      let csz := vs.arena[cr.toNat + 2]'(by omega)
                      have hcsz_nat : csz.toNat = arenaClauseSize vs.arena cr.toNat := by
                        dsimp only [csz]; unfold arenaClauseSize
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                      have hbd_c : cr.toNat + 3 + csz.toNat ≤ vs.arena.length := by
                        rw [hcsz_nat]
                        exact Nat.le_trans hwf.2.2.1 (Nat.le_trans hwf.2.2.2.1 (by omega))
                      have hclm : HckClMem h vs (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R)
                          mj := by
                        simpa only [HckClMem, HckHtMem, sep_assoc] using hmj
                      refine wp_join_group (ts := [i32, i32, i32, i32, i32, i32, .bool, i32])
                        (fun (c0, c1, c2, c3, c4, cn, ok, _, ()) mb => mb = mj ∧
                          (ok = true → cn = k →
                            (∀ q < csz.toNat,
                              let cl := (vs.arena[cr.toNat + 3 + q]?.getD 0#32).toNat
                              vs.values[cl]?.getD 0#8 = 0xFF#8 ∨ ∃ r < k.toNat, cl =
                                ([c0, c1, c2, c3, c4][r]?.getD 0xFFFFFFFF#32).toNat) ∧
                            (∀ r < k.toNat, ([c0, c1, c2, c3, c4][r]?.getD
                              0xFFFFFFFF#32).toNat < 2 * h.cur_vars.toNat) ∧
                            (k.toNat = 3 → c3 = 0xFFFFFFFF#32 ∧ c4 = 0xFFFFFFFF#32) ∧
                            (k.toNat = 4 → c4 = 0xFFFFFFFF#32)))
                        (fun _ ⟨c0, c1, c2, c3, c4, cn, ok, _, ⟨⟩⟩ mb ⟨hm_eq, hok_c⟩ => by
                          subst mb; rw [Blocks.get_here]
                          exact hck_ht_match_body_wp har hvf hmx hcv_le hk3 hk5 hs_mem hcr_ref hng
                            hcsz_nat hbd_c hok_c (fun hent => hRet true fun _ => hent)
                            (fun sw' => hJn (sw', ()) mj rfl))
                        (fun J20 hJ20 =>
                          hck_ht_collect_lits_wp hcv_le har_len hvals_len har hvdom hcr_ref hng
                            hcsz_nat hbd_c hk5 hclm fun c0 c1 c2 c3 c4 cn ok j hok_c =>
                              hJ20 (c0, c1, c2, c3, c4, cn, ok, j, ()) mj ⟨rfl, hok_c⟩)
                  · ftactic => rfl
  · intro _ Lp _ hLp
    exact hLp _ (sw0, slot0, ()) mj ⟨rfl, rfl, hslot0⟩

private theorem hck_watch_scan_wp {Γ : Env} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {lm : List (BitVec 8)} {R : Mem 64 → Prop}
    {k i : BitVec 32} {nlits : BitVec 64} {res : Bool} {mj : Mem 64} {J3 : Cont [.bool]}
    {Q : Tup Val [.bool] → Mem 64 → Prop} {X : XPost}
    (hwb : DenseHdrBounds h) (hlen : ArrLensOk h congHasClauseKArrs vs)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hvdom : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hvf : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hnlits : nlits.toNat = 2 * h.cur_vars.toNat)
    (hi_lt : i.toNat < k.toNat) (hk_cv : k.toNat ≤ h.cur_vars.toNat)
    (hlml : lm.length = 2 * h.max_vars.toNat)
    (htmp_lt : ∀ j < k.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (htmp_mem : ∀ j < k.toNat, (vs.tmp_lits[j]?.getD 0#32).toNat ∈ hckUnass vs.tmp_lits k.toNat)
    (hagree : ∀ q, q ∉ hckUnass vs.tmp_lits k.toNat → lm[q]? = vs.lit_mark[q]?)
    (hmk : CongLitMarksClear h.max_vars.toNat vs.lit_mark)
    (hres : res = true →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (hckUnass vs.tmp_lits k.toNat)))
    (hmj : HckWsMem h vs lm R mj)
    (hJ3 : ∀ res' m', m' = mj ∧
      (res' = true → (cnfOfClauses F_cur).EntailsClause
        (cnfClause (hckUnass vs.tmp_lits k.toNat))) →
      wp Γ Q X (.jump J3 (.var res', ())) m') :
    wp Γ Q X (hck_watchScanExpr (V := Val) (L := Cont) i res nlits
      h.tmp_lits h.lit_mark h.watch_vec h.watch_stk h.values J3) mj := by
  have hcv_le := hwb.cur_vars_le; have hmx := hwb.max_vars_lt; have hwc := hwb.wcap_lt
  unfold dimacsBound at hmx hwc
  have htmp_len := hlen .tmp_lits (by decide)
  have hwvec_len := hlen .watch_vec (by decide)
  have hwstk_len := hlen .watch_stk (by decide)
  have hvals_len := hlen .values (by decide)
  change vs.tmp_lits.length = h.max_vars.toNat at htmp_len
  change vs.watch_vec.length = 4 * h.max_vars.toNat at hwvec_len
  change vs.watch_stk.length = h.wcap.toNat at hwstk_len
  change vs.values.length = 2 * h.max_vars.toNat at hvals_len
  have hi_tmp : i.toNat < vs.tmp_lits.length := by omega
  let sl := vs.tmp_lits[i.toNat]'hi_tmp
  have hsl_eq : sl = vs.tmp_lits[i.toNat]?.getD 0#32 := by
    dsimp only [sl]; rw [List.getElem?_eq_getElem hi_tmp, Option.getD_some]
  have hsl_lt : sl.toNat < 2 * h.cur_vars.toNat := by rw [hsl_eq]; exact htmp_lt i.toNat hi_lt
  have hsl_in : sl.toNat ∈ hckUnass vs.tmp_lits k.toNat := by
    rw [hsl_eq]; exact htmp_mem i.toNat hi_lt
  have hwbd : watchOff vs.watch_vec sl.toNat + watchSize vs.watch_vec sl.toNat ≤ h.wcap.toNat := by
    have hw_le := hwb.wlen_le
    have hwt' := hwt
    unfold ModeWatchesInv at hwt'; split at hwt'
    · exact Nat.le_trans (hwt'.layout.bounds sl.toNat hsl_lt) hw_le
    · exact Nat.le_trans (hwt'.layout.bounds sl.toNat hsl_lt) hw_le
  have hslice0 : if h.dense_mode = 0#64 then
        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk sl.toNat
          (watchOff vs.watch_vec sl.toNat) (watchSize vs.watch_vec sl.toNat)
      else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
          sl.toNat (watchOff vs.watch_vec sl.toNat) (watchSize vs.watch_vec sl.toNat) := by
    have hwt' := hwt; unfold ModeWatchesInv at hwt'; split at hwt'
    · simpa [*] using hwt'.slices sl.toNat hsl_lt
    · simpa [*] using hwt'.slices sl.toNat hsl_lt
  let off := (vs.watch_vec[2 * sl.toNat]'(by omega)).setWidth 64
  let wsz := (vs.watch_vec[2 * sl.toNat + 1]'(by omega)).setWidth 64
  have hoff_eq : off.toNat = watchOff vs.watch_vec sl.toNat := by
    dsimp only [off]; unfold watchOff
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hwsz_eq : wsz.toNat = watchSize vs.watch_vec sl.toNat := by
    dsimp only [wsz]; unfold watchSize
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hend_eq : (off + wsz).toNat = off.toNat + wsz.toNat := by
    rw [BitVec.toNat_add, hoff_eq, hwsz_eq]; exact Nat.mod_eq_of_lt (by omega)
  unfold hck_watchScanExpr
  dsimp only [hckL1, hckL2, hckCmp32, hckCmp64, hckLd32Idx, hckLd32, hckLd32Off,
    hckLdWvec, hckLd8, hckSgn0, hckLmNe0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_break_group (brkTs := [.bool, i64]) (lpTs := [i64])
          (fun (res', _, ()) mb => mb = mj ∧
            (res' = true → (cnfOfClauses F_cur).EntailsClause
              (cnfClause (hckUnass vs.tmp_lits k.toNat))))
          (fun rem (p, ()) mp => mp = mj ∧ off.toNat ≤ p.toNat ∧ p.toNat ≤ (off + wsz).toNat ∧
            p.toNat + rem = (off + wsz).toNat ∧
            (if h.dense_mode = 0#64 then
              WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
                sl.toNat p.toNat rem
             else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
                sl.toNat p.toNat rem)) ?_ ?_ ?_
        · rintro _ ⟨res', _, ⟨⟩⟩ mb ⟨rfl, hrb⟩
          rw [Blocks.get_here]; exact hJ3 res' _ ⟨rfl, hrb⟩
        · rintro Bp Lp rem ⟨p, ⟨⟩⟩ mp hBp hLp ⟨hmp, hp_lo, hp_hi, hrm_eq, hslice⟩
          subst mp; rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hp_lt : p.toNat < (off + wsz).toNat := by
                  dsimp only [off, wsz, sl]; rw [hend_eq]
                  exact ‹_›
                have hrem_pos : 0 < rem := by omega
                obtain ⟨w0, hw0_get, hpop⟩ := cg_slice_pop_step hslice hrem_pos
                have hp_w : p.toNat < vs.watch_stk.length := by omega
                have hw0_eq : vs.watch_stk[p.toNat]'hp_w = w0 := by
                  rw [List.getElem?_eq_getElem hp_w] at hw0_get; exact Option.some.inj hw0_get
                have hp1 : (p + 1).toNat = p.toNat + 1 := by bv_alg
                refine wp_join_group (ts := [.bool, i64])
                  (fun (_, p_nx, ()) mn => mn = mj ∧ p.toNat < p_nx.toNat ∧
                    p_nx.toNat ≤ (off + wsz).toNat ∧
                    ∃ rm', p_nx.toNat + rm' = (off + wsz).toNat ∧
                      (if h.dense_mode = 0#64 then
                        WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
                          sl.toNat p_nx.toNat rm'
                       else DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat
                          vs.arena vs.watch_stk sl.toNat p_nx.toNat rm'))
                  (fun _ ⟨_, p_nx, ⟨⟩⟩ mn ⟨hm_eq, hpg, hpl, rm', hrm', hsn⟩ => by
                    rw [hm_eq, Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          exact hLp rm' (p_nx, ()) mj (by omega) ⟨rfl, by omega, hpl, hrm', hsn⟩) ?_
                intro Jp hJp
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hb_ne : ¬ (vs.watch_stk[p.toNat]'hp_w &&& 0x80000000#32) = 0#32 := ‹_›
                      rcases hpop with ⟨hf_ne, hent_bin, hrest⟩ | ⟨hf0, _⟩
                      · let other := vs.watch_stk[p.toNat]'hp_w &&& 0x7FFFFFFF#32
                        have hmod_other : other.toNat =
                            (vs.watch_stk[p.toNat]'hp_w).toNat % 2 ^ 31 := by
                          dsimp only [other]
                          rw [BitVec.toNat_and,
                            show (0x7FFFFFFF#32 : BitVec 32).toNat = 2 ^ 31 - 1 from rfl,
                            Nat.and_two_pow_sub_one_eq_mod]
                        refine wp_join_group (ts := [.bool]) (fun (_, ()) mn => mn = mj)
                          (fun _ ⟨_, ⟨⟩⟩ mn hm_eq => by
                            subst mn; rw [Blocks.get_here]; dsimp only
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  refine ⟨rfl, by rw [hp1]; omega, by rw [hp1]; omega,
                                    rem - 1, by rw [hp1]; omega, by rwa [hp1]⟩) ?_
                        intro Jc hJc
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hol_lt : (vs.watch_stk[p.toNat]'hp_w).toNat % 2 ^ 31 <
                                  nlits.toNat := by assumption
                              have hoth_lt : other.toNat < 2 * h.cur_vars.toNat := by
                                rw [← hnlits, hmod_other]; exact hol_lt
                              have hoth_v : other.toNat < vs.values.length := by omega
                              have hdom_o : vs.values[other.toNat]'hoth_v = 0#8 ∨
                                  vs.values[other.toNat]'hoth_v = 1#8 ∨
                                  vs.values[other.toNat]'hoth_v = 0xFF#8 := by
                                have := hvdom other.toNat hoth_lt
                                rwa [List.getElem?_eq_getElem hoth_v, Option.getD_some] at this
                              have hslt_nat : (vs.watch_stk[p.toNat]'hp_w).toNat % 2 ^ 31 <
                                  vs.values.length := hmod_other ▸ hoth_v
                              have hslt_raw : (BitVec.signExtend 32
                                  (vs.values[(vs.watch_stk[p.toNat]'hp_w).toNat %
                                    2 ^ 31]'hslt_nat)).slt 0#32 = true := by assumption
                              have hslt : (BitVec.signExtend 32
                                  (vs.values[other.toNat]'hoth_v)).slt 0#32 = true := by
                                have heq : vs.values[other.toNat]'hoth_v =
                                    vs.values[(vs.watch_stk[p.toNat]'hp_w).toNat %
                                      2 ^ 31]'hslt_nat := by
                                  simp only [hmod_other]
                                rw [heq]; exact hslt_raw
                              have hv_ff : vs.values[other.toNat]?.getD 0#8 = 0xFF#8 := by
                                rw [List.getElem?_eq_getElem hoth_v, Option.getD_some]
                                exact hck_bv8_eqff_of_sext_slt0 hdom_o hslt
                              refine ⟨rfl, fun _ => ?_⟩
                              exact hck_bin_subsumes_false_unass hvf hoth_lt
                                (by dsimp only [other]; rw [hw0_eq]; exact hent_bin)
                                hsl_in (Or.inl hv_ff)
                          · ftactic =>
                              have hol_lt : (vs.watch_stk[p.toNat]'hp_w).toNat % 2 ^ 31 <
                                  nlits.toNat := by assumption
                              have hoth_lt : other.toNat < 2 * h.cur_vars.toNat := by
                                rw [← hnlits, hmod_other]; exact hol_lt
                              have hoth_lm : other.toNat < lm.length := by omega
                              have hlm_mod : (vs.watch_stk[p.toNat]'hp_w).toNat % 2 ^ 31 <
                                  lm.length := hmod_other ▸ hoth_lm
                              have hne0_lm : BitVec.setWidth 32
                                  (lm[(vs.watch_stk[p.toNat]'hp_w).toNat %
                                    2 ^ 31]'hlm_mod) ≠ 0#32 := by
                                assumption
                              have hoth_in : other.toNat ∈ hckUnass vs.tmp_lits k.toNat := by
                                refine hck_unass_mem_of_litMark_ne0 hcv_le hmk hagree hoth_lt ?_
                                intro h0
                                rw [List.getElem?_eq_getElem hoth_lm, Option.getD_some] at h0
                                apply hne0_lm
                                have heq : lm[(vs.watch_stk[p.toNat]'hp_w).toNat % 2 ^ 31]'hlm_mod =
                                    lm[other.toNat]'hoth_lm := by
                                  simp only [hmod_other]
                                rw [heq, h0]; rfl
                              refine ⟨rfl, fun _ => ?_⟩
                              exact hck_bin_subsumes_false_unass hvf hoth_lt
                                (by dsimp only [other]; rw [hw0_eq]; exact hent_bin)
                                hsl_in (Or.inr hoth_in)
                          · ftactic => rfl
                          · ftactic => rfl
                          · ftactic => rfl
                      · exfalso; apply hb_ne; rw [hw0_eq]; exact hf0
                  · ftactic =>
                      have hb_eq0 : (vs.watch_stk[p.toNat]'hp_w &&& 0x80000000#32) = 0#32 := ‹_›
                      rcases hpop with ⟨hf_ne, _⟩ | ⟨_, hrem2, _, _, _, hrest⟩
                      · exfalso; exact hf_ne (hw0_eq ▸ hb_eq0)
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have h_lt64 : p.toNat + 2 < 2 ^ 64 := by
                                have := (off + wsz).isLt; omega
                              have hp11 : (p + 1 + 1).toNat = p.toNat + 2 := by
                                have h1 : (p + 1).toNat = p.toNat + 1 := hp1
                                rw [BitVec.toNat_add, h1]
                                exact Nat.mod_eq_of_lt h_lt64
                              exact ⟨rfl, by rw [hp11]; omega, by rw [hp11]; omega,
                                rem - 2, by rw [hp11]; omega, by rwa [hp11]⟩
            · ftactic => exact ⟨rfl, hres⟩
        · intro _ Lp _ hLp
          exact hLp wsz.toNat (off, ()) mj
            ⟨rfl, Nat.le_refl _, by omega, by omega, by rwa [hoff_eq, hwsz_eq]⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
