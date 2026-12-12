/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_arena
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_substitute_literal
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPreludeSyntax

/-!
# Shared Helpers & Callee Wrappers for Equivalent-Literal Substitution (`Proofs.Sweep.SubstHelpers`)

Small-footprint `ArrSet` helpers and callee wrappers for V2 sweep substitution over the 25-array
`sweepElsArArrs` footprint and `SweepDenseInvExceptL`:
1. Pure `BitVec`, list, `LitEquiv` / CNF, arena same-length rewrite, and `DenseWatchSliceOk` /
   `DenseWatchesExceptL` helpers.
2. `ElsState` invariant package (`SweepDenseInvExceptL`, `repr_eq`, `lm_eq`, `gu_other`, `refs`)
   and pure transitions.
3. Small-footprint `ArrSet` carving/merging callee wrappers for `kissat_assign_unit`,
   `kissat_forward_mark_removed_clause`, `kissat_mark_added_literal`, `kissat_push_watch`
   (bin/occ on `SweepDenseInvExceptL` and `SweepDenseInvW`), and `kissat_sweep_substitute_arena`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 1. Pure `BitVec`, List & `LitEquiv` / CNF Helpers -/

private theorem els_xor1_lt {x n : Nat} (hx : x < 2 * n) : x ^^^ 1 < 2 * n := by
  have hdiv : (x ^^^ 1) / 2 = x / 2 := nat_xor1_div2 x
  omega

public theorem els_bv32_and_hi_zero {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x80000000#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (x.toNat &&& 2 ^ 31) = 0
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hk : k = 31
  · subst hk; simp [Nat.testBit_lt_two_pow hx]
  · simp [decide_eq_false (Ne.symm hk)]

public theorem els_bv32_bin_word_props {x : BitVec 32} (hx : x.toNat < 2 ^ 30) :
    let w := (x &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    (w &&& 0x80000000#32) ≠ 0#32 ∧ w ≠ 0xFFFFFFFF#32 ∧
    (w &&& 0x7FFFFFFF#32).toNat = x.toNat := by
  have hmask : (x &&& 0x7FFFFFFF#32) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (x.toNat &&& (2 ^ 31 - 1)) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hor_nat : (x ||| 0x80000000#32).toNat = x.toNat + 2 ^ 31 := by
    rw [BitVec.toNat_or]
    change (x.toNat ||| 2 ^ 31) = x.toNat + 2 ^ 31
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : k < 31
    · have hne : decide (31 = k) = false := decide_eq_false (by omega)
      rw [hne, Bool.or_false]
      have hdiv : (x.toNat + 2 ^ 31) / 2 ^ k = x.toNat / 2 ^ k + 2 ^ (31 - k) := by
        have hpow : 2 ^ 31 = 2 ^ (31 - k) * 2 ^ k := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have h2 : 2 ^ (31 - k) % 2 = 0 := by
        have : 1 ≤ 31 - k := by omega
        obtain ⟨m, hm⟩ : ∃ m, 31 - k = m + 1 := ⟨31 - k - 1, by omega⟩
        rw [hm, Nat.pow_succ]; omega
      have hmod : (x.toNat / 2 ^ k + 2 ^ (31 - k)) % 2 = (x.toNat / 2 ^ k) % 2 := by omega
      simp [hmod]
    · by_cases h31 : k = 31
      · subst h31; simp only [decide_true, Bool.or_true]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : (x.toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
        simp [this]
      · have hgt : 31 < k := by omega
        have hne : decide (31 = k) = false := decide_eq_false (by omega)
        have hlt2k : x.toNat + 2 ^ 31 < 2 ^ k := by
          have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [hne, Bool.or_false, Nat.testBit_lt_two_pow (by omega),
          Nat.testBit_lt_two_pow hlt2k]
  have hand_mask : ((x ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = x.toNat := by
    rw [BitVec.toNat_and, hor_nat]
    change ((x.toNat + 2 ^ 31) &&& (2 ^ 31 - 1)) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨?_, ?_, ?_⟩
  · change (((x &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32
    rw [hmask]; intro h0
    have h1 := congrArg (fun b : BitVec 32 => b.toNat.testBit 31) h0
    rw [BitVec.toNat_and, hor_nat, Nat.testBit_and] at h1
    have ht1 : (x.toNat + 2 ^ 31).testBit 31 = true := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : (x.toNat + 2 ^ 31) / 2 ^ 31 = 1 := by omega
      simp [this]
    have ht2 : (0x80000000#32 : BitVec 32).toNat.testBit 31 = true := by decide
    rw [ht1, ht2] at h1; simp at h1
  · change ((x &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32
    rw [hmask]; intro hff
    have h1 := congrArg BitVec.toNat hff
    rw [hor_nat] at h1
    have : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
    omega
  · change (((x &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat = x.toNat
    rw [hmask]; exact hand_mask

public theorem els_list_take_set_succ {α : Type _} (xs : List α) {n : Nat} (hn : n < xs.length)
    (x : α) : (xs.set n x).take (n + 1) = xs.take n ++ [x] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro i hi1 _
    simp only [List.length_take, List.length_set] at hi1
    rw [List.getElem_take]
    by_cases hin : i < n
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    · have hie : i = n := by omega
      subst hie
      rw [List.getElem_set_self (by rw [List.length_set]; exact hn),
        List.getElem_append_right (by rw [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn)]

public theorem els_entails_clause_subst {f : CNF Nat} {cs cs' : List Nat}
    (hmap : ∀ l ∈ cs, ∃ l' ∈ cs', LitEquiv f l l')
    (hc : f.EntailsClause (cnfClause cs)) : f.EntailsClause (cnfClause cs') := by
  rw [CNF.entails_clause_def] at hc ⊢
  intro α hα
  have h1 := (clauseEvalVal_iff α _).mpr (hc α hα)
  rw [← clauseEvalVal_iff]; rw [clauseEvalVal, List.any_eq_true] at h1 ⊢
  obtain ⟨l, hl, hsat⟩ := h1; obtain ⟨l', hl', heq⟩ := hmap l hl
  exact ⟨l', hl', by rw [← litEquiv_iff_eval.mp heq α hα]; exact hsat⟩

public theorem els_entails_bin_subst {f : CNF Nat} {a b a' b' : Nat}
    (ha : LitEquiv f a a') (hb : LitEquiv f b b')
    (hc : f.EntailsClause (cnfClause [a, b])) : f.EntailsClause (cnfClause [a', b']) :=
  els_entails_clause_subst (fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨a', by simp, ha⟩
    · exact ⟨b', by simp, hb⟩) hc

public theorem els_entails_unit_of_dup {f : CNF Nat} {a : Nat}
    (hc : f.EntailsClause (cnfClause [a, a])) : f.EntailsClause (cnfClause [a]) :=
  els_entails_clause_subst (fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | hl <;> exact ⟨a, by simp, hl ▸ litEquiv_refl f a⟩) hc

public theorem els_entails_clause_subst_or_false {f : CNF Nat} {cs cs' : List Nat}
    (hmap : ∀ l ∈ cs, (∃ l' ∈ cs', LitEquiv f l l') ∨ f.EntailsClause (cnfClause [l ^^^ 1]))
    (hc : f.EntailsClause (cnfClause cs)) : f.EntailsClause (cnfClause cs') := by
  rw [CNF.entails_clause_def] at hc ⊢
  intro α hα
  have h1 := (clauseEvalVal_iff α _).mpr (hc α hα)
  rw [← clauseEvalVal_iff]; rw [clauseEvalVal, List.any_eq_true] at h1 ⊢
  obtain ⟨l, hl, hsat⟩ := h1
  rcases hmap l hl with ⟨l', hl', heq⟩ | hfalse
  · exact ⟨l', hl', by rw [← litEquiv_iff_eval.mp heq α hα]; exact hsat⟩
  · have hf := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hfalse α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false,
      show l ^^^ 1 = litNeg l from rfl, evalLitVal_litNeg, hsat] at hf
    cases hf

/-! ## 2. `SweepDenseInvExceptL`, `DenseWatchesExceptL` & Arena Helpers -/

public theorem sweepDenseInvW_to_exceptL {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hd : SweepDenseInvW F0 F_cur h vs) (skipL : Nat) :
    SweepDenseInvExceptL F0 F_cur h vs skipL := by
  have hdm := hd.dense_nz
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hmw := hd.witness.watches; simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw; exact hmw
  exact
    { trail_ok := coreWitnessInv_to_clauseTrailOk hd.witness
      cur_level_zero := hd.cur_level_zero
      arena := hd.witness.arena
      watches := ⟨hdw.layout, fun j hj _ => hdw.slices j hj⟩
      srch_ok := hd.witness.srch_ok
      lit_marks_clear := hd.lit_marks_clear
      arena_nodup := hd.arena_nodup
      dense_nz := hdm }

public theorem sweepDenseInvExceptL_to_denseInvW {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {skipL : Nat}
    (he : SweepDenseInvExceptL F0 F_cur h vs skipL)
    (hsl : skipL < 2 * h.cur_vars.toNat →
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk skipL
        (watchOff vs.watch_vec skipL) (watchSize vs.watch_vec skipL)) :
    SweepDenseInvW F0 F_cur h vs := by
  have hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk :=
    ⟨he.watches.layout, fun j hj => by
      by_cases hjs : j = skipL
      · subst hjs; exact hsl hj
      · exact he.watches.slices j hj hjs⟩
  have hmw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk := by
    simp only [ModeWatchesInv, he.dense_nz, ↓reduceIte]; exact hdw
  exact
    { witness := coreWitnessInv_of_clauseTrailOk_lvl0 he.trail_ok he.cur_level_zero
        he.arena hmw he.srch_ok
      cur_level_zero := he.cur_level_zero
      lit_marks_clear := he.lit_marks_clear
      arena_nodup := he.arena_nodup
      dense_nz := he.dense_nz }

public theorem sweepDenseInvExceptL_unsat_of_inconsistent {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {skipL : Nat}
    (he : SweepDenseInvExceptL F0 F_cur h vs skipL) (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  he.trail_ok.ext_sound.2 (he.trail_ok.inconsistent_sound hinc)

public theorem els_exceptL_vals_false_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {skipL l : Nat}
    (he : SweepDenseInvExceptL F0 F_cur h vs skipL)
    (hl : l < 2 * h.cur_vars.toNat) (hf : vs.values[l]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]) := by
  have h1 : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (he.trail_ok.vals_neg_iff l hl).mp hf
  have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := els_xor1_lt hl
  have hlv := he.trail_ok.vals_lvl_le (l ^^^ 1) hl1 h1
  rw [he.cur_level_zero] at hlv
  exact he.trail_ok.vals_level0_sound (l ^^^ 1) hl1 h1 (by simpa using hlv)

public theorem clauseTrailOk_congr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (ht : ClauseTrailOk F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hcl : h'.cur_level = h.cur_level)
    (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) : ClauseTrailOk F0 F_cur h' vs' :=
  { ext_sound := hcv ▸ ht.ext_sound
    inconsistent_sound := hinc
    cur_level_le := hcl ▸ hte ▸ ht.cur_level_le
    trail_lits_lt := hte ▸ hcv ▸ htr ▸ ht.trail_lits_lt
    trail_vars_nodup := hte ▸ htr ▸ ht.trail_vars_nodup
    vals_domain := hcv ▸ hva ▸ ht.vals_domain
    vals_neg_iff := hcv ▸ hva ▸ ht.vals_neg_iff
    trail_vals_true := hte ▸ htr ▸ hva ▸ ht.trail_vals_true
    vals_pos_on_trail := hcv ▸ hte ▸ hva ▸ hlv ▸ htr ▸ ht.vals_pos_on_trail
    vals_lvl_le := hcv ▸ hva ▸ hlv ▸ hcl ▸ ht.vals_lvl_le
    dec_earliest := hte ▸ hlv ▸ hrs ▸ htr ▸ ht.dec_earliest
    levels_inhabited := hcl ▸ hte ▸ hlv ▸ htr ▸ ht.levels_inhabited
    vals_level0_sound := hcv ▸ hva ▸ hlv ▸ ht.vals_level0_sound
    trail_pos_inv := hte ▸ htr ▸ htp ▸ ht.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hva ▸ hlv ▸ hrs ▸ ht.vals_level0_rsn_none
    frame_trail_lt := hcl ▸ hte ▸ hft ▸ ht.frame_trail_lt
    frame_trail_mono := hcl ▸ hft ▸ ht.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hft ▸ hlv ▸ htr ▸ ht.frame_trail_before_lt }

public theorem els_exceptL_congr {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (he : SweepDenseInvExceptL F0 F_cur h vs skipL)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hdm : h'.dense_mode = h.dense_mode)
    (hcl0 : h'.cur_level = 0#64) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level) (hrs : vs'.reason = vs.reason)
    (htr : vs'.trail = vs.trail) (htp : vs'.trail_pos = vs.trail_pos)
    (hft : vs'.frame_trail = vs.frame_trail) (har : vs'.arena = vs.arena)
    (hwv : vs'.watch_vec = vs.watch_vec) (hws : vs'.watch_stk = vs.watch_stk)
    (hlm : ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) :
    SweepDenseInvExceptL F0 F_cur h' vs' skipL :=
  { trail_ok :=
      { ext_sound := hcv ▸ he.trail_ok.ext_sound
        inconsistent_sound := hinc
        cur_level_le := by rw [hcl0, hte]; exact Nat.zero_le _
        trail_lits_lt := hte ▸ hcv ▸ htr ▸ he.trail_ok.trail_lits_lt
        trail_vars_nodup := hte ▸ htr ▸ he.trail_ok.trail_vars_nodup
        vals_domain := hcv ▸ hva ▸ he.trail_ok.vals_domain
        vals_neg_iff := hcv ▸ hva ▸ he.trail_ok.vals_neg_iff
        trail_vals_true := hte ▸ htr ▸ hva ▸ he.trail_ok.trail_vals_true
        vals_pos_on_trail := hcv ▸ hte ▸ hva ▸ hlv ▸ htr ▸ he.trail_ok.vals_pos_on_trail
        vals_lvl_le := by
          rw [hcv, hva, hlv, hcl0]
          simpa only [he.cur_level_zero] using he.trail_ok.vals_lvl_le
        dec_earliest := hte ▸ hlv ▸ hrs ▸ htr ▸ he.trail_ok.dec_earliest
        levels_inhabited := fun L h1 h2 => by rw [hcl0] at h2; simp at h2; omega
        vals_level0_sound := hcv ▸ hva ▸ hlv ▸ he.trail_ok.vals_level0_sound
        trail_pos_inv := hte ▸ htr ▸ htp ▸ he.trail_ok.trail_pos_inv
        vals_level0_rsn_none := hcv ▸ hva ▸ hlv ▸ hrs ▸ he.trail_ok.vals_level0_rsn_none
        frame_trail_lt := by
          intro d hd; rw [hcl0] at hd; rw [hte, hft]
          exact he.trail_ok.frame_trail_lt d (by rw [he.cur_level_zero]; exact hd)
        frame_trail_mono := by
          intro a b hab hb; rw [hcl0] at hb; rw [hft]
          exact he.trail_ok.frame_trail_mono a b hab (by rw [he.cur_level_zero]; exact hb)
        frame_trail_before_lt := by
          intro L h1 h2; rw [hcl0] at h2; simp at h2; omega }
    cur_level_zero := hcl0
    arena := hcv ▸ hal ▸ har ▸ he.arena
    watches := hcv ▸ hal ▸ hwl ▸ har ▸ hwv ▸ hws ▸ he.watches
    srch_ok := hal ▸ har ▸ he.srch_ok
    lit_marks_clear := hlm
    arena_nodup := hal ▸ har ▸ he.arena_nodup
    dense_nz := hdm ▸ he.dense_nz }

private theorem denseWatchesExceptL_with_refs {F_cur : List (List Nat)} {cv al wl skipL : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (hw : DenseWatchesExceptL F_cur cv al wl ar wvec wstk skipL)
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al) :
    DenseWatchesExceptL F_cur cv al wl ar' wvec wstk skipL := by
  have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  exact ⟨hw.layout, fun l hl hne =>
    denseWatchSliceOk_mono hent (Nat.le_refl _) href (fun _ _ => rfl) (hw.slices l hl hne)⟩

/-- Replacing any single binary watch entry `(ow & PW_LIT_MASK) == oldL` inside a
`DenseWatchSliceOk` with `(newL & PW_LIT_MASK) | PW_BIN_FLAG` (under `LitEquiv F_cur oldL newL`)
preserves `DenseWatchSliceOk`. Works at ANY index `idx` (even inside `skipL`!). -/
public theorem denseWatchSliceOk_replace_bin_at {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem idx : Nat} {oldL newL : BitVec 32}
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem)
    (hnew_lt : newL.toNat < 2 * cv) (hnew30 : newL.toNat < 2 ^ 30)
    (heqv : LitEquiv (cnfOfClauses F_cur) oldL.toNat newL.toNat)
    (hidx_bin : ∀ ow, wstk[idx]? = some ow →
      (ow &&& 0x80000000#32) ≠ 0#32 ∧ (ow &&& 0x7FFFFFFF#32) = oldL) :
    let newW := (newL &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    DenseWatchSliceOk F_cur cv al ar (wstk.set idx newW) lit p rem := by
  intro newW
  obtain ⟨hnb, hne, hpay⟩ := els_bv32_bin_word_props hnew30
  induction hslice with
  | empty => exact .empty
  | @bin p rem w0 hp hf hns hlt hent _ ih =>
    by_cases hpi : p = idx
    · subst hpi
      obtain ⟨_, hold⟩ := hidx_bin w0 hp
      have hp_lt : p < wstk.length := by
        cases h : wstk[p]? with
        | none => rw [h] at hp; cases hp
        | some _ => exact (List.getElem?_eq_some_iff.mp h).1
      have hent' : (cnfOfClauses F_cur).EntailsClause
          (cnfClause [lit, (newW &&& 0x7FFFFFFF#32).toNat]) := by
        rw [hpay]; rw [hold] at hent
        exact els_entails_bin_subst (litEquiv_refl _ _) heqv hent
      exact .bin (List.getElem?_set_self hp_lt) hnb hne (by rw [hpay]; exact hnew_lt) hent' ih
    · exact .bin (by rw [List.getElem?_set_ne (Ne.symm hpi)]; exact hp) hf hns hlt hent ih
  | @occ p rem w0 cref hp1 hp2 hf hsz3 hcr_lt href _ ih =>
    have hpi1 : p ≠ idx := fun h => by subst h; exact (hidx_bin w0 hp1).1 hf
    have hpi2 : p + 1 ≠ idx := fun h => by
      subst h; exact (hidx_bin cref hp2).1 (els_bv32_and_hi_zero hcr_lt)
    exact .occ (by rw [List.getElem?_set_ne (Ne.symm hpi1)]; exact hp1)
      (by rw [List.getElem?_set_ne (Ne.symm hpi2)]; exact hp2) hf hsz3 hcr_lt href ih

/-- Replacing a single word in `wstk` with a non-sentinel word preserves `WatchStackLayout`. -/
private theorem watchStackLayout_set_ne_sent {cv wlen idx : Nat} {wvec wstk : List (BitVec 32)}
    {w : BitVec 32} (hlay : WatchStackLayout cv wlen wvec wstk) (hne : w ≠ 0xFFFFFFFF#32) :
    WatchStackLayout cv wlen wvec (wstk.set idx w) := by
  refine ⟨hlay.bounds, hlay.pos_off, hlay.disjoint, fun l hl k hk => ?_⟩
  by_cases hEq : watchOff wvec l + k = idx
  · rw [hEq]
    by_cases hlt : idx < wstk.length
    · rw [List.getElem?_set_self hlt]; simpa using hne
    · rw [List.getElem?_eq_none (by simp; omega)]; simp
  · rw [List.getElem?_set_ne (Ne.symm hEq)]; exact hlay.no_sentinel l hl k hk

/-- Compacting literal `ot`'s watch slice (`ot ≠ skipL`) in-place preserves `DenseWatchesExceptL`
and preserves `skipL`'s watch size and slice contents verbatim. -/
private theorem denseWatchesExceptL_compact_other {F_cur : List (List Nat)}
    {cv al wlen skipL ot newSz : Nat} {ar wvec wstk wstk' : List (BitVec 32)}
    (hw : DenseWatchesExceptL F_cur cv al wlen ar wvec wstk skipL)
    (hot : ot < 2 * cv) (hne_skip : ot ≠ skipL) (h2o1 : 2 * ot + 1 < wvec.length)
    (hle_sz : newSz ≤ watchSize wvec ot)
    (hout : ∀ idx, idx < watchOff wvec ot ∨ watchOff wvec ot + watchSize wvec ot ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hsl' : DenseWatchSliceOk F_cur cv al ar wstk' ot (watchOff wvec ot) newSz) :
    let wvec' := wvec.set (2 * ot + 1) (BitVec.ofNat 32 newSz)
    DenseWatchesExceptL F_cur cv al wlen ar wvec' wstk' skipL ∧
    watchSize wvec' skipL = watchSize wvec skipL ∧
    (skipL < 2 * cv → ∀ k < watchSize wvec skipL,
      wstk'[watchOff wvec' skipL + k]? = wstk[watchOff wvec skipL + k]?) := by
  intro wvec'
  have hnsz32 : newSz < 2 ^ 32 := by
    have : watchSize wvec ot < 2 ^ 32 := (wvec[2 * ot + 1]?.getD 0#32).isLt; omega
  have hlay' := watchStackLayout_shrink_slice hw.layout hot h2o1 hle_sz hnsz32 hout
    (fun k hk => denseWatchSliceOk_ne_sentinel hsl' k hk)
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
  have hsz_ne : ∀ j, j ≠ ot → watchSize wvec' j = watchSize wvec j := fun j hj => by
    unfold watchSize; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
  have hsz_self : watchSize wvec' ot = newSz := by
    unfold watchSize; dsimp only [wvec']
    rw [List.getElem?_set_self h2o1, Option.getD_some, bv32_ofNat_toNat hnsz32]
  have hpres_ne : ∀ j < 2 * cv, j ≠ ot → ∀ k < watchSize wvec j,
      wstk'[watchOff wvec j + k]? = wstk[watchOff wvec j + k]? := fun j hj hjo k hk => by
    by_cases hsz0 : watchSize wvec ot = 0
    · exact hout (watchOff wvec j + k) (by omega)
    · have hdisj := hw.layout.disjoint j ot hj hot hjo (by omega) (by omega)
      exact hout (watchOff wvec j + k) (by omega)
  refine ⟨⟨hlay', fun j hj hjs => ?_⟩, hsz_ne skipL (Ne.symm hne_skip), fun hsk k hk => ?_⟩
  · rw [hoff_eq j]
    by_cases hjo : j = ot
    · subst hjo; rw [hsz_self]; exact hsl'
    · rw [hsz_ne j hjo]
      exact denseWatchSliceOk_relocate (hpres_ne j hj hjo) (hw.slices j hj hjs)
  · rw [hoff_eq skipL]; exact hpres_ne skipL hsk (Ne.symm hne_skip) k hk

/-- Pushing a binary watch onto `lit ≠ skipL` preserves `DenseWatchesExceptL` and preserves
`skipL`'s watch size and slice contents verbatim. -/
public theorem denseWatchesExceptL_of_push_bin {F_cur : List (List Nat)} {cv al wl wl' skipL : Nat}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit w0 : BitVec 32} {ok : Bool}
    (hw : DenseWatchesExceptL F_cur cv al wl ar wvec wstk skipL)
    (hne_skip : lit.toNat ≠ skipL) (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (htrue : ok = true →
      lit.toNat < 2 * cv ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 1 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0)
    (hfalse : ok = false →
      lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat])) :
    DenseWatchesExceptL F_cur cv al wl' ar wvec' wstk' skipL := by
  refine ⟨hlay', fun l hl hls => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hcpy⟩ := hfalse rfl hl
      rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices _ hl hne_skip)
    | true =>
      obtain ⟨_, hsz, hcpy, hw0⟩ := htrue rfl
      rw [hsz]
      exact denseWatchSliceOk_append_bin hcpy (hw.slices _ hl hne_skip) hw0 hbin hne hlt hent
  · obtain ⟨hsz, hcpy⟩ := hoth l hl hll
    rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices l hl hls)

/-- Pushing a 2-word occurrence watch onto `lit ≠ skipL` preserves `DenseWatchesExceptL`. -/
public theorem denseWatchesExceptL_of_push_occ {F_cur : List (List Nat)} {cv al wl wl' skipL : Nat}
    {ar wvec wstk wvec' wstk' : List (BitVec 32)} {lit w0 cref : BitVec 32} {ok : Bool}
    (hw : DenseWatchesExceptL F_cur cv al wl ar wvec wstk skipL)
    (hne_skip : lit.toNat ≠ skipL) (hlay' : WatchStackLayout cv wl' wvec' wstk')
    (hoth : ∀ l < 2 * cv, l ≠ lit.toNat →
      watchSize wvec' l = watchSize wvec l ∧
      ∀ k < watchSize wvec l, wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (htrue : ok = true →
      lit.toNat < 2 * cv ∧
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat + 2 ∧
      (∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?) ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat]? = some w0 ∧
      wstk'[watchOff wvec' lit.toNat + watchSize wvec lit.toNat + 1]? = some cref)
    (hfalse : ok = false →
      lit.toNat < 2 * cv →
      watchSize wvec' lit.toNat = watchSize wvec lit.toNat ∧
      ∀ k < watchSize wvec lit.toNat,
        wstk'[watchOff wvec' lit.toNat + k]? = wstk[watchOff wvec lit.toNat + k]?)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hsz3 : 3 ≤ w0.toNat)
    (hcr_lt : cref.toNat < 0x80000000) (href : cref.toNat ∈ arenaClauseRefs ar al) :
    DenseWatchesExceptL F_cur cv al wl' ar wvec' wstk' skipL := by
  refine ⟨hlay', fun l hl hls => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hcpy⟩ := hfalse rfl hl
      rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices _ hl hne_skip)
    | true =>
      obtain ⟨_, hsz, hcpy, hw0, hw1⟩ := htrue rfl
      rw [hsz]
      exact denseWatchSliceOk_append_occ hcpy (hw.slices _ hl hne_skip) hw0 hw1 hnb hsz3 hcr_lt href
  · obtain ⟨hsz, hcpy⟩ := hoth l hl hll
    rw [hsz]; exact denseWatchSliceOk_relocate hcpy (hw.slices l hl hls)

public theorem arenaClausesInv_replaceSameLen {F_cur : List (List Nat)} {cv al cref : Nat}
    {ar ar' : List (BitVec 32)}
    (hal : al ≤ ar.length) (hlen' : ar'.length = ar.length)
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (href : cref ∈ arenaClauseRefs ar al)
    (hout : ∀ i, i < cref + 3 ∨ cref + 3 + arenaClauseSize ar cref ≤ i → ar'[i]? = ar[i]?)
    (hnew_lits_lt : ∀ l ∈ arenaClauseLits ar' cref, l < 2 * cv)
    (hnew_nd : ((arenaClauseLits ar' cref).map (· / 2)).Nodup)
    (hnew_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar' cref))) :
    ArenaClausesInv F_cur cv al ar' ∧
    ArenaVarsNodup al ar' ∧
    arenaClauseRefs ar' al = arenaClauseRefs ar al := by
  have hwf := ha.refs_wf cref href
  have hsz_self : arenaClauseSize ar' cref = arenaClauseSize ar cref := by
    unfold arenaClauseSize; rw [hout (cref + 2) (Or.inl (by omega))]
  have hgb_self : arenaClauseGarb ar' cref = arenaClauseGarb ar cref := by
    unfold arenaClauseGarb arenaHdr; rw [hout cref (Or.inl (by omega))]
  have hnext : ∀ r ∈ arenaClauseRefs ar al, arenaNextOff ar' al r = arenaNextOff ar al r := by
    intro r hr
    by_cases hrc : r = cref
    · subst hrc
      exact arenaNextOff_congr_block (hout r (Or.inl (by omega)))
        (hout (r + 2) (Or.inl (by omega))) fun k hk _ => hout k (Or.inr hk)
    · have hdisj := arenaRefs_disjoint hr href hrc
      have hwf_r := ha.refs_wf r hr
      exact arenaNextOff_congr_block
        (hout r (by omega)) (hout (r + 2) (by omega)) (fun k hk1 hk2 => hout k (by omega))
  have hrefs : arenaClauseRefs ar' al = arenaClauseRefs ar al := arenaClauseRefs_congr hnext
  have hoth : ∀ r ∈ arenaClauseRefs ar al, r ≠ cref →
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r := by
    intro r hr hrc
    have hdisj := arenaRefs_disjoint hr href hrc
    have hwf_r := ha.refs_wf r hr
    have hblk : ∀ i, r ≤ i → i < r + 3 + arenaClauseSize ar r → ar'[i]? = ar[i]? :=
      fun i hi1 hi2 => hout i (by omega)
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; rw [hblk (r + 2) (by omega) (by omega)]
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; rw [hblk r (by omega) (by omega)]
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r :=
      arenaClauseLits_eq_of_hold (by omega) (by rw [hlen', hsz]; omega) hsz
        fun k hk => hblk (r + 3 + k) (by omega) (by omega)
    exact ⟨hsz, hgb, hlits⟩
  refine ⟨⟨ha.len_ok, ?_, ?_, ?_, ?_⟩, ?_, hrefs⟩
  · intro r hr; rw [hrefs] at hr; rw [hnext r hr]
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_self]; exact hwf
    · rw [(hoth r hr hrc).1]; exact ha.refs_wf r hr
  · intro r hr hshr; rw [hrefs] at hr
    have hwf_r := ha.refs_wf r hr
    have hshr0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
      by_cases hrc : r = cref
      · subst hrc; unfold arenaHdr at hshr ⊢; rwa [hout r (Or.inl (by omega))] at hshr
      · have hdisj := arenaRefs_disjoint hr href hrc
        unfold arenaHdr at hshr ⊢; rwa [hout r (by omega)] at hshr
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hshr0
    obtain ⟨t0, ht01, ht02, hnxt0, hsent0⟩ :=
      arenaNextOff_hits_sentinel hwf_r.1 hshr0 ht1 ht2 hsent
    have ht_eq : ar'[t0]? = ar[t0]? := by
      by_cases hrc : r = cref
      · subst hrc; exact hout t0 (Or.inr ht01)
      · have hdisj := arenaRefs_disjoint hr href hrc; exact hout t0 (by omega)
    refine ⟨t0, ?_, by omega, by rw [ht_eq]; exact hsent0⟩
    by_cases hrc : r = cref
    · subst hrc; rw [hsz_self]; exact ht01
    · rw [(hoth r hr hrc).1]; exact ht01
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_lits_lt
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.lits_lt r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_ent
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact ha.entails r hr hng
  · intro r hr hng; rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst hrc; exact hnew_nd
    · obtain ⟨_, hgb, hlits⟩ := hoth r hr hrc
      rw [hgb] at hng; rw [hlits]; exact hnd r hr hng

/-! ## 3. `ElsState` Package & Transitions (`sweepElsArArrs`, `SweepDenseInvExceptL`) -/

/-- Unified invariant bundle for V2 substitution over `sweepElsArArrs` and
`SweepDenseInvExceptL F0 F_cur h vs skipL`. -/
public structure ElsState (F0 : CNF Nat) (F_cur : List (List Nat)) (skipL : Nat)
    (h0 : FullHdr) (vs0 : ArrVals) (h : FullHdr) (vs : ArrVals) : Prop where
  frame : SweepDenseFrame h0 h
  cur_vars : h.cur_vars = h0.cur_vars
  fuel : h.fuel = h0.fuel
  bounds : SweepHdrBounds h
  inv : SweepDenseInvExceptL F0 F_cur h vs skipL
  lens : ArrLensOk h sweepElsArArrs vs
  unowned : ∀ a, a ∉ sweepElsArArrs → vs a = vs0 a
  repr_eq : vs.repr = vs0.repr
  lm_eq : vs.lit_mark = vs0.lit_mark
  gu_other : ∀ i < 64, i ≠ 24 → i ≠ 25 → vs.glue_used[i]? = vs0.glue_used[i]?
  refs : arenaClauseRefs vs.arena h.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat

public theorem elsState_set_oom {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    (v : BitVec 64) : ElsState F0 F_cur skipL h0 vs0 (h.set_oom v) vs :=
  { frame := st.frame.trans (sweepDenseFrame_set_oom st.inv.cur_level_zero v)
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := sweepHdrBounds_set_oom st.bounds v
    inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := arrLensOk_congr_hdr rfl st.lens
    unowned := st.unowned
    repr_eq := st.repr_eq
    lm_eq := st.lm_eq
    gu_other := st.gu_other
    refs := st.refs }

public theorem elsState_set_num_binary {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    (v : BitVec 64) : ElsState F0 F_cur skipL h0 vs0 (h.set_num_binary v) vs :=
  { frame := st.frame.trans (sweepDenseFrame_set_num_binary st.inv.cur_level_zero v)
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := sweepHdrBounds_set_num_binary st.bounds v
    inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := arrLensOk_congr_hdr rfl st.lens
    unowned := st.unowned
    repr_eq := st.repr_eq
    lm_eq := st.lm_eq
    gu_other := st.gu_other
    refs := st.refs }

public theorem elsState_set_num_redundant {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    (v : BitVec 64) : ElsState F0 F_cur skipL h0 vs0 (h.set_num_redundant v) vs :=
  { frame := st.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      st.inv.cur_level_zero⟩
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := ⟨{ st.bounds.dense with max_vars_lt := st.bounds.dense.max_vars_lt },
      st.bounds.scratch_cap_lt, st.bounds.tmp_len_le, st.bounds.min_clr_len_le⟩
    inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := arrLensOk_congr_hdr rfl st.lens
    unowned := st.unowned
    repr_eq := st.repr_eq
    lm_eq := st.lm_eq
    gu_other := st.gu_other
    refs := st.refs }

public theorem elsState_set_num_irred {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    (v : BitVec 64) : ElsState F0 F_cur skipL h0 vs0 (h.set_num_irred v) vs :=
  { frame := st.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      st.inv.cur_level_zero⟩
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := ⟨{ st.bounds.dense with max_vars_lt := st.bounds.dense.max_vars_lt },
      st.bounds.scratch_cap_lt, st.bounds.tmp_len_le, st.bounds.min_clr_len_le⟩
    inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := arrLensOk_congr_hdr rfl st.lens
    unowned := st.unowned
    repr_eq := st.repr_eq
    lm_eq := st.lm_eq
    gu_other := st.gu_other
    refs := st.refs }

public theorem elsState_set_tmp {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    {tmp' : List (BitVec 32)} (hlen : tmp'.length = h.max_vars.toNat) :
    ElsState F0 F_cur skipL h0 vs0 h { vs with tmp_lits := tmp' } :=
  { frame := st.frame
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := st.bounds
    inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := by
      rw [show ({ vs with tmp_lits := tmp' } : ArrVals) = vs.set .tmp_lits tmp'
        from rfl]
      exact arrLensOk_set st.lens .tmp_lits tmp' hlen
    unowned := fun a ha => (st.unowned a ha).symm ▸ by
      have h1 : ({ vs with tmp_lits := tmp' } : ArrVals) a = vs a := by
        rw [show ({ vs with tmp_lits := tmp' } : ArrVals) = vs.set .tmp_lits tmp'
          from rfl]
        exact arrVals_get_set_ne_of_not_mem ha (by decide : .tmp_lits ∈ sweepElsArArrs) tmp'
      exact h1
    repr_eq := st.repr_eq
    lm_eq := st.lm_eq
    gu_other := st.gu_other
    refs := st.refs }

public theorem elsState_set_scr {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    {scr' : List (BitVec 32)} (hlen : scr'.length = h.scratch_cap.toNat) :
    ElsState F0 F_cur skipL h0 vs0 h { vs with scratch_buf := scr' } :=
  { frame := st.frame
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := st.bounds
    inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
      st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl st.inv.lit_marks_clear
    lens := by
      rw [show ({ vs with scratch_buf := scr' } : ArrVals) = vs.set .scratch_buf scr'
        from rfl]
      exact arrLensOk_set st.lens .scratch_buf scr' hlen
    unowned := fun a ha => (st.unowned a ha).symm ▸ by
      rw [show ({ vs with scratch_buf := scr' } : ArrVals) = vs.set .scratch_buf scr'
        from rfl]
      exact arrVals_get_set_ne_of_not_mem ha (by decide : .scratch_buf ∈ sweepElsArArrs) scr'
    repr_eq := st.repr_eq
    lm_eq := st.lm_eq
    gu_other := st.gu_other
    refs := st.refs }

public theorem elsState_markGarb {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    ElsState F0 F_cur skipL h0 vs0 (h.set_arena_garbage ag') { vs with arena := ar' } ∧
    arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat := by
  intro ar'
  have har_len : vs.arena.length = h.arena_cap.toNat := st.lens .arena (by decide)
  have hal : h.arena_len.toNat ≤ vs.arena.length := by
    have := st.bounds.dense.arena_len_le; omega
  obtain ⟨hrefs, ha', hnd', _, _⟩ := arenaClausesInv_markGarb hal st.inv.arena href
  have hwat' := denseWatchesExceptL_with_refs st.inv.watches (fun r hr => hrefs ▸ hr)
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' :=
    arenaLargeSrchOk_markGarb hal st.inv.arena href st.inv.srch_ok
  refine ⟨?_, hrefs⟩
  exact
    { frame := st.frame.trans (sweepDenseFrame_set_arena_garbage st.inv.cur_level_zero ag')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_arena_garbage st.bounds ag'
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
          cur_level_zero := st.inv.cur_level_zero
          arena := ha'
          watches := hwat'
          srch_ok := hsrch'
          lit_marks_clear := st.inv.lit_marks_clear
          arena_nodup := hnd' st.inv.arena_nodup
          dense_nz := st.inv.dense_nz }
      lens := by
        rw [show ({ vs with arena := ar' } : ArrVals) = vs.set .arena ar' from rfl]
        exact arrLensOk_congr_hdr rfl
          (arrLensOk_set st.lens .arena ar' (List.length_set.trans har_len))
      unowned := fun a ha => (st.unowned a ha).symm ▸ by
        rw [show ({ vs with arena := ar' } : ArrVals) = vs.set .arena ar' from rfl]
        exact arrVals_get_set_ne_of_not_mem ha (by decide : .arena ∈ sweepElsArArrs) ar'
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := hrefs.trans st.refs }

public theorem elsState_update_arena {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    {ar' : List (BitVec 32)} (har_len' : ar'.length = h.arena_cap.toNat)
    (ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar')
    (hnd' : ArenaVarsNodup h.arena_len.toNat ar')
    (hrefs : arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar') :
    ElsState F0 F_cur skipL h0 vs0 h { vs with arena := ar' } :=
  { frame := st.frame
    cur_vars := st.cur_vars
    fuel := st.fuel
    bounds := st.bounds
    inv :=
      { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
          st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
        cur_level_zero := st.inv.cur_level_zero
        arena := ha'
        watches := denseWatchesExceptL_with_refs st.inv.watches (fun r hr => hrefs ▸ hr)
        srch_ok := hsrch'
        lit_marks_clear := st.inv.lit_marks_clear
        arena_nodup := hnd'
        dense_nz := st.inv.dense_nz }
    lens := by
      rw [show ({ vs with arena := ar' } : ArrVals) = vs.set .arena ar' from rfl]
      exact arrLensOk_set st.lens .arena ar' har_len'
    unowned := fun a ha => (st.unowned a ha).symm ▸ by
      rw [show ({ vs with arena := ar' } : ArrVals) = vs.set .arena ar' from rfl]
      exact arrVals_get_set_ne_of_not_mem ha (by decide : .arena ∈ sweepElsArArrs) ar'
    repr_eq := st.repr_eq
    lm_eq := st.lm_eq
    gu_other := st.gu_other
    refs := hrefs.trans st.refs }

public theorem elsState_watchCompact_other {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    {ot newSz : Nat} (hot : ot < 2 * h.cur_vars.toNat) (hne : ot ≠ skipL)
    (hle_sz : newSz ≤ watchSize vs.watch_vec ot) {wstk' : List (BitVec 32)}
    (hws_len : wstk'.length = h.wcap.toNat)
    (hout : ∀ idx, idx < watchOff vs.watch_vec ot ∨
      watchOff vs.watch_vec ot + watchSize vs.watch_vec ot ≤ idx →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hsl' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' ot
      (watchOff vs.watch_vec ot) newSz) (wu' : BitVec 64) :
    let wvec' := vs.watch_vec.set (2 * ot + 1) (BitVec.ofNat 32 newSz)
    ElsState F0 F_cur skipL h0 vs0 (h.set_wusable wu')
      { vs with watch_vec := wvec', watch_stk := wstk' } ∧
    watchSize wvec' skipL = watchSize vs.watch_vec skipL ∧
    (skipL < 2 * h.cur_vars.toNat → ∀ k < watchSize vs.watch_vec skipL,
      wstk'[watchOff wvec' skipL + k]? = vs.watch_stk[watchOff vs.watch_vec skipL + k]?) := by
  intro wvec'
  have hcv_le := st.bounds.dense.cur_vars_le
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := st.lens .watch_vec (by decide)
  obtain ⟨hdw', hsz_l, hcpy_l⟩ := denseWatchesExceptL_compact_other st.inv.watches hot hne
    (by omega) hle_sz hout hsl'
  refine ⟨?_, hsz_l, hcpy_l⟩
  exact
    { frame := st.frame.trans (sweepDenseFrame_set_wusable st.inv.cur_level_zero wu')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable st.bounds wu'
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
          cur_level_zero := st.inv.cur_level_zero
          arena := st.inv.arena
          watches := hdw'
          srch_ok := st.inv.srch_ok
          lit_marks_clear := st.inv.lit_marks_clear
          arena_nodup := st.inv.arena_nodup
          dense_nz := st.inv.dense_nz }
      lens := by
        rw [show ({ vs with watch_vec := wvec', watch_stk := wstk' } : ArrVals) =
          (vs.set .watch_vec wvec').set .watch_stk wstk' from rfl]
        exact arrLensOk_congr_hdr rfl
          (arrLensOk_set (arrLensOk_set st.lens .watch_vec wvec' (List.length_set.trans hwv_len))
            .watch_stk wstk' hws_len)
      unowned := fun a ha => (st.unowned a ha).symm ▸ by
        rw [show ({ vs with watch_vec := wvec', watch_stk := wstk' } : ArrVals) =
          (vs.set .watch_vec wvec').set .watch_stk wstk' from rfl,
          arrVals_get_set_ne_of_not_mem ha (by decide : .watch_stk ∈ sweepElsArArrs) wstk',
          arrVals_get_set_ne_of_not_mem ha (by decide : .watch_vec ∈ sweepElsArArrs) wvec']
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }

public theorem elsState_watchReplace_bin {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    {idx : Nat} {oldL newL : BitVec 32}
    (hnew_lt : newL.toNat < 2 * h.cur_vars.toNat) (hnew30 : newL.toNat < 2 ^ 30)
    (heqv : LitEquiv (cnfOfClauses F_cur) oldL.toNat newL.toNat)
    (hidx_bin : ∀ ow, vs.watch_stk[idx]? = some ow →
      (ow &&& 0x80000000#32) ≠ 0#32 ∧ (ow &&& 0x7FFFFFFF#32) = oldL) :
    let newW := (newL &&& 0x7FFFFFFF#32) ||| 0x80000000#32
    ElsState F0 F_cur skipL h0 vs0 h { vs with watch_stk := vs.watch_stk.set idx newW } := by
  intro newW
  obtain ⟨_, hne_s, _⟩ := els_bv32_bin_word_props hnew30
  have hws_len : vs.watch_stk.length = h.wcap.toNat := st.lens .watch_stk (by decide)
  exact
    { frame := st.frame
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := st.bounds
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
          cur_level_zero := st.inv.cur_level_zero
          arena := st.inv.arena
          watches :=
            ⟨watchStackLayout_set_ne_sent st.inv.watches.layout hne_s,
             fun j hj hjs => denseWatchSliceOk_replace_bin_at (st.inv.watches.slices j hj hjs)
               hnew_lt hnew30 heqv hidx_bin⟩
          srch_ok := st.inv.srch_ok
          lit_marks_clear := st.inv.lit_marks_clear
          arena_nodup := st.inv.arena_nodup
          dense_nz := st.inv.dense_nz }
      lens := by
        rw [show ({ vs with watch_stk := vs.watch_stk.set idx newW } : ArrVals) =
          vs.set .watch_stk (vs.watch_stk.set idx newW) from rfl]
        exact arrLensOk_set st.lens .watch_stk _ (List.length_set.trans hws_len)
      unowned := fun a ha => (st.unowned a ha).symm ▸ by
        rw [show ({ vs with watch_stk := vs.watch_stk.set idx newW } : ArrVals) =
          vs.set .watch_stk (vs.watch_stk.set idx newW) from rfl]
        exact arrVals_get_set_ne_of_not_mem ha (by decide : .watch_stk ∈ sweepElsArArrs) _
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }

public theorem elsState_watchMutate_skipL {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 h : FullHdr} {vs0 vs : ArrVals} (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    (hsk_lt : skipL < 2 * h.cur_vars.toNat) {wstk' : List (BitVec 32)}
    (hws_len : wstk'.length = h.wcap.toNat)
    (hout : ∀ idx, idx < watchOff vs.watch_vec skipL ∨
      watchOff vs.watch_vec skipL + watchSize vs.watch_vec skipL ≤ idx →
      wstk'[idx]? = vs.watch_stk[idx]?)
    (hns : ∀ k < watchSize vs.watch_vec skipL,
      wstk'[watchOff vs.watch_vec skipL + k]? ≠ some 0xFFFFFFFF#32) :
    ElsState F0 F_cur skipL h0 vs0 h { vs with watch_stk := wstk' } := by
  have hlay' : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec wstk' := by
    refine ⟨st.inv.watches.layout.bounds, st.inv.watches.layout.pos_off,
      st.inv.watches.layout.disjoint, fun j hj k hk => ?_⟩
    by_cases hjs : j = skipL
    · subst hjs; exact hns k hk
    · by_cases hsz0 : watchSize vs.watch_vec skipL = 0
      · rw [hout (watchOff vs.watch_vec j + k) (by omega)]
        exact st.inv.watches.layout.no_sentinel j hj k hk
      · have hdisj := st.inv.watches.layout.disjoint j skipL hj hsk_lt hjs (by omega) (by omega)
        rw [hout (watchOff vs.watch_vec j + k) (by omega)]
        exact st.inv.watches.layout.no_sentinel j hj k hk
  exact
    { frame := st.frame
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := st.bounds
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
          cur_level_zero := st.inv.cur_level_zero
          arena := st.inv.arena
          watches := ⟨hlay', fun j hj hjs => by
            refine denseWatchSliceOk_relocate (fun k hk => ?_) (st.inv.watches.slices j hj hjs)
            dsimp only at hk ⊢
            by_cases hsz0 : watchSize vs.watch_vec skipL = 0
            · exact hout (watchOff vs.watch_vec j + k) (by omega)
            · have hdisj := st.inv.watches.layout.disjoint j skipL hj hsk_lt hjs (by omega)
                (by omega)
              exact hout (watchOff vs.watch_vec j + k) (by omega)⟩
          srch_ok := st.inv.srch_ok
          lit_marks_clear := st.inv.lit_marks_clear
          arena_nodup := st.inv.arena_nodup
          dense_nz := st.inv.dense_nz }
      lens := by
        rw [show ({ vs with watch_stk := wstk' } : ArrVals) = vs.set .watch_stk wstk'
          from rfl]
        exact arrLensOk_set st.lens .watch_stk wstk' hws_len
      unowned := fun a ha => (st.unowned a ha).symm ▸ by
        rw [show ({ vs with watch_stk := wstk' } : ArrVals) = vs.set .watch_stk wstk'
          from rfl]
        exact arrVals_get_set_ne_of_not_mem ha (by decide : .watch_stk ∈ sweepElsArArrs) wstk'
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }

/-! ## 4. Small-Footprint `ArrSet` Callee Wrappers (`sweepElsArArrs`) -/

private theorem sep_carve_sub {P0 P1 P2 P3 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ P2) ⋆ P3) m ↔ (P0 ⋆ P1 ⋆ (P2 ⋆ P3)) m := by
  have heq : (P0 ⋆ (P1 ⋆ P2) ⋆ P3) = (P0 ⋆ P1 ⋆ (P2 ⋆ P3)) := by ac_rfl
  rw [heq]

private theorem sep_carve_push2 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ P3)) ⋆ P4) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ (P3 ⋆ P4)) m := by
  have heq : (P0 ⋆ (P1 ⋆ (P2 ⋆ P3)) ⋆ P4) = (P0 ⋆ P1 ⋆ P2 ⋆ (P3 ⋆ P4)) := by ac_rfl
  rw [heq]

private theorem sep_carve_push3 {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4))) ⋆ P5) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ (P4 ⋆ P5)) m := by
  have heq : (P0 ⋆ (P1 ⋆ (P2 ⋆ (P3 ⋆ P4))) ⋆ P5) = (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ (P4 ⋆ P5)) := by ac_rfl
  rw [heq]

/-- Wrapper for `kissat_assign_unit(hp, u)` over `sweepElsArArrs` with `SweepDenseInvExceptL`
(13-arg `assignUnitHdr`). -/
public theorem els_call_assign_unit {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {u : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState F0 F_cur skipL h0 vs0 h vs) (hu_lt : u.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState F0 F_cur skipL h0 vs0 h' vs' →
      vs'.arena = vs.arena → vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.tmp_lits = vs.tmp_lits → vs'.scratch_buf = vs.scratch_buf →
      (ok = false → F0.Unsat ∧ h'.inconsistent ≠ 0#64) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
        (Arg.var hp, Arg.var u, ()) k) m := by
  have hnd_au : assignUnitArrs.Nodup := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs) assignUnitArrs
    assignUnitArrs_sub_sweepElsAr sweepElsArArrs_nodup hnd_au
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hUnit (hp, u, ()) m _ X ?_)
  have hau : AssignUnitOk F0 F_cur h vs :=
    ⟨st.bounds.dense.max_vars_lt, st.bounds.dense.cur_vars_le, st.bounds.dense.trail_end_le,
     st.bounds.dense.propagated_le, h.cur_level.isLt,
     arrLensOk_subset assignUnitArrs_sub_sweepElsAr st.lens, st.inv.trail_ok⟩
  refine ⟨F0, F_cur, h, vs, ArrSet h (sweepElsArArrs.filter (· ∉ assignUnitArrs)) vs ⋆ R,
    hau, fun _ => hent, sep_carve_sub.mp hm, ?_⟩
  intro ok te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql' vs' m'
  dsimp only
  intro hpost hm'
  let h' := assignUnitHdr h te' prop' cl' unass' unfl' inc' ta' ba' hl' qsi' qss' qf' ql'
  have hfrStep : SweepDenseFrame h h' :=
    sweepDenseFrame_of_assignUnitHdr _ _ _ _ _ _ _ _ _ _ _ _ _ hpost.cur_level_zero
  have hb' : SweepHdrBounds h' :=
    sweepHdrBounds_of_assignUnitHdr st.bounds _ _ _ _ _ _ _ _ _ _ _ _ _
      hpost.ok_post.trail_end_le hpost.ok_post.propagated_le
  have har_eq : vs'.arena = vs.arena := hpost.unowned_eq .arena (by decide)
  have hwv_eq : vs'.watch_vec = vs.watch_vec := hpost.unowned_eq .watch_vec (by decide)
  have hws_eq : vs'.watch_stk = vs.watch_stk := hpost.unowned_eq .watch_stk (by decide)
  have hlm_eq : vs'.lit_mark = vs.lit_mark := hpost.unowned_eq .lit_mark (by decide)
  have hrepr_eq : vs'.repr = vs.repr := hpost.unowned_eq .repr (by decide)
  have hgu_eq : vs'.glue_used = vs.glue_used := hpost.unowned_eq .glue_used (by decide)
  have hinv' : SweepDenseInvExceptL F0 F_cur h' vs' skipL :=
    { trail_ok := hpost.ok_post.trail_ok
      cur_level_zero := hpost.cur_level_zero
      arena := har_eq ▸ st.inv.arena
      watches := har_eq ▸ hwv_eq ▸ hws_eq ▸ st.inv.watches
      srch_ok := har_eq ▸ st.inv.srch_ok
      lit_marks_clear := by rw [hlm_eq]; exact st.inv.lit_marks_clear
      arena_nodup := har_eq ▸ st.inv.arena_nodup
      dense_nz := st.inv.dense_nz }
  have hlen' : ArrLensOk h' sweepElsArArrs vs' :=
    arrLensOk_merge rfl st.lens hpost.ok_post.arr_lens hpost.unowned_eq
  have hun' : ∀ a, a ∉ sweepElsArArrs → vs' a = vs0 a := fun a ha =>
    (hpost.unowned_eq a fun hm => ha (assignUnitArrs_sub_sweepElsAr hm)).trans (st.unowned a ha)
  have st' : ElsState F0 F_cur skipL h0 vs0 h' vs' :=
    ⟨st.frame.trans hfrStep, st.cur_vars, st.fuel, hb', hinv', hlen', hun',
     hrepr_eq.trans st.repr_eq, hlm_eq.trans st.lm_eq,
     fun i hi h24 h25 => by rw [hgu_eq]; exact st.gu_other i hi h24 h25,
     by rw [har_eq]; exact st.refs⟩
  obtain ⟨_, h2⟩ := arrSet_carve_sub_congr (h := h) (h' := h') assignUnitArrs_sub_sweepElsAr
    sweepElsArArrs_nodup hnd_au rfl hpost.unowned_eq
  have hrest_eq : ArrSet h (sweepElsArArrs.filter (· ∉ assignUnitArrs)) vs =
      ArrSet h' (sweepElsArArrs.filter (· ∉ assignUnitArrs)) vs' := by
    rw [ArrSet.congr_hdr (h' := h') rfl]
    refine ArrSet.congr_vals fun a ha => ?_
    exact (hpost.unowned_eq a (by simpa [List.mem_filter] using (List.mem_filter.mp ha).2)).symm
  refine hk ok h' vs' m' st' har_eq hwv_eq hws_eq (hpost.unowned_eq .tmp_lits (by decide))
    (hpost.unowned_eq .scratch_buf (by decide)) (hpost.on_false_lt hu_lt) ?_
  rw [h2, ← hrest_eq]
  exact sep_carve_sub.mpr hm'

/-- Wrapper for `kissat_forward_mark_removed_clause(hp, cr)` over `sweepElsArArrs`. -/
public theorem els_call_forward_mark_removed {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {cr : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (fl' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with flags := fl' }
      ElsState F0 F_cur skipL h0 vs0 h vs' →
      (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := []) "kissat_forward_mark_removed_clause"
        (Arg.var hp, Arg.var cr, ()) k) m := by
  have hsub : [.arena, .values, .flags] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.arena, .values, .flags] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  have hwf := st.inv.arena.refs_wf cr.toNat hcr_ref
  have har_len : vs.arena.length = h.arena_cap.toNat := st.lens .arena (by decide)
  have hal_le := st.bounds.dense.arena_len_le
  refine wp_call_of_spec _ k (hMarkRem (hp, cr, ()) m _ X ?_)
  refine ⟨h, vs.arena, vs.values, vs.flags,
    ArrSet h (sweepElsArArrs.filter (· ∉ [.arena, .values, .flags])) vs ⋆ R,
    st.bounds.dense.max_vars_lt, st.bounds.dense.arena_cap_lt, st.bounds.dense.cur_vars_le,
    hal_le, har_len, st.lens .values (by decide), st.lens .flags (by decide),
    by have := hwf.2.1; have := hwf.2.2.1; have := hwf.2.2.2.1; omega,
    fun _ => by
      have h1 := hwf.2.2.1; have h2 := hwf.2.2.2.1
      unfold arenaClauseSize at h1; omega,
    sep_carve_push3.mp hm, ?_⟩
  intro fl' m' hfl_len' _ hm'
  let vs' := { vs with flags := fl' }
  have hfl_len : fl'.length = h.max_vars.toNat := hfl_len'.trans (st.lens .flags (by decide))
  have st' : ElsState F0 F_cur skipL h0 vs0 h vs' :=
    { frame := st.frame
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := st.bounds
      inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
        st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
        st.inv.lit_marks_clear
      lens := by
        rw [show (vs' : ArrVals) = vs.set .flags fl' from rfl]
        exact arrLensOk_set st.lens .flags fl' hfl_len
      unowned := fun a ha => (st.unowned a ha).symm ▸ by
        rw [show (vs' : ArrVals) = vs.set .flags fl' from rfl]
        exact arrVals_get_set_ne_of_not_mem ha (by decide : .flags ∈ sweepElsArArrs) fl'
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }
  have hcarve' := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs')
    [.arena, .values, .flags] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve'
  have hrest_eq : ArrSet h (sweepElsArArrs.filter (· ∉ [.arena, .values, .flags])) vs' =
      ArrSet h (sweepElsArArrs.filter (· ∉ [.arena, .values, .flags])) vs := by
    arr_congr
  refine hk fl' m' st' ?_
  rw [hcarve', hrest_eq]
  exact sep_carve_push3.mpr hm'

/-- Wrapper for `kissat_mark_added_literal(hp, lit)` over `sweepElsArArrs`. -/
public theorem els_call_mark_added_literal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {lit : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (st : ElsState F0 F_cur skipL h0 vs0 h vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (fl' gu' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with flags := fl', glue_used := gu' }
      ElsState F0 F_cur skipL h0 vs0 h vs' →
      (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
        (Arg.var hp, Arg.var lit, ()) k) m := by
  have hsub : [.flags, .glue_used] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.flags, .glue_used] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  have hmv := st.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := st.bounds.dense.cur_vars_le
  have hfl_len : vs.flags.length = h.max_vars.toNat := st.lens .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := st.lens .glue_used (by decide)
  refine wp_call_of_spec _ k (hMarkAdd (hp, lit, ()) m _ X ?_)
  refine ⟨h, vs.flags, vs.glue_used,
    ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs ⋆ R,
    by omega, by omega, hgu_len, sep_carve_push2.mp hm, ?_⟩
  split
  · refine hk vs.flags vs.glue_used m st ?_
    rw [hcarve]; exact hm
  · intro m'
    dsimp only
    intro hm'
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then extSet64List vs.glue_used 24
      (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used
    let vs' := { vs with flags := fl', glue_used := gu' }
    have hfl' : fl'.length = h.max_vars.toNat := by simp [fl', hfl_len]
    have hgu' : gu'.length = 64 := by
      dsimp only [gu']; split <;> simp [extSet64List, hgu_len]
    have hgu_oth : ∀ i < 64, i ≠ 24 → i ≠ 25 → gu'[i]? = vs0.glue_used[i]? := by
      intro i hi h24 h25
      have heq : gu'[i]? = vs.glue_used[i]? := by
        dsimp only [gu']; split
        · unfold extSet64List
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        · rfl
      exact heq.trans (st.gu_other i hi h24 h25)
    have st' : ElsState F0 F_cur skipL h0 vs0 h vs' :=
      { frame := st.frame
        cur_vars := st.cur_vars
        fuel := st.fuel
        bounds := st.bounds
        inv := els_exceptL_congr st.inv rfl rfl rfl rfl st.inv.cur_level_zero rfl
          st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
          st.inv.lit_marks_clear
        lens := by
          rw [show (vs' : ArrVals) = (vs.set .flags fl').set .glue_used gu' from rfl]
          exact arrLensOk_set (arrLensOk_set st.lens .flags fl' hfl') .glue_used gu' hgu'
        unowned := fun a ha => (st.unowned a ha).symm ▸ by
          rw [show (vs' : ArrVals) = (vs.set .flags fl').set .glue_used gu' from rfl,
            arrVals_get_set_ne_of_not_mem ha (by decide : .glue_used ∈ sweepElsArArrs) gu',
            arrVals_get_set_ne_of_not_mem ha (by decide : .flags ∈ sweepElsArArrs) fl']
        repr_eq := st.repr_eq
        lm_eq := st.lm_eq
        gu_other := hgu_oth
        refs := st.refs }
    have hcarve' := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs')
      [.flags, .glue_used] hsub sweepElsArArrs_nodup (by decide)
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve'
    have hrest_eq : ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs' =
        ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs := by
      arr_congr
    refine hk fl' gu' m' st' ?_
    rw [hcarve', hrest_eq]
    exact sep_carve_push2.mpr hm'

/-- Wrapper for `kissat_push_watch(hp, lit, w0, 0, 1)` over `sweepElsArArrs` with
`SweepDenseInvExceptL` (`lit ≠ skipL`). Preserves `skipL`'s watch slice verbatim! -/
public theorem els_call_push_watch_bin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {lit w0 : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState F0 F_cur skipL h0 vs0 h vs) (hne_skip : lit.toNat ≠ skipL)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hpay_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]))
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState F0 F_cur skipL h0 vs0 h' vs' →
      vs'.arena = vs.arena → vs'.tmp_lits = vs.tmp_lits → vs'.scratch_buf = vs.scratch_buf →
      (skipL < 2 * h.cur_vars.toNat →
        watchSize vs'.watch_vec skipL = watchSize vs.watch_vec skipL ∧
        ∀ j < watchSize vs.watch_vec skipL,
          vs'.watch_stk[watchOff vs'.watch_vec skipL + j]? =
            vs.watch_stk[watchOff vs.watch_vec skipL + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (Arg.var hp, Arg.var lit, Arg.var w0, Arg.imm 0, Arg.imm 1, ()) k) m := by
  have hsub : [.watch_vec, .watch_stk, .wsort] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hPush (hp, lit, w0, 0#32, 1#32, ()) m _ X ?_)
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs ⋆ R,
    st.bounds.dense.max_vars_lt, st.bounds.dense.wcap_lt, st.bounds.dense.cur_vars_le,
    st.bounds.dense.wlen_le, st.lens .watch_vec (by decide), st.lens .watch_stk (by decide),
    st.lens .wsort (by decide), st.inv.watches.layout, (fun _ => hne), (fun h => by cases h),
    sep_carve_push3.mp hm, ?_⟩
  intro ok wlen' wusable' wvec' wstk' wsort' m'
  dsimp only
  intro hpost hm'
  let h' := (h.set_wlen wlen').set_wusable wusable'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  obtain ⟨hwl', hwv_l', hws_l', hwsrt_l', hlay', hoth, hok_t, hok_f⟩ := hpost
  have hdw' := denseWatchesExceptL_of_push_bin st.inv.watches hne_skip hlay' hoth
    (fun ht => by
      obtain ⟨h1, _, h2, h3, h4, _⟩ := hok_t ht
      exact ⟨h1, by rw [h2]; rfl, h3, h4⟩)
    hok_f hbin hne hpay_lt hent
  have st' : ElsState F0 F_cur skipL h0 vs0 h' vs' :=
    { frame := (st.frame.trans (sweepDenseFrame_set_wlen st.inv.cur_level_zero wlen')).trans
        (sweepDenseFrame_set_wusable (h := h.set_wlen wlen') st.inv.cur_level_zero wusable')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable (sweepHdrBounds_set_wlen st.bounds wlen' hwl') wusable'
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
          cur_level_zero := st.inv.cur_level_zero
          arena := st.inv.arena
          watches := hdw'
          srch_ok := st.inv.srch_ok
          lit_marks_clear := st.inv.lit_marks_clear
          arena_nodup := st.inv.arena_nodup
          dense_nz := st.inv.dense_nz }
      lens := by
        rw [show (vs' : ArrVals) = ((vs.set .watch_vec wvec').set .watch_stk wstk').set
          .wsort wsort' from rfl]
        exact arrLensOk_congr_hdr rfl
          (arrLensOk_set (arrLensOk_set (arrLensOk_set st.lens .watch_vec wvec' hwv_l')
            .watch_stk wstk' hws_l') .wsort wsort' hwsrt_l')
      unowned := fun a ha => (st.unowned a ha).symm ▸ by
        rw [show (vs' : ArrVals) = ((vs.set .watch_vec wvec').set .watch_stk wstk').set
          .wsort wsort' from rfl,
          arrVals_get_set_ne_of_not_mem ha (by decide : .wsort ∈ sweepElsArArrs) wsort',
          arrVals_get_set_ne_of_not_mem ha (by decide : .watch_stk ∈ sweepElsArArrs) wstk',
          arrVals_get_set_ne_of_not_mem ha (by decide : .watch_vec ∈ sweepElsArArrs) wvec']
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }
  have hcarve' := ArrSet.carve (h := h') (as := sweepElsArArrs) (vs := vs')
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve'
  have hrest_eq : ArrSet h' (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs' =
      ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs := by
    rw [ArrSet.congr_hdr (h' := h) rfl]; arr_congr
  refine hk ok h' vs' m' st' rfl rfl rfl (fun hsk => hoth skipL hsk (Ne.symm hne_skip)) ?_
  rw [hcarve', hrest_eq]
  exact sep_carve_push3.mpr hm'

/-- Wrapper for `kissat_push_watch(hp, lit, w0, cr, 2)` over `sweepElsArArrs` with
`SweepDenseInvExceptL` (`lit ≠ skipL`). Preserves `skipL`'s watch slice verbatim! -/
public theorem els_call_push_watch_occ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat} {hp : BitVec 64}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {lit w0 cr : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (st : ElsState F0 F_cur skipL h0 vs0 h vs) (hne_skip : lit.toNat ≠ skipL)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) (hw0_ne : w0 ≠ 0xFFFFFFFF#32) (hsz3 : 3 ≤ w0.toNat)
    (hcr_lt : cr.toNat < 0x80000000) (hcr_ne : cr ≠ 0xFFFFFFFF#32)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState F0 F_cur skipL h0 vs0 h' vs' →
      vs'.arena = vs.arena → vs'.tmp_lits = vs.tmp_lits → vs'.scratch_buf = vs.scratch_buf →
      (skipL < 2 * h.cur_vars.toNat →
        watchSize vs'.watch_vec skipL = watchSize vs.watch_vec skipL ∧
        ∀ j < watchSize vs.watch_vec skipL,
          vs'.watch_stk[watchOff vs'.watch_vec skipL + j]? =
            vs.watch_stk[watchOff vs.watch_vec skipL + j]?) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool]) "kissat_push_watch"
        (Arg.var hp, Arg.var lit, Arg.var w0, Arg.var cr, Arg.imm 2, ()) k) m := by
  have hsub : [.watch_vec, .watch_stk, .wsort] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve
  rw [hcarve] at hm
  refine wp_call_of_spec _ k (hPush (hp, lit, w0, cr, 2#32, ()) m _ X ?_)
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs ⋆ R,
    st.bounds.dense.max_vars_lt, st.bounds.dense.wcap_lt, st.bounds.dense.cur_vars_le,
    st.bounds.dense.wlen_le, st.lens .watch_vec (by decide), st.lens .watch_stk (by decide),
    st.lens .wsort (by decide), st.inv.watches.layout, (fun h => by cases h),
    (fun _ => ⟨hw0_ne, hcr_ne⟩), sep_carve_push3.mp hm, ?_⟩
  intro ok wlen' wusable' wvec' wstk' wsort' m'
  dsimp only
  intro hpost hm'
  let h' := (h.set_wlen wlen').set_wusable wusable'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  obtain ⟨hwl', hwv_l', hws_l', hwsrt_l', hlay', hoth, hok_t, hok_f⟩ := hpost
  have hdw' := denseWatchesExceptL_of_push_occ st.inv.watches hne_skip hlay' hoth
    (fun ht => by
      obtain ⟨h1, _, h2, h3, h4, h5⟩ := hok_t ht
      exact ⟨h1, by rw [h2]; rfl, h3, h4, h5 rfl⟩)
    hok_f hnb hsz3 hcr_lt hcr_ref
  have st' : ElsState F0 F_cur skipL h0 vs0 h' vs' :=
    { frame := (st.frame.trans (sweepDenseFrame_set_wlen st.inv.cur_level_zero wlen')).trans
        (sweepDenseFrame_set_wusable (h := h.set_wlen wlen') st.inv.cur_level_zero wusable')
      cur_vars := st.cur_vars
      fuel := st.fuel
      bounds := sweepHdrBounds_set_wusable (sweepHdrBounds_set_wlen st.bounds wlen' hwl') wusable'
      inv :=
        { trail_ok := clauseTrailOk_congr st.inv.trail_ok rfl rfl rfl
            st.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl
          cur_level_zero := st.inv.cur_level_zero
          arena := st.inv.arena
          watches := hdw'
          srch_ok := st.inv.srch_ok
          lit_marks_clear := st.inv.lit_marks_clear
          arena_nodup := st.inv.arena_nodup
          dense_nz := st.inv.dense_nz }
      lens := by
        rw [show (vs' : ArrVals) = ((vs.set .watch_vec wvec').set .watch_stk wstk').set
          .wsort wsort' from rfl]
        exact arrLensOk_congr_hdr rfl
          (arrLensOk_set (arrLensOk_set (arrLensOk_set st.lens .watch_vec wvec' hwv_l')
            .watch_stk wstk' hws_l') .wsort wsort' hwsrt_l')
      unowned := fun a ha => (st.unowned a ha).symm ▸ by
        rw [show (vs' : ArrVals) = ((vs.set .watch_vec wvec').set .watch_stk wstk').set
          .wsort wsort' from rfl,
          arrVals_get_set_ne_of_not_mem ha (by decide : .wsort ∈ sweepElsArArrs) wsort',
          arrVals_get_set_ne_of_not_mem ha (by decide : .watch_stk ∈ sweepElsArArrs) wstk',
          arrVals_get_set_ne_of_not_mem ha (by decide : .watch_vec ∈ sweepElsArArrs) wvec']
      repr_eq := st.repr_eq
      lm_eq := st.lm_eq
      gu_other := st.gu_other
      refs := st.refs }
  have hcarve' := ArrSet.carve (h := h') (as := sweepElsArArrs) (vs := vs')
    [.watch_vec, .watch_stk, .wsort] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] at hcarve'
  have hrest_eq : ArrSet h' (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs' =
      ArrSet h (sweepElsArArrs.filter (· ∉ [.watch_vec, .watch_stk, .wsort])) vs := by
    rw [ArrSet.congr_hdr (h' := h) rfl]; arr_congr
  refine hk ok h' vs' m' st' rfl rfl rfl (fun hsk => hoth skipL hsk (Ne.symm hne_skip)) ?_
  rw [hcarve', hrest_eq]
  exact sep_carve_push3.mpr hm'

/-- Wrapper for `kissat_sweep_substitute_arena(hp, cr, l, rl)` over `sweepElsArArrs`. -/
public theorem els_call_substitute_arena {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hElsAr : Γ.Has "kissat_sweep_substitute_arena" sweepElsArSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {cr l rl : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (st : ElsState F0 F_cur l.toNat h0 vs0 h vs)
    (hcr : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hl : l.toNat < 2 * h.cur_vars.toNat) (hrl : rl.toNat < 2 * h.cur_vars.toNat)
    (hneq : l.toNat / 2 ≠ rl.toNat / 2)
    (heqv : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      ElsState F0 F_cur l.toNat h0 vs0 h' vs' →
      vs'.scratch_buf = vs.scratch_buf →
      watchSize vs'.watch_vec l.toNat = watchSize vs.watch_vec l.toNat →
      (∀ j < watchSize vs.watch_vec l.toNat,
        vs'.watch_stk[watchOff vs'.watch_vec l.toNat + j]? =
          vs.watch_stk[watchOff vs.watch_vec l.toNat + j]?) →
      (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64 ∨
        r >>> 32 = 4#64) →
      (r >>> 32 = 2#64 →
        (r &&& 0xFFFFFFFF#64).toNat < 2 * h'.cur_vars.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [rl.toNat, (r &&& 0xFFFFFFFF#64).toNat])) →
      (r >>> 32 = 3#64 →
        3 ≤ (r &&& 0xFFFFFFFF#64).toNat ∧ (r &&& 0xFFFFFFFF#64).toNat < 0x80000000) →
      (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32]) (bs := [i64]) "kissat_sweep_substitute_arena"
        (Arg.var hp, Arg.var cr, Arg.var l, Arg.var rl, ()) k) m := by
  refine wp_call_of_spec _ k (hElsAr (hp, cr, l, rl, ()) m _ X ?_)
  refine ⟨h, F0, F_cur, vs, R, st.bounds, st.inv, st.lens, hcr, hl, hrl, hneq, heqv, hm, ?_⟩
  intro r h' vs' m' hfr' hcv' hfl' hb' hinv' hlen' hun' hrp' hlm' hscr' hrefs' hsz' hcpy' hgu'
    hst' hst2' hst3' hm'
  exact hk r h' vs' m'
    ⟨st.frame.trans hfr', hcv'.trans st.cur_vars, hfl'.trans st.fuel, hb', hinv', hlen',
     fun a ha => (hun' a ha).trans (st.unowned a ha), hrp'.trans st.repr_eq,
     hlm'.trans st.lm_eq, fun i hi h24 h25 => (hgu' i hi h24 h25).trans (st.gu_other i hi h24 h25),
     hrefs'.trans st.refs⟩
    hscr' hsz' hcpy' hst' hst2' hst3' hm'

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
