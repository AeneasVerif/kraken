/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Vivify
public import LeanQbe.T.Examples.Kissat.Spec.Vivify.kissat_vivify_commit
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.kissat_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_mark_added_literal
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.DepsV2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.SimplifyHelpers2
public import LeanQbe.T.Examples.Kissat.Proofs.Vivify.CommitHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Vivify.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Forward.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shrink, Loops & Push-Watch Helpers for `kissat_vivify_commit` (`Proofs.Vivify.CommitHelpers2`)

Provides the `3 ≤ olen` branch WP proofs for `kissat_vivify_commit`:
1. Pure `CoreWitnessInv` / `BitVec` / `viv_commit_shrink_cw` (arbitrary `cur_level` with
   `NonActiveReason`) and `viv_commit_shrink_post`.
2. Exposed `Expr` abbreviations (`vivCommitCopyLoopExpr`, `vivCommitFlagsLoopExpr`,
   `vivCommitPushTwoExpr`, `vivCommitNhdrFlagsExpr`, `vivCommitShrinkExpr`).
3. Copy loop (`viv_commit_copy_step_wp`, `viv_commit_copy_loop_wp`).
4. Flags update loop (`viv_commit_flags_step_wp`, `viv_commit_flags_loop_wp`).
5. Push-watch pair + OOM backtrack/exit (`viv_commit_push_two_wp`).
6. Combined shrink entrypoint (`viv_commit_nhdr_flags_wp`, `viv_commit_shrink_wp`).

Zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`framecalc.check = true`, `framecalc.canonAddr = true`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Vivify

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Vivify
open LeanQbe.T.Examples.Kissat.Src.Vivify
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Pure Helpers, Arbitrary-Level Shrink Invariant & Postcondition -/

public theorem viv_commit_cw_with_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hcw : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hcl : h'.cur_level = h.cur_level) (hte : h'.trail_end = h.trail_end)
    (hinc : h'.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)
    (hval : vs'.values = vs.values) (hlvl : vs'.level = vs.level)
    (hrsn : vs'.reason = vs.reason) (htrl : vs'.trail = vs.trail)
    (htpos : vs'.trail_pos = vs.trail_pos) (hftrl : vs'.frame_trail = vs.frame_trail)
    (har : vs'.arena = vs.arena)
    (hmw : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk) :
    CoreWitnessInv F0 F_cur h' vs' :=
  { ext_sound := by rw [hcv]; exact hcw.ext_sound
    inconsistent_sound := hinc
    arena := by rw [hcv, hal, har]; exact hcw.arena
    watches := hmw
    cur_level_le := by rw [hcl, hte]; exact hcw.cur_level_le
    trail_lits_lt := fun i hi => by rw [htrl, hcv]; rw [hte] at hi; exact hcw.trail_lits_lt i hi
    trail_vars_nodup := fun i j hi hj hdiv => by
      rw [htrl] at hdiv; rw [hte] at hi hj; exact hcw.trail_vars_nodup i j hi hj hdiv
    vals_domain := fun l hl => by rw [hval]; rw [hcv] at hl; exact hcw.vals_domain l hl
    vals_neg_iff := fun l hl => by rw [hval]; rw [hcv] at hl; exact hcw.vals_neg_iff l hl
    trail_vals_true := fun i hi => by
      rw [hval, htrl]; rw [hte] at hi; exact hcw.trail_vals_true i hi
    vals_pos_on_trail := fun l hl hv hlv => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl] at hlv; rw [hte, htrl]
      exact hcw.vals_pos_on_trail l hl hv hlv
    vals_lvl_le := fun l hl hv => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl, hcl]; exact hcw.vals_lvl_le l hl hv
    dec_earliest := fun i j hi hj => by
      rw [hlvl, htrl, hrsn]; rw [hte] at hi hj; exact hcw.dec_earliest i j hi hj
    levels_inhabited := fun L h1 hL => by
      rw [hlvl, htrl, hte]; rw [hcl] at hL; exact hcw.levels_inhabited L h1 hL
    vals_level0_sound := fun l hl hv h0 => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl] at h0; exact hcw.vals_level0_sound l hl hv h0
    trail_pos_inv := fun i hi => by rw [htpos, htrl]; rw [hte] at hi; exact hcw.trail_pos_inv i hi
    vals_level0_rsn_none := fun l hl hv h0 => by
      rw [hcv] at hl; rw [hval] at hv; rw [hlvl] at h0; rw [hrsn]
      exact hcw.vals_level0_rsn_none l hl hv h0
    frame_trail_lt := fun L hL => by
      rw [hftrl, hte]; rw [hcl] at hL; exact hcw.frame_trail_lt L hL
    frame_trail_mono := fun L1 L2 h12 h2 => by
      rw [hftrl]; rw [hcl] at h2; exact hcw.frame_trail_mono L1 L2 h12 h2
    frame_trail_before_lt := fun L h1 hL i hi => by
      rw [hlvl, htrl]; rw [hftrl] at hi; rw [hcl] at hL
      exact hcw.frame_trail_before_lt L h1 hL i hi
    reason_inv := fun idx hi => by
      rw [htrl, hrsn, hcv, hal, har, hlvl, hval]; rw [hte] at hi; exact hcw.reason_inv idx hi
    reason_lit_mem := fun idx hi => by
      rw [htrl, hrsn, har]; rw [hte] at hi; exact hcw.reason_lit_mem idx hi
    srch_ok := by rw [har, hal]; exact hcw.srch_ok }

private theorem viv_commit_word_off_sub1 (x y : BitVec 32)
    (hy3 : 3 ≤ y.toNat) (hbd : x.toNat + 3 + y.toNat < 2 * dimacsBound) :
    ((BitVec.setWidth 64 x + 3#64 + BitVec.setWidth 64 y - 1#64) * 4#64).toNat / 4 =
      x.toNat + 3 + y.toNat - 1 := by
  unfold dimacsBound at hbd
  have hxlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  have hylt : y.toNat < 2 ^ 64 := Nat.lt_trans y.isLt (by decide)
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
  have hadd1 : (BitVec.setWidth 64 x + 3#64 + BitVec.setWidth 64 y).toNat =
      x.toNat + 3 + y.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, h3]
    rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt (by omega : x.toNat + 3 < 2 ^ 64),
      Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt (by omega : x.toNat + 3 + y.toNat < 2 ^ 64)]
  have hsub : (BitVec.setWidth 64 x + 3#64 + BitVec.setWidth 64 y - 1#64).toNat =
      x.toNat + 3 + y.toNat - 1 := by
    rw [BitVec.toNat_sub, hadd1, h1]
    have hm : 2 ^ 64 - 1 + (x.toNat + 3 + y.toNat) = 2 ^ 64 + (x.toNat + 3 + y.toNat - 1) := by
      omega
    rw [hm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, hsub, h4, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem viv_commit_ushr1_off (x : BitVec 32) :
    (BitVec.setWidth 64 (x >>> 1#32) * 4#64).toNat / 4 = x.toNat / 2 := by
  have hx := x.isLt
  have hus : (x >>> 1#32).toNat = x.toNat / 2 := by
    rw [show (x >>> 1#32) = x >>> 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, hus,
    Nat.mod_eq_of_lt (by omega : x.toNat / 2 < 2 ^ 64), h4,
    Nat.mod_eq_of_lt (by omega : x.toNat / 2 * 4 < 2 ^ 64)]
  omega

private theorem viv_commit_pw_mask_bit31 (x : BitVec 32) :
    (x &&& 2147483647#32) &&& 2147483648#32 = 0#32 := by
  rw [BitVec.and_assoc, show (2147483647#32 &&& 2147483648#32 : BitVec 32) = 0#32 from rfl,
    BitVec.and_zero]

private theorem viv_commit_pw_mask_ne_ff (x : BitVec 32) :
    x &&& 2147483647#32 ≠ 4294967295#32 := fun h => by
  have := congrArg (· &&& 2147483648#32) h
  rw [viv_commit_pw_mask_bit31] at this
  exact absurd this (by decide)

private theorem viv_commit_shrink_cw
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h2 : FullHdr} {vs2 : ArrVals}
    {cref nsz : Nat} {arL ar_final : List (BitVec 32)} {nhdr : BitVec 32}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivCommitArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2) (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hna2 : NonActiveReason h2 vs2 cref) (hdm2 : h2.dense_mode = 0#64)
    (href : cref ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb : arenaClauseGarb vs2.arena cref = false)
    (hnsz3 : 3 ≤ nsz) (hnsz_lt : nsz < arenaClauseSize vs2.arena cref)
    (harL_len : arL.length = vs2.arena.length)
    (houtL : ∀ q, q < cref + 3 ∨ cref + 3 + nsz ≤ q → arL[q]? = vs2.arena[q]?)
    (harf_eq : ar_final = (if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
      then ((arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set
        (cref + 3 + arenaClauseSize vs2.arena cref - 1) 4294967295#32
      else (arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set cref nhdr)
    (hbits : let mid := if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
               then arenaHdr vs2.arena cref ||| 8388608#32 else arenaHdr vs2.arena cref
             nhdr &&& 524288#32 = mid &&& 524288#32 ∧
               nhdr &&& 8388608#32 = mid &&& 8388608#32 ∧
               nhdr &&& 4194304#32 = mid &&& 4194304#32 ∧
               nhdr &&& 2097152#32 = mid &&& 2097152#32 ∧
               nhdr &&& 16777216#32 = mid &&& 16777216#32)
    (hlits_lt : ∀ l ∈ arenaClauseLits ar_final cref, l < 2 * h2.cur_vars.toNat)
    (hlits_nd : (List.map (· / 2) (arenaClauseLits ar_final cref)).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar_final cref))) :
    let vs' := { vs2 with arena := ar_final }
    ArrLensOk h2 vivCommitArrs vs' ∧
      CoreWitnessInv F0 F_cur h2 vs' ∧
      ArenaVarsNodup h2.arena_len.toNat ar_final ∧
      arenaClauseRefs ar_final h2.arena_len.toNat = arenaClauseRefs vs2.arena h2.arena_len.toNat ∧
      cref ∈ arenaClauseRefs ar_final h2.arena_len.toNat ∧
      arenaClauseGarb ar_final cref = false := by
  intro vs'
  have har2_cap : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := by
    have := hb2.arena_len_le; omega
  have hal_bd : h2.arena_len.toNat < 2 ^ 32 := by
    have := hb2.arena_len_le; have := hb2.arena_cap_lt; unfold dimacsBound at *; omega
  have hcv_bd : h2.cur_vars.toNat < 2 * dimacsBound := by
    have := hb2.cur_vars_le; have := hb2.max_vars_lt; unfold dimacsBound at *; omega
  have hal_2bd : h2.arena_len.toNat < 2 * dimacsBound := by
    have := hb2.arena_len_le; have := hb2.arena_cap_lt; unfold dimacsBound at *; omega
  have hcb := viv_arena_clause_bounds hcw2.arena hal_len hal_2bd hcv_bd href hgarb
  let old_sz := arenaClauseSize vs2.arena cref
  have hcref_end_le : cref + 3 + old_sz ≤ h2.arena_len.toNat := hcb.1
  have hnxt_le : cref + 3 + old_sz ≤ vs2.arena.length := Nat.le_trans hcref_end_le hal_len
  let ar_pre := if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    then ((arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32).set
      (cref + 3 + old_sz - 1) 4294967295#32
    else (arL.set (cref + 2) (BitVec.ofNat 32 nsz)).set (cref + 1) 2#32
  have hpre_len : ar_pre.length = vs2.arena.length := by
    dsimp only [ar_pre]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; simp only [List.length_set, harL_len]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]; simp only [List.length_set, harL_len]
  have hlen' : ar_final.length = vs2.arena.length := by
    rw [harf_eq]; simp only [List.length_set]; exact hpre_len
  have harf_hdr : ar_final[cref]? = some nhdr := by
    rw [harf_eq, List.getElem?_set_self (by
      change cref < ar_pre.length; rw [hpre_len]; have := hcb.1; have := hcb.2.1; omega)]
  have hpre_sz : ar_pre[cref + 2]? = some (BitVec.ofNat 32 nsz) := by
    dsimp only [ar_pre]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp [harL_len]; omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [harL_len]; omega)]
  have harf_sz : ar_final[cref + 2]? = some (BitVec.ofNat 32 nsz) := by
    rw [harf_eq, List.getElem?_set_ne (by omega)]; exact hpre_sz
  have hout_fin : ∀ q, q < cref ∨ cref + 3 + old_sz ≤ q → ar_final[q]? = vs2.arena[q]? := by
    intro q hq
    rw [harf_eq, List.getElem?_set_ne (by omega)]
    have hpre_q : ar_pre[q]? = arL[q]? := by
      dsimp only [ar_pre]
      by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    rw [hpre_q]; exact houtL q (by omega)
  have harf_mid_ne : ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + old_sz →
      i ≠ cref + 3 + old_sz - 1 ∨ arenaHdr vs2.arena cref &&& 8388608#32 ≠ 0#32 →
      ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro i hi1 hi2 hor
    have hi_pre : ar_final[i]? = arL[i]? := by
      rw [harf_eq, List.getElem?_set_ne (by omega)]
      by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
        have hne_end : cref + 3 + old_sz - 1 ≠ i := by
          rcases hor with hne | hnz
          · exact hne.symm
          · exact absurd h0 hnz
        rw [List.getElem?_set_ne hne_end, List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    rw [hi_pre, houtL i (Or.inr hi1)]
    have hj_lt : i - (cref + 3) < old_sz := by omega
    have hi_eq : cref + 3 + (i - (cref + 3)) = i := by omega
    have hne := hcb.2.2.2.2.2.2.2.1 (i - (cref + 3)) hj_lt
    rw [hi_eq] at hne
    have hv : vs2.arena[i]? = some (vs2.arena[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hv] at hne ⊢
    exact hne
  have hshrk0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32 →
      ar_final[cref + 3 + old_sz - 1]? = some 4294967295#32 ∧
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + old_sz - 1 →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 := by
    intro h0
    refine ⟨?_, fun i hi1 hi2 => harf_mid_ne i hi1 (by omega) (Or.inl (by omega))⟩
    rw [harf_eq, List.getElem?_set_ne (by omega)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    rw [List.getElem?_set_self (by simp [harL_len]; omega)]
  have hshrk1 : arenaHdr vs2.arena cref &&& 8388608#32 ≠ 0#32 →
      ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + old_sz →
        ar_final[i]?.getD 4294967295#32 ≠ 4294967295#32 :=
    fun hnz i hi1 hi2 => harf_mid_ne i hi1 hi2 (Or.inr hnz)
  have hglue := viv_shrink_glue_inv hal_len hal_bd hlen' hcw2.arena hnd2 href
    hnsz3 hnsz_lt nhdr harf_hdr hbits harf_sz hshrk0 hshrk1 hout_fin
    hlits_lt hlits_nd hlits_ent
  have hdisj : ∀ r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat, r ≠ cref →
      arenaClauseLits ar_final r = arenaClauseLits vs2.arena r ∧
      arenaClauseGarb ar_final r = arenaClauseGarb vs2.arena r := by
    intro r hr hne
    have hwf_r := hcw2.arena.refs_wf r hr
    have hwf_c := hcw2.arena.refs_wf cref href
    have hdisj_rc := Forward.arenaRefs_disjoint hr href hne
    have hout_r : ∀ q, r ≤ q → q < r + 3 + arenaClauseSize vs2.arena r →
        ar_final[q]? = vs2.arena[q]? := by
      intro q hq1 hq2
      apply hout_fin
      rcases hdisj_rc with hrc | hcr
      · left; omega
      · right; omega
    have hhdr_r : arenaHdr ar_final r = arenaHdr vs2.arena r := by
      unfold arenaHdr; rw [hout_r r (by omega) (by omega)]
    have hsz_r : arenaClauseSize ar_final r = arenaClauseSize vs2.arena r := by
      unfold arenaClauseSize; rw [hout_r (r + 2) (by omega) (by omega)]
    have hgarb_r : arenaClauseGarb ar_final r = arenaClauseGarb vs2.arena r := by
      unfold arenaClauseGarb; rw [hhdr_r]
    have hlits_r : arenaClauseLits ar_final r = arenaClauseLits vs2.arena r := by
      apply Dense.arenaClauseLits_eq_of_hold
      · exact Nat.le_trans hwf_r.2.2.1 (Nat.le_trans hwf_r.2.2.2.1 hal_len)
      · rw [hlen', hsz_r]; exact Nat.le_trans hwf_r.2.2.1 (Nat.le_trans hwf_r.2.2.2.1 hal_len)
      · exact hsz_r
      · intro j hj; exact hout_r (r + 3 + j) (by omega) (by omega)
    exact ⟨hlits_r, hgarb_r⟩
  have hmw' := viv_modeWatchesInv_with_refs hcw2.watches hdm2 hglue.2.2
  have harf_srch : ar_final[cref + 1]? = some 2#32 := by
    rw [harf_eq, List.getElem?_set_ne (by omega)]
    by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), List.getElem?_set_ne (by omega),
        List.getElem?_set_self (by simp [harL_len]; omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0),
        List.getElem?_set_self (by simp [harL_len]; omega)]
  have hsrch' : arenaLargeSrchOk (arenaClauseRefs ar_final h2.arena_len.toNat) ar_final := by
    intro r hr hng
    rw [hglue.2.2] at hr
    by_cases hrc : r = cref
    · subst hrc
      change 2 ≤ (ar_final[r + 1]?.getD 0#32).toNat ∧
        (ar_final[r + 1]?.getD 0#32).toNat < arenaClauseSize ar_final r
      rw [harf_srch]; unfold arenaClauseSize; rw [harf_sz]
      simp only [Option.getD_some, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : nsz < 2 ^ 32)]
      exact ⟨by decide, by omega⟩
    · have hwf_r := hcw2.arena.refs_wf r hr
      have hwf_c := hcw2.arena.refs_wf cref href
      have hdisj_rc := Forward.arenaRefs_disjoint hr href hrc
      have hout_r : ∀ q, r ≤ q → q < r + 3 + arenaClauseSize vs2.arena r →
          ar_final[q]? = vs2.arena[q]? := by
        intro q hq1 hq2
        apply hout_fin
        rcases hdisj_rc with hrc' | hcr'
        · left; omega
        · right; omega
      have hgb0 : ((vs2.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
        change arenaClauseGarb vs2.arena r = false; rw [← (hdisj r hr hrc).2]; exact hng
      have hs1 : ar_final[r + 1]? = vs2.arena[r + 1]? := hout_r (r + 1) (by omega) (by omega)
      have hsz_r : arenaClauseSize ar_final r = arenaClauseSize vs2.arena r := by
        unfold arenaClauseSize; rw [hout_r (r + 2) (by omega) (by omega)]
      change 2 ≤ (ar_final[r + 1]?.getD 0#32).toNat ∧
        (ar_final[r + 1]?.getD 0#32).toNat < arenaClauseSize ar_final r
      rw [hs1, hsz_r]; exact hcw2.srch_ok r hr hgb0
  have hcw' : CoreWitnessInv F0 F_cur h2 vs' := viv_cw_update_arena_watches hcw2 hna2
    rfl rfl rfl rfl (fun hinc => hcw2.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl
    hglue.2.2 hdisj hglue.1 hmw' hsrch'
  have hlen'2 := viv_arrLensOk_set_arena hlen2 (by rw [hlen', har2_cap])
  have href' : cref ∈ arenaClauseRefs ar_final h2.arena_len.toNat := by
    rw [hglue.2.2]; exact href
  have hgarb' : arenaClauseGarb ar_final cref = false := by
    unfold arenaClauseGarb arenaHdr
    rw [harf_hdr]; simp only [Option.getD_some]
    have hmid : (if arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
        then arenaHdr vs2.arena cref ||| 8388608#32 else arenaHdr vs2.arena cref) &&&
        524288#32 = arenaHdr vs2.arena cref &&& 524288#32 := by
      by_cases h0 : arenaHdr vs2.arena cref &&& 8388608#32 = 0#32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
        rw [BitVec.and_or_distrib_right,
          show (8388608#32 &&& 524288#32 : BitVec 32) = 0#32 from rfl, BitVec.or_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    have hg0 : arenaHdr vs2.arena cref &&& 524288#32 = 0#32 := by
      unfold arenaClauseGarb at hgarb; simpa using hgarb
    have h1 := hbits.1.trans hmid
    rw [hg0] at h1
    simp [h1]
  exact ⟨hlen'2, hcw', hglue.2.1, hglue.2.2, href', hgarb'⟩

private theorem viv_commit_shrink_post {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 h_end : FullHdr} {vs0 vs2 vs_end : ArrVals} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {r : BitVec 64} {m_end : Mem 64}
    (hb_end : DenseHdrBounds h_end) (hlen_end : ArrLensOk h_end vivCommitArrs vs_end)
    (hcw_end : CoreWitnessInv F0 F_cur h_end vs_end)
    (hfd_end : VivFrameDecOk h0 vs0 → VivFrameDecOk h_end vs_end)
    (hnd_end : ArenaVarsNodup h_end.arena_len.toNat vs_end.arena)
    (hcfg02 : h0.CfgEq h2) (hcfg2e : h2.CfgEq h_end)
    (hdm_end : h_end.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len)
    (hcv_e : h_end.cur_vars = h2.cur_vars) (hal_e : h_end.arena_len = h2.arena_len)
    (hfr_e : h_end.first_reducible = h2.first_reducible)
    (hpr_e : h_end.probing = h2.probing) (hfl_e : h_end.fuel = h2.fuel)
    (hcl_e : h_end.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl_e : h_end.tmp_len = h2.tmp_len) (hmcl_e : h_end.min_clr_len = h2.min_clr_len)
    (hext_e : h_end.extend_len = h2.extend_len)
    (hdw_e : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h_end vs_end)
    (hrefs_eq : arenaClauseRefs vs_end.arena h_end.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a)
    (hun_e : ∀ a, a ∉ vivCommitArrs → vs_end a = vs2 a)
    (hgu_e : vs_end.glue_used[23]? = vs0.glue_used[23]?)
    (hr : r = 1#64 ∨ r = 2#64 ∨ r = 20#64) (hr20 : r = 20#64 → F0.Unsat)
    (hQ : ∀ ret h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q ret h' vs' m')
    (hm' : (Eq (h_end.At hp) ⋆ ArrSet h_end vivCommitArrs vs_end ⋆ R) m_end) :
    Q (r, PUnit.unit) m_end :=
  hQ r h_end vs_end m_end (hcfg02.trans hcfg2e) hb_end hlen_end hcw_end hfd_end hnd_end hdm_end
    (hcv_e.trans hcv2) (hal_e.trans hal2) (hfr_e.trans hfr2) (hpr_e.trans hpr2)
    (by rw [hfl_e, hfl2]; exact Nat.le_refl _) hcl_e
    (htl_e.trans htl2) (hmcl_e.trans hmcl2) (hext_e.trans hext2) hdw_e
    hrefs_eq (viv_unowned_trans hun2 hun_e) hgu_e hr hr20 hm'

/-! ## 2. Exposed AST Abbreviations for `3 ≤ olen` Shrink Tail -/

@[expose] public noncomputable def vivCommitCopyLoopExpr
    (ar_ptr ws2_ptr : Val i64) (cref olen : Val i32)
    (K : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun Js => Blocks.cons (fun p_29 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
          args := (Arg.var p_29.fst, Arg.var olen, PUnit.unit) } fun p_30 =>
      Expr.jnz (Arg.var p_30.fst)
        (Expr.let_
           { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cref, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p_29.fst, PUnit.unit) } fun p_1 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p.fst, Arg.var p_1.fst, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
         Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var p_29.fst, PUnit.unit) } fun p_2 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p_2.fst, Arg.imm 4, PUnit.unit) } fun p_3 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var ws2_ptr, Arg.var p_3.fst, PUnit.unit) } fun p_4 =>
         Expr.load i32 (Arg.var p_4.fst) fun ld =>
         Expr.store (t := i32) (Arg.var ld) (Arg.var p.fst)
           (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p_29.fst, Arg.imm 1, PUnit.unit) } fun p =>
            Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
        K) Blocks.nil)
    (fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))

@[expose] public noncomputable def vivCommitElimCIfExpr
    (hp ar_ptr : Val i64) (cref hdr0 old_sz : Val i32)
    (K : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => K) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
        args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var hp, Arg.imm 800, PUnit.unit) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld_fl =>
       vivCommitElimCLoopExpr ld_fl ar_ptr cref old_sz Js.fst)
      (Expr.jump Js.fst PUnit.unit)

@[expose] public noncomputable def vivCommitMarkAddedIfExpr
    (hp ar_ptr : Val i64) (cref hdr0 old_sz : Val i32)
    (K : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => K) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
        args := (Arg.var p.fst, Arg.imm 0, PUnit.unit) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.group (sig := [[i32]])
        (fun Js_1 => Blocks.cons (fun p_k =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
              args := (Arg.var p_k.fst, Arg.var old_sz, PUnit.unit) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_
               { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var cref, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i32], code := OpCode.zext 32 64,
                 args := (Arg.var p_k.fst, PUnit.unit) } fun p_1 =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p.fst, Arg.var p_1.fst, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
             Expr.load i32 (Arg.var p.fst) fun ld =>
             Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
               (Arg.var hp, Arg.var ld, PUnit.unit) fun _ =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var p_k.fst, Arg.imm 1, PUnit.unit) } fun p =>
             Expr.jump Js_1.fst (Arg.var p.fst, PUnit.unit))
            (Expr.jump Js.fst PUnit.unit)) Blocks.nil)
        (fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, PUnit.unit)))
      (Expr.jump Js.fst PUnit.unit)

@[expose] public noncomputable def vivCommitPushTwoExpr (hp ws2_ptr : Val i64)
    (cref : Val i32) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var ws2_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld =>
  Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var ws2_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
  Expr.load i32 (Arg.var p.fst) fun ld_7 =>
  Expr.group (sig := [[]])
    (fun _ => Blocks.cons (fun _ =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var hp, Arg.imm 760, PUnit.unit) } fun p =>
      Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst)
        (Expr.group (sig := [[]])
           (fun _ => Blocks.cons (fun _ => Expr.ret (Arg.imm 2, PUnit.unit)) Blocks.nil)
           fun Js =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hp, Arg.imm 160, PUnit.unit) } fun p =>
           Expr.load i64 (Arg.var p.fst) fun ld =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool (by decide),
               args := (Arg.var ld, Arg.imm 0, PUnit.unit) } fun p =>
           Expr.jnz (Arg.var p.fst)
             (Expr.call (as := [i64, i64]) (bs := []) "kissat_backtrack"
               (Arg.var hp, Arg.imm 0, PUnit.unit) fun _ => Expr.jump Js.fst PUnit.unit)
             (Expr.jump Js.fst PUnit.unit))) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var ld_7, Arg.imm 2147483647, PUnit.unit) } fun p =>
    Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
      (Arg.var hp, Arg.var ld, Arg.var p.fst, Arg.var cref, Arg.imm 2, PUnit.unit) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.let_
         { sig := [i32, i32], code := OpCode.and i32,
           args := (Arg.var ld, Arg.imm 2147483647, PUnit.unit) } fun p =>
       Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
         (Arg.var hp, Arg.var ld_7, Arg.var p.fst, Arg.var cref, Arg.imm 2, PUnit.unit) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 1, PUnit.unit)) (Expr.jump Js.fst PUnit.unit))
      (Expr.jump Js.fst PUnit.unit)

@[expose] public noncomputable def vivCommitNhdrFlagsExpr (hp ar_ptr ws2_ptr : Val i64)
    (cref olen hdr0 old_sz_bv : Val i32) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i32]])
    (fun _ => Blocks.cons (fun p_39 =>
      Expr.group (sig := [[i32]])
        (fun _ => Blocks.cons (fun p_40 =>
          Expr.let_
            { sig := [i32], code := OpCode.zext 32 64,
              args := (Arg.var cref, PUnit.unit) } fun p_41 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_41.fst, Arg.imm 4, PUnit.unit) } fun p_42 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var ar_ptr, Arg.var p_42.fst, PUnit.unit) } fun p_43 =>
          Expr.store (t := i32) (Arg.var p_40.fst) (Arg.var p_43.fst)
            (vivCommitPushTwoExpr hp ws2_ptr cref)) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.and i32,
            args := (Arg.var p_39.fst, Arg.imm 8388608, PUnit.unit) } fun p_40 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
            args := (Arg.var p_40.fst, Arg.imm 0, PUnit.unit) } fun p_41 =>
        Expr.jnz (Arg.var p_41.fst)
          (Expr.let_
             { sig := [i32], code := OpCode.zext 32 64,
               args := (Arg.var cref, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p.fst, Arg.imm 3, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i32], code := OpCode.zext 32 64,
               args := (Arg.var old_sz_bv, PUnit.unit) } fun p_42 =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p.fst, Arg.var p_42.fst, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.mul i64,
               args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) } fun p =>
           Expr.let_
             { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var ar_ptr, Arg.var p.fst, PUnit.unit) } fun p =>
           Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
             (Expr.let_
                { sig := [i32, i32], code := OpCode.or i32,
                  args := (Arg.var p_39.fst, Arg.imm 8388608, PUnit.unit) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
          (Expr.jump Js.fst (Arg.var p_39.fst, PUnit.unit))) Blocks.nil)
    fun Js =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.and i32,
        args := (Arg.var hdr0, Arg.imm 4194304, PUnit.unit) } fun p_39 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
        args := (Arg.var p_39.fst, Arg.imm 0, PUnit.unit) } fun p_40 =>
    Expr.jnz (Arg.var p_40.fst)
      (Expr.let_
         { sig := [i32, i32], code := OpCode.and i32,
           args := (Arg.var hdr0, Arg.imm 524287, PUnit.unit) } fun p_41 =>
       Expr.group (sig := [[i32]])
         (fun _ => Blocks.cons (fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)) Blocks.nil)
         fun Js_in =>
         Expr.let_
           { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
             args := (Arg.var p_41.fst, Arg.var olen, PUnit.unit) } fun p_42 =>
         Expr.jnz (Arg.var p_42.fst)
           (Expr.let_
              { sig := [i32], code := OpCode.not i32,
                args := (Arg.imm 524287, PUnit.unit) } fun p_43 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var hdr0, Arg.var p_43.fst, PUnit.unit) } fun p_44 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.sub i32,
                args := (Arg.var olen, Arg.imm 1, PUnit.unit) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var p.fst, Arg.imm 524287, PUnit.unit) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.var p_44.fst, Arg.var p.fst, PUnit.unit) } fun p =>
            Expr.jump Js_in.fst (Arg.var p.fst, PUnit.unit))
           (Expr.jump Js_in.fst (Arg.var hdr0, PUnit.unit)))
      (Expr.jump Js.fst (Arg.var hdr0, PUnit.unit))

@[expose] public noncomputable def vivCommitShrinkExpr (hp ar_ptr ws2_ptr : Val i64)
    (cref olen hdr0 old_sz_bv : Val i32) : Expr Val Cont [i64] :=
  vivCommitElimCIfExpr hp ar_ptr cref hdr0 old_sz_bv
    (vivCommitCopyLoopExpr ar_ptr ws2_ptr cref olen
      (vivCommitMarkAddedIfExpr hp ar_ptr cref hdr0 old_sz_bv
        (Expr.let_
           { sig := [i32], code := OpCode.zext 32 64,
             args := (Arg.var cref, PUnit.unit) } fun p_31 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var p_31.fst, Arg.imm 2, PUnit.unit) } fun p_32 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.mul i64,
             args := (Arg.var p_32.fst, Arg.imm 4, PUnit.unit) } fun p_33 =>
         Expr.let_
           { sig := [i64, i64], code := OpCode.add i64,
             args := (Arg.var ar_ptr, Arg.var p_33.fst, PUnit.unit) } fun p_34 =>
         Expr.store (t := i32) (Arg.var olen) (Arg.var p_34.fst)
           (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var cref, PUnit.unit) } fun p_35 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_35.fst, Arg.imm 1, PUnit.unit) } fun p_36 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_36.fst, Arg.imm 4, PUnit.unit) } fun p_37 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ar_ptr, Arg.var p_37.fst, PUnit.unit) } fun p_38 =>
            Expr.store (t := i32) (Arg.imm 2) (Arg.var p_38.fst)
              (vivCommitNhdrFlagsExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv)))))

/-! ## 3. Copy Loop (`3 ≤ olen`) -/

private theorem viv_commit_copy_core_wp {Γ : Env}
    {ar_ptr ws2_ptr : BitVec 64} {cref olen : BitVec 32}
    {ar0 ws2 : List (BitVec 32)} {Rf : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {K : Expr Val Cont [i64]}
    (hcref_bd : cref.toNat + 3 + olen.toNat < 2 * dimacsBound)
    (hcref_ar : cref.toNat + 3 + olen.toNat ≤ ar0.length)
    (holen_ws : olen.toNat ≤ ws2.length)
    (hm : (array (t := i32) ar_ptr ar0 ⋆ array (t := i32) ws2_ptr ws2 ⋆ Rf) m)
    (hK : ∀ arL mL,
      arL.length = ar0.length →
      (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + olen.toNat ≤ q → arL[q]? = ar0[q]?) →
      (∀ q, q < olen.toNat → arL[cref.toNat + 3 + q]? = ws2[q]?) →
      (array (t := i32) ar_ptr arL ⋆ array (t := i32) ws2_ptr ws2 ⋆ Rf) mL →
      wp Γ Q X K mL) :
    wp Γ Q X (vivCommitCopyLoopExpr ar_ptr ws2_ptr cref olen K) m := by
  unfold vivCommitCopyLoopExpr
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (idx, _) m_c =>
    ∃ ar_c, idx.toNat ≤ olen.toNat ∧ ar_c.length = ar0.length ∧
      (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + idx.toNat ≤ q → ar_c[q]? = ar0[q]?) ∧
      (∀ q, q < idx.toNat → ar_c[cref.toNat + 3 + q]? = ws2[q]?) ∧
      (array (t := i32) ar_ptr ar_c ⋆ array (t := i32) ws2_ptr ws2 ⋆ Rf) m_c
  refine wp_loop_inv Inv (fun (idx, _) _ => olen.toNat - idx.toNat) ?_ ?_
  · intro Js hJs
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨ar0, Nat.zero_le _, rfl,
          fun _ _ => rfl, fun _ h0 => False.elim (Nat.not_lt_zero _ h0), hm⟩
  · intro Js (idx, _) m_c ⟨ar_c, hle, har_len, hout, hpref, hm_cur⟩ hstep
    rw [Blocks.get_here]
    have hsucc_bound : idx < olen → idx.toNat + 1 < 2 ^ 32 := fun hlt => by
      have := BitVec.lt_def.mp hlt; unfold dimacsBound at *; omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hlt : idx < olen := by assumption
          have hsucc := viv_commit_succ_toNat idx (hsucc_bound hlt)
          rw [hsucc]; have := BitVec.lt_def.mp hlt; omega
      · ftactic =>
          have hlt : idx < olen := by assumption
          have hlt_n : idx.toNat < olen.toNat := BitVec.lt_def.mp hlt
          have hidx_ws_lt : idx.toNat < ws2.length := by omega
          have hidx_ar_lt : cref.toNat + 3 + idx.toNat < ar_c.length := by omega
          have hsucc : (idx + 1#32).toNat = idx.toNat + 1 :=
            viv_commit_succ_toNat idx (hsucc_bound hlt)
          rename_i m' pk pk_h _ hm'
          have hidx_eq : cref.toNat + idx.toNat + 3 = cref.toNat + 3 + idx.toNat := by omega
          rw [pk_h, hidx_eq] at hm'
          let ar_nxt := ar_c.set (cref.toNat + 3 + idx.toNat) (ws2[idx.toNat]'hidx_ws_lt)
          have hnxt_len : ar_nxt.length = ar0.length := by simp [ar_nxt, har_len]
          have hout_nxt : ∀ q,
              q < cref.toNat + 3 ∨ cref.toNat + 3 + (idx + 1).toNat ≤ q →
              ar_nxt[q]? = ar0[q]? := by
            intro q hq; change _ ∨ cref.toNat + 3 + (idx + 1#32).toNat ≤ q at hq
            rw [hsucc] at hq
            rw [List.getElem?_set_ne (by omega)]; exact hout q (by omega)
          have hpref_nxt : ∀ q, q < (idx + 1).toNat →
              ar_nxt[cref.toNat + 3 + q]? = ws2[q]? := by
            intro q hq; change q < (idx + 1#32).toNat at hq
            rw [hsucc] at hq
            by_cases hqe : q = idx.toNat
            · subst hqe
              rw [List.getElem?_set_self hidx_ar_lt, List.getElem?_eq_getElem hidx_ws_lt]
            · rw [List.getElem?_set_ne (by omega)]; exact hpref q (by omega)
          refine ⟨ar_nxt, by change (idx + 1#32).toNat ≤ olen.toNat; rw [hsucc]; omega,
            hnxt_len, hout_nxt, hpref_nxt, by simpa only [sep_assoc] using hm'⟩
      · ftactic =>
          have hnlt : ¬(idx < olen) := by assumption
          have heq : idx.toNat = olen.toNat := by rw [BitVec.lt_def] at hnlt; omega
          rw [heq] at hout hpref
          exact hK ar_c m_c har_len hout hpref hm_cur

private theorem viv_commit_copy_loop_wp {Γ : Env}
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen : BitVec 32}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {K : Expr Val Cont [i64]}
    (_hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr) (hws2_ptr : h.work_stk2 = ws2_ptr)
    (hcref_bd : cref.toNat + 3 + olen.toNat < 2 * dimacsBound)
    (hcref_ar : cref.toNat + 3 + olen.toNat ≤ vs.arena.length)
    (holen_mv : olen.toNat ≤ h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ arL mL,
      arL.length = vs.arena.length →
      (∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + olen.toNat ≤ q → arL[q]? = vs.arena[q]?) →
      (∀ q, q < olen.toNat → arL[cref.toNat + 3 + q]? = vs.work_stk2[q]?) →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with arena := arL } ⋆ R) mL →
      wp Γ Q X K mL) :
    wp Γ Q X (vivCommitCopyLoopExpr ar_ptr ws2_ptr cref olen K) m := by
  have hm_c := viv_commit_carve_arena_ws2 hm
  rw [har_ptr, hws2_ptr] at hm_c
  have hws2_len : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  refine viv_commit_copy_core_wp (ar0 := vs.arena) (ws2 := vs.work_stk2)
    hcref_bd hcref_ar (by omega)
    (Rf := Eq (h.At hp) ⋆ ArrSet h vivCommitArenaWs2Rem vs ⋆ R)
    (by framecalc using hm_c) fun ar_c m_c har_len hout hpref hm_cur => ?_
  rw [← har_ptr, ← hws2_ptr] at hm_cur
  have hrem : ArrSet h vivCommitArenaWs2Rem vs =
      ArrSet h vivCommitArenaWs2Rem { vs with arena := ar_c } := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun h => by subst h; simp [vivCommitArenaWs2Rem] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  have hm_cur' : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar_c ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h vivCommitArenaWs2Rem { vs with arena := ar_c } ⋆ R) m_c := by
    rw [← hrem]; framecalc using hm_cur
  exact hK ar_c m_c har_len hout hpref
    (viv_commit_merge_arena_ws2 (h := h) (vs := { vs with arena := ar_c }) hm_cur')

/-! ## 4. Irredundant `FL_ELIM_C` & `mark_added_literal` Loops (`3 ≤ olen`) -/

public theorem viv_commit_elim_c_if_wp {Γ : Env}
    {hp ar_ptr : BitVec 64} {cref hdr0 old_sz : BitVec 32} {K : Expr Val Cont [i64]}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr)
    (hbd_ar : cref.toNat + 3 + old_sz.toNat ≤ vs.arena.length)
    (hbd_sz : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
    (hlits : ∀ k < old_sz.toNat, ∀ hk : cref.toNat + 3 + k < vs.arena.length,
      (vs.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h.max_vars.toNat)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ fl' m',
      fl'.length = vs.flags.length →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with flags := fl' } ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X (vivCommitElimCIfExpr hp ar_ptr cref hdr0 old_sz K) m := by
  unfold vivCommitElimCIfExpr
  rw [← har_ptr]
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  refine wp_join0 (fun m' => ∃ fl', fl'.length = vs.flags.length ∧
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs { vs with flags := fl' } ⋆ R) m') ?_ ?_
  · intro _ m' ⟨fl', hfl', hm'⟩
    rw [Blocks.get_here]
    exact hK fl' m' hfl' hm'
  · intro Js hJs
    have hms : (Eq (h.At hp) ⋆ (ArrSet h vivCommitArrs vs ⋆ R)) m := by
      simpa only [sep_assoc] using hm
    clear hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmc : (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.flags vs.flags ⋆
              (Eq (h.At hp) ⋆ ArrSet h vivCommitArenaFlagsRem vs ⋆ R)) m := by
            have h1 := viv_commit_carve_arena_flags (by simpa only [sep_assoc] using hms)
            framecalc using h1
          clear hms
          refine viv_commit_elim_c_loop_wp hfl_len hb.max_vars_lt hbd_ar hbd_sz hlits hmc ?_
          intro fl' m' hfl' hm'
          let vs' := { vs with flags := fl' }
          have hrem : ArrSet h vivCommitArenaFlagsRem vs = ArrSet h vivCommitArenaFlagsRem vs' := by
            refine ArrSet.congr_vals fun a ha => ?_
            have hne : a ≠ .flags := fun heq => by
              subst heq; simp [vivCommitArenaFlagsRem] at ha
            cases a <;> first | exact False.elim (hne rfl) | rfl
          rw [hrem] at hm'
          have hm_m := viv_commit_merge_arena_flags (h := h) (vs := vs')
            (by change (Eq (h.At hp) ⋆ array (t := i32) h.arena vs'.arena ⋆
                  array (t := i32) h.flags vs'.flags ⋆
                  ArrSet h vivCommitArenaFlagsRem vs' ⋆ R) m'
                framecalc using hm')
          exact hJs m' ⟨fl', hfl', hm_m⟩
      · ftactic =>
          have hvs_id : { vs with flags := vs.flags } = vs := by cases vs; rfl
          exact ⟨vs.flags, rfl, by rw [hvs_id]; simpa only [sep_assoc] using hms⟩

private theorem viv_commit_mark_added_if_wp {Γ : Env}
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    {hp ar_ptr : BitVec 64} {cref hdr0 old_sz : BitVec 32} {K : Expr Val Cont [i64]}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hb : DenseHdrBounds h) (hlen : ArrLensOk h vivCommitArrs vs)
    (har_ptr : h.arena = ar_ptr)
    (hbd_ar : cref.toNat + 3 + old_sz.toNat ≤ vs.arena.length)
    (hbd_sz : cref.toNat + 3 + old_sz.toNat < 2 * dimacsBound)
    (hm : (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs vs ⋆ R) m)
    (hK : ∀ fl' gu' m',
      fl'.length = vs.flags.length →
      gu'.length = vs.glue_used.length →
      gu'[23]? = vs.glue_used[23]? →
      (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs
        { vs with flags := fl', glue_used := gu' } ⋆ R) m' →
      wp Γ Q X K m') :
    wp Γ Q X (vivCommitMarkAddedIfExpr hp ar_ptr cref hdr0 old_sz K) m := by
  unfold vivCommitMarkAddedIfExpr
  rw [← har_ptr]
  have hMarkArr := vivMarkAddedLitArrSetSpec_of_spec vivCommitArrs_nodup
    vivMarkAddedLitArrs_sub_commit hMarkAdded
  have hfl_len : vs.flags.length = h.max_vars.toNat := hlen .flags (by decide)
  have hgu_len : vs.glue_used.length = 64 := hlen .glue_used (by decide)
  have hcv_lt32 : h.cur_vars.toNat < 2 ^ 32 := by
    have := hb.cur_vars_le; have := hb.max_vars_lt; unfold dimacsBound at *; omega
  refine wp_join0 (fun m' => ∃ fl' gu',
    fl'.length = vs.flags.length ∧ gu'.length = vs.glue_used.length ∧
    gu'[23]? = vs.glue_used[23]? ∧
    (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs
      { vs with flags := fl', glue_used := gu' } ⋆ R) m') ?_ ?_
  · intro _ m' ⟨fl', gu', hfl', hgu', hgu23', hm'⟩
    rw [Blocks.get_here]
    exact hK fl' gu' m' hfl' hgu' hgu23' hm'
  · intro Js hJs
    sym =>
      fsteps_nogrp
      · ftactic =>
          let Inv : Tup Val [i32] → Mem 64 → Prop := fun (k, _) mc =>
            ∃ fl_c gu_c, k.toNat ≤ old_sz.toNat ∧
              fl_c.length = vs.flags.length ∧ gu_c.length = vs.glue_used.length ∧
              gu_c[23]? = vs.glue_used[23]? ∧
              (Eq (h.At hp) ⋆ ArrSet h vivCommitArrs
                { vs with flags := fl_c, glue_used := gu_c } ⋆ R) mc
          refine wp_loop_inv Inv (fun (k, _) _ => old_sz.toNat - k.toNat) ?_ ?_
          · intro Js1 hJs1
            sym =>
              fsteps_nogrp
              ftactic =>
                have hvs_id : { vs with flags := vs.flags, glue_used := vs.glue_used } = vs := by
                  cases vs; rfl
                exact ⟨vs.flags, vs.glue_used, Nat.zero_le _, rfl, rfl, rfl,
                  by rw [hvs_id]; exact hm⟩
          · intro Js1 (k, _) mc ⟨fl_c, gu_c, hk_le, hfl_c, hgu_c, hgu23_c, hmc⟩ hstep
            rw [Blocks.get_here]
            let vs_c := { vs with flags := fl_c, glue_used := gu_c }
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlt : k < old_sz := by assumption
                  have hlt_n : k.toNat < old_sz.toNat := BitVec.lt_def.mp hlt
                  have hidx_ar : ((BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 k) *
                      4#64).toNat / 4 = cref.toNat + 3 + k.toNat :=
                    viv_commit_word_off2 cref k 3 (by omega)
                  have hidx_ca : cref.toNat + k.toNat + 3 < vs_c.arena.length := by
                    change cref.toNat + k.toNat + 3 < vs.arena.length; omega
                  have hsucc : (k + 1#32).toNat = k.toNat + 1 :=
                    viv_commit_succ_toNat k (by have := old_sz.isLt; omega)
                  have hmc_a := viv_commit_carve_arena (h := h) (vs := vs_c) hmc
                  clear hmc
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hmc_m := viv_commit_merge_arena (h := h) (vs := vs_c) hmc_a
                      clear hmc_a
                      let lit := vs_c.arena[cref.toNat + k.toNat + 3]'hidx_ca
                      refine wp_call_of_spec _ _ (hMarkArr (hp, lit, PUnit.unit) mc _ X ?_)
                      refine ⟨h, vs_c, R, hcv_lt32,
                        by change h.cur_vars.toNat ≤ fl_c.length
                           rw [hfl_c, hfl_len]; exact hb.cur_vars_le,
                        by change gu_c.length = 64; rw [hgu_c, hgu_len], hmc_m, ?_⟩
                      dsimp only
                      split
                      · sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have _hh : (k + 1 : BitVec 32) = k + 1#32 := rfl
                              rw [_hh, hsucc]; omega
                          · ftactic =>
                              refine ⟨fl_c, gu_c, ?_, hfl_c, hgu_c, hgu23_c, hmc_m⟩
                              have _hh : (k + 1 : BitVec 32) = k + 1#32 := rfl
                              rw [_hh, hsucc]; omega
                      · intro m' hm'
                        let v := lit.toNat / 2
                        let fv := vs_c.flags[v]?.getD 0#32
                        let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
                        let fl_n := vs_c.flags.set v (fv ||| 8#32 ||| fbit)
                        let gu_n := if (fv &&& fbit) = 0#32 then
                            Limits.extSet64List vs_c.glue_used 24
                              (Limits.extGet64Val vs_c.glue_used 24 + 1#64)
                          else vs_c.glue_used
                        have hfl_n : fl_n.length = vs.flags.length := by
                          simp only [fl_n, List.length_set]; exact hfl_c
                        have hgu_n : gu_n.length = vs.glue_used.length := by
                          dsimp only [gu_n]
                          split
                          · simp only [Limits.extSet64List, List.length_set]
                            exact hgu_c
                          · exact hgu_c
                        have hgu23_n : gu_n[23]? = vs.glue_used[23]? := by
                          dsimp only [gu_n]
                          split
                          · simp only [Limits.extSet64List]
                            rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
                            exact hgu23_c
                          · exact hgu23_c
                        have hvs_eq : { vs_c with flags := fl_n, glue_used := gu_n } =
                            { vs with flags := fl_n, glue_used := gu_n } := by
                          cases vs; rfl
                        rw [hvs_eq] at hm'
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have _hh : (k + 1 : BitVec 32) = k + 1#32 := rfl
                              rw [_hh, hsucc]; omega
                          · ftactic =>
                              refine ⟨fl_n, gu_n, ?_, hfl_n, hgu_n, hgu23_n, hm'⟩
                              have _hh : (k + 1 : BitVec 32) = k + 1#32 := rfl
                              rw [_hh, hsucc]; omega
              · ftactic =>
                  exact ⟨fl_c, gu_c, hfl_c, hgu_c, hgu23_c, hmc⟩
      · ftactic =>
          have hvs_id : { vs with flags := vs.flags, glue_used := vs.glue_used } = vs := by
            cases vs; rfl
          exact ⟨vs.flags, vs.glue_used, rfl, rfl, rfl, by rw [hvs_id]; exact hm⟩

/-! ## 5. Push-Watch Pair + OOM Backtrack -/

private theorem viv_commit_push_two_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {hp ws2_ptr : BitVec 64} {cref : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h3 : FullHdr} {vs0 vs3 : ArrVals}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb3 : DenseHdrBounds h3) (hlen3 : ArrLensOk h3 vivCommitArrs vs3)
    (hcw3 : CoreWitnessInv F0 F_cur h3 vs3)
    (hfd3 : VivFrameDecOk h0 vs0 → VivFrameDecOk h3 vs3)
    (hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena)
    (hcfg03 : h0.CfgEq h3) (hdm3 : h3.dense_mode = 0#64)
    (hcv3 : h3.cur_vars = h0.cur_vars) (hal3 : h3.arena_len = h0.arena_len)
    (hfr3 : h3.first_reducible = h0.first_reducible)
    (hpr3 : h3.probing = h0.probing) (hfl3 : h3.fuel = h0.fuel)
    (hcl3 : h3.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl3 : h3.tmp_len = h0.tmp_len) (hmcl3 : h3.min_clr_len = h0.min_clr_len)
    (hext3 : h3.extend_len = h0.extend_len) (hoom3 : h3.oom = 0#64)
    (hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h3 vs3)
    (habs3 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h3.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs3.watch_stk (watchOff vs3.watch_vec l)
        (watchSize vs3.watch_vec l), pr.2 ≠ cref)
    (hl0_lt : (vs3.work_stk2[0]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat)
    (hl1_lt : (vs3.work_stk2[1]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat)
    (hl0_slot : (vs3.arena[cref.toNat + 3]?.getD 0#32).toNat = (vs3.work_stk2[0]?.getD 0#32).toNat)
    (hl1_slot : (vs3.arena[cref.toNat + 4]?.getD 0#32).toNat = (vs3.work_stk2[1]?.getD 0#32).toNat)
    (hne_lits : vs3.work_stk2[0]?.getD 0#32 ≠ vs3.work_stk2[1]?.getD 0#32)
    (hgarb3 : arenaClauseGarb vs3.arena cref.toNat = false)
    (hws2_ptr : h3.work_stk2 = ws2_ptr)
    (hrefs3 : arenaClauseRefs vs3.arena h3.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun3 : ∀ a, a ∉ vivCommitArrs → vs3 a = vs0 a)
    (hgu3 : vs3.glue_used[23]? = vs0.glue_used[23]?)
    (hcref_ne : cref ≠ 4294967295#32) (hcref_lt : cref.toNat < 2147483648)
    (href3 : cref.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat)
    (hmv_pos : 0 < h3.max_vars.toNat)
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm3 : (Eq (h3.At hp) ⋆ ArrSet h3 vivCommitArrs vs3 ⋆ R) m3) :
    wp Γ Q X (vivCommitPushTwoExpr hp ws2_ptr cref) m3 := by
  unfold vivCommitPushTwoExpr
  rw [← hws2_ptr]
  have hws3_len : vs3.work_stk2.length = 2 * h3.max_vars.toNat := hlen3 .work_stk2 (by decide)
  have h0_lt : 0 < vs3.work_stk2.length := by omega
  have h1_lt : 1 < vs3.work_stk2.length := by omega
  have hs0 : (BitVec.signExtend 64 (0#32) * 4#64).toNat / 4 = 0 := by decide
  have hs1 : (BitVec.signExtend 64 (1#32) * 4#64).toNat / 4 = 1 := by decide
  have hcarve_w := ArrSet.carve (h := h3) (as := vivCommitArrs) (vs := vs3)
    [.work_stk2] (by decide) vivCommitArrs_nodup (by decide)
  have hm3_w : (Eq (h3.At hp) ⋆ array (t := i32) h3.work_stk2 vs3.work_stk2 ⋆
      ArrSet h3 (vivCommitArrs.filter (· ∉ [.work_stk2])) vs3 ⋆ R) m3 := by
    rw [hcarve_w] at hm3
    simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm3
  clear hm3
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm3_m : (Eq (h3.At hp) ⋆ ArrSet h3 vivCommitArrs vs3 ⋆ R) m3 := by
        rw [hcarve_w]
        simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm3_w
      clear hm3_w
      have hw3 : WatchesInv F_cur h3.cur_vars.toNat h3.arena_len.toNat h3.wlen.toNat
          vs3.arena vs3.watch_vec vs3.watch_stk := by
        have := hcw3.watches; unfold ModeWatchesInv at this; simpa [hdm3] using this
      let l0 := vs3.work_stk2[0]'h0_lt
      let l1 := vs3.work_stk2[1]'h1_lt
      have hl0_lt' : l0.toNat < 2 * h3.cur_vars.toNat := by
        simpa only [l0, List.getElem?_eq_getElem h0_lt, Option.getD_some] using hl0_lt
      have hl1_lt' : l1.toNat < 2 * h3.cur_vars.toNat := by
        simpa only [l1, List.getElem?_eq_getElem h1_lt, Option.getD_some] using hl1_lt
      have hl0_slot' : (vs3.arena[cref.toNat + 3]?.getD 0#32).toNat = l0.toNat := by
        simpa only [l0, List.getElem?_eq_getElem h0_lt, Option.getD_some] using hl0_slot
      have hl1_slot' : (vs3.arena[cref.toNat + 4]?.getD 0#32).toNat = l1.toNat := by
        simpa only [l1, List.getElem?_eq_getElem h1_lt, Option.getD_some] using hl1_slot
      have hne_lits' : l0 ≠ l1 := by
        simpa only [l0, l1, List.getElem?_eq_getElem h0_lt, List.getElem?_eq_getElem h1_lt,
          Option.getD_some] using hne_lits
      refine wp_join_group (ts := []) (fun _ m_o =>
        ∃ h_o vs_o,
          h3.CfgEq h_o ∧ DenseHdrBounds h_o ∧ ArrLensOk h_o vivCommitArrs vs_o ∧
          CoreWitnessInv F0 F_cur h_o vs_o ∧ ArenaVarsNodup h_o.arena_len.toNat vs_o.arena ∧
          h_o.dense_mode = 0#64 ∧ h_o.cur_vars = h3.cur_vars ∧
          h_o.arena_len = h3.arena_len ∧ h_o.first_reducible = h3.first_reducible ∧
          h_o.probing = h3.probing ∧ h_o.fuel = h3.fuel ∧
          h_o.tmp_len = h3.tmp_len ∧ h_o.min_clr_len = h3.min_clr_len ∧
          h_o.extend_len = h3.extend_len ∧
          (DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk (h_o.set_oom 1#64) vs_o) ∧
          arenaClauseRefs vs_o.arena h_o.arena_len.toNat =
            arenaClauseRefs vs0.arena h0.arena_len.toNat ∧
          (∀ a, a ∉ vivCommitArrs → vs_o a = vs3 a) ∧
          vs_o.glue_used = vs3.glue_used ∧
          (Eq (h_o.At hp) ⋆ ArrSet h_o vivCommitArrs vs_o ⋆ R) m_o) ?_ ?_
      · intro _ _ m_o ⟨h_o, vs_o, hcfg_o, hb_o, hlen_o, hcw_o, hnd_o, hdm_o,
          hcv_o, hal_o, hfr_o, hpr_o, hfl_o, htl_o, hmcl_o, hext_o, hdw_o, hrefs_o, hun_o, hgu_o,
          hm_o⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m_oom hm_oom
            let h_oom := h_o.set_oom 1#64
            have hcfg_oom : h_o.CfgEq h_oom := by rfl
            have hb_oom : DenseHdrBounds h_oom :=
              viv_denseHdrBounds_of_same hb_o rfl rfl rfl rfl rfl rfl rfl rfl
            have hlen_oom := viv_arrLensOk_set_meta hlen_o hcfg_oom
            have hcw_oom : CoreWitnessInv F0 F_cur h_oom vs_o :=
              viv_commit_cw_with_watches hcw_o rfl rfl rfl rfl
                (fun hinc => hcw_o.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl
                hcw_o.watches
            rw [ArrSet.congr_hdr (h := h_o) (h' := h_oom) rfl] at hm_oom
            have hm_oom' : (Eq (h_oom.At hp) ⋆ ArrSet h_oom vivCommitArrs vs_o ⋆ R) m_oom := by
              simpa only [sep_assoc] using hm_oom
            clear hm_oom
            refine wp_join0 (fun m_fin =>
              ∃ h_fin vs_fin,
                h_oom.CfgEq h_fin ∧ DenseHdrBounds h_fin ∧ ArrLensOk h_fin vivCommitArrs vs_fin ∧
                CoreWitnessInv F0 F_cur h_fin vs_fin ∧
                h_fin.cur_level = 0#64 ∧
                h_fin.dense_mode = 0#64 ∧ h_fin.cur_vars = h_oom.cur_vars ∧
                h_fin.arena_len = h_oom.arena_len ∧
                h_fin.first_reducible = h_oom.first_reducible ∧
                h_fin.probing = h_oom.probing ∧
                h_fin.fuel = h_oom.fuel ∧ h_fin.tmp_len = h_oom.tmp_len ∧
                h_fin.min_clr_len = h_oom.min_clr_len ∧ h_fin.extend_len = h_oom.extend_len ∧
                (DenseWatchLargeOk h_oom vs_o → DenseWatchLargeOk h_fin vs_fin) ∧
                vs_fin.arena = vs_o.arena ∧ vs_fin.glue_used = vs_o.glue_used ∧
                (∀ a, a ∉ vivCommitArrs → vs_fin a = vs_o a) ∧
                (Eq (h_fin.At hp) ⋆ ArrSet h_fin vivCommitArrs vs_fin ⋆ R) m_fin) ?_ ?_
            · intro _ m_fin ⟨h_fin, vs_fin, hcfg_fin, hb_fin, hlen_fin, hcw_fin, hl_fin,
                hdm_fin, hcv_fin, hal_fin, hfr_fin, hpr_fin, hfl_fin, htl_fin, hmcl_fin, hext_fin,
                hdw_fin, har_fin, hgu_fin, hun_fin, hm_fin⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hnd_fin : ArenaVarsNodup h_fin.arena_len.toNat vs_fin.arena := by
                    rw [har_fin, hal_fin]; exact hnd_o
                  have hrefs_fin : arenaClauseRefs vs_fin.arena h_fin.arena_len.toNat =
                      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
                    rw [har_fin, hal_fin]; exact hrefs_o
                  exact viv_commit_shrink_post hb_fin hlen_fin hcw_fin
                    (fun _ => viv_frameDecOk_of_curLevel_zero hl_fin) hnd_fin hcfg03
                    (FullHdr.CfgEq.trans (FullHdr.CfgEq.trans hcfg_o hcfg_oom) hcfg_fin)
                    hdm_fin hcv3 hal3 hfr3 hpr3 hfl3
                    htl3 hmcl3 hext3
                    (hcv_fin.trans hcv_o) (hal_fin.trans hal_o) (hfr_fin.trans hfr_o)
                    (hpr_fin.trans hpr_o)
                    (hfl_fin.trans hfl_o) (by rw [hl_fin]; exact Nat.zero_le _)
                    (htl_fin.trans htl_o) (hmcl_fin.trans hmcl_o)
                    (hext_fin.trans hext_o) (fun hdw0 => hdw_fin (hdw_o hdw0))
                    hrefs_fin hun3 (viv_unowned_trans hun_o hun_fin)
                    (by rw [hgu_fin, hgu_o]; exact hgu3)
                    (Or.inr (Or.inl rfl)) (fun h20 => False.elim (by cases h20)) hQ hm_fin
            · intro Js_bt hJs_bt
              refine viv_commit_backtrack_zero_wp hBt (Or.inl rfl) hb_oom hlen_oom hcw_oom
                hm_oom' ?_
              intro h_fin vs_fin m_fin hcfg_fin hb_fin hlen_fin hcw_fin hl_fin hdm_fin hcv_fin
                hal_fin hfr_fin hpr_fin hfl_fin htl_fin hmcl_fin hext_fin _ hdw_fin _
                har_fin _ hgu_fin hun_fin hm_fin
              exact hJs_bt m_fin ⟨h_fin, vs_fin, hcfg_fin, hb_fin, hlen_fin, hcw_fin, hl_fin,
                hdm_fin.trans hdm_o, hcv_fin, hal_fin, hfr_fin, hpr_fin, hfl_fin,
                htl_fin, hmcl_fin, hext_fin, hdw_fin, har_fin, hgu_fin, hun_fin, hm_fin⟩
      · intro Js hJs
        sym =>
          fsteps_nogrp
          ftactic =>
            refine viv_push_watch_one_wp hPush vivCommitArrs_nodup (by decide)
              hb3 hlen3 (viv_commit_pw_mask_ne_ff l1) (viv_commit_pw_mask_bit31 l1)
              hcref_ne hcref_lt href3 hw3 hm3_m ?_
            intro ok1 wlen1 wus1 wv1 ws1 wso1 m1 hcfg34 hb4 hlen4 hw4 hpw1 hm4
            let h4 := (h3.set_wlen wlen1).set_wusable wus1
            let vs4 := { vs3 with watch_vec := wv1, watch_stk := ws1, wsort := wso1 }
            have hdm4 : h4.dense_mode = 0#64 := hdm3
            have hoom4 : h4.oom = 0#64 := hoom3
            have hmw4 : ModeWatchesInv F_cur h4.cur_vars.toNat h4.arena_len.toNat h4.wlen.toNat
                h4.dense_mode vs4.arena wv1 ws1 := by
              unfold ModeWatchesInv; rw [ite_eq_left_of_eq_true _ _ (eq_true hdm4)]; exact hw4
            have hcw4 : CoreWitnessInv F0 F_cur h4 vs4 := viv_commit_cw_with_watches hcw3
              rfl rfl rfl rfl (fun hinc => hcw3.inconsistent_sound hinc)
              rfl rfl rfl rfl rfl rfl rfl hmw4
            have hun4 : ∀ a, a ∉ vivCommitArrs → vs4 a = vs3 a := fun a ha => by
              cases a <;> first | rfl | exact absurd (by decide) ha
            have hw0_1_lt : (l1 &&& 0x7FFFFFFF#32).toNat < 2 * h3.cur_vars.toNat :=
              Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl1_lt'
            have hw0_1_f : ((l1 &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
              rw [BitVec.and_assoc,
                show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl, BitVec.and_zero]
            cases ok1
            · have hpw1_f : Dense.PushWatchPost h3 vs3.watch_vec vs3.watch_stk l0
                  (l1 &&& 0x7FFFFFFF#32) cref 2#32 false h4.wlen vs4.watch_vec vs4.watch_stk
                  vs4.wsort :=
                hpw1
              have hdw_o1 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk (h4.set_oom 1#64) vs4 := by
                intro hdw0
                exact viv_denseWatchLargeOk_push_one_oom
                  (habs3 hdw0 l0.toNat hl0_lt') (hdw3 hdw0) hdm3 href3 rfl hl0_lt' hw0_1_lt
                  hw0_1_f hw3 hpw1_f rfl rfl hdm4
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨h4, vs4, hcfg34, hb4, hlen4, hcw4, hnd3, hdm4,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdw_o1, hrefs3, hun4, rfl, hm4⟩
            · have hpw1_t : Dense.PushWatchPost h3 vs3.watch_vec vs3.watch_stk l0
                  (l1 &&& 0x7FFFFFFF#32) cref 2#32 true h4.wlen vs4.watch_vec vs4.watch_stk
                  vs4.wsort :=
                hpw1
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine viv_push_watch_one_wp hPush vivCommitArrs_nodup (by decide)
                    hb4 hlen4 (viv_commit_pw_mask_ne_ff l0) (viv_commit_pw_mask_bit31 l0)
                    hcref_ne hcref_lt href3 hw4 hm4 ?_
                  intro ok2 wlen2 wus2 wv2 ws2 wso2 m2 hcfg45 hb5 hlen5 hw5 hpw2 hm5
                  let h5 := (h4.set_wlen wlen2).set_wusable wus2
                  let vs5 := { vs4 with watch_vec := wv2, watch_stk := ws2, wsort := wso2 }
                  have hdm5 : h5.dense_mode = 0#64 := hdm3
                  have hoom5 : h5.oom = 0#64 := hoom4
                  have hmw5 : ModeWatchesInv F_cur h5.cur_vars.toNat h5.arena_len.toNat
                      h5.wlen.toNat h5.dense_mode vs5.arena wv2 ws2 := by
                    unfold ModeWatchesInv; rw [ite_eq_left_of_eq_true _ _ (eq_true hdm5)]; exact hw5
                  have hcw5 : CoreWitnessInv F0 F_cur h5 vs5 := viv_commit_cw_with_watches hcw4
                    rfl rfl rfl rfl (fun hinc => hcw4.inconsistent_sound hinc)
                    rfl rfl rfl rfl rfl rfl rfl hmw5
                  have hun5 : ∀ a, a ∉ vivCommitArrs → vs5 a = vs3 a := fun a ha => by
                    have h54 : vs5 a = vs4 a := by
                      cases a <;> first | rfl | exact absurd (by decide) ha
                    exact h54.trans (hun4 a ha)
                  have hw0_2_lt : (l0 &&& 0x7FFFFFFF#32).toNat < 2 * h4.cur_vars.toNat :=
                    Nat.lt_of_le_of_lt (by rw [BitVec.toNat_and]; exact Nat.and_le_left) hl0_lt'
                  have hw0_2_f : ((l0 &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
                    rw [BitVec.and_assoc,
                      show (0x7FFFFFFF#32 &&& 0x80000000#32 : BitVec 32) = 0#32 from rfl,
                      BitVec.and_zero]
                  cases ok2
                  · have hpw2_f : Dense.PushWatchPost h4 vs4.watch_vec vs4.watch_stk l1
                        (l0 &&& 0x7FFFFFFF#32) cref 2#32 false h5.wlen vs5.watch_vec vs5.watch_stk
                        vs5.wsort :=
                      hpw2
                    have hdw_o2 : DenseWatchLargeOk h0 vs0 →
                        DenseWatchLargeOk (h5.set_oom 1#64) vs5 := by
                      intro hdw0
                      have hdw4' : DenseWatchLargeOk h4 vs4 := viv_denseWatchLargeOk_push_one_ok
                        (habs3 hdw0 l0.toNat hl0_lt') (hdw3 hdw0) hdm3 hdm4 rfl rfl hoom3 hoom4
                        rfl rfl href3 hl0_lt' hw0_1_lt hw0_1_f (Or.inl hl0_slot') hw3 hpw1_t
                      have habs4 : ∀ pr ∈ arenaWatchLargePairs vs4.watch_stk
                          (watchOff vs4.watch_vec l1.toNat) (watchSize vs4.watch_vec l1.toNat),
                          pr.2 ≠ cref := by
                        intro pr hmem
                        obtain ⟨_, _, _, _, _, hoth, _, _⟩ := hpw1_t
                        have hne : l1.toNat ≠ l0.toNat :=
                          fun h => hne_lits' (BitVec.eq_of_toNat_eq h).symm
                        obtain ⟨hsz, hpre⟩ := hoth l1.toNat hl1_lt' hne
                        have hmem0 : pr ∈ arenaWatchLargePairs vs3.watch_stk
                            (watchOff vs3.watch_vec l1.toNat)
                            (watchSize vs3.watch_vec l1.toNat) := by
                          rwa [hsz, arenaWatchLargePairs_congr_slice hpre] at hmem
                        exact habs3 hdw0 l1.toNat hl1_lt' pr hmem0
                      exact viv_denseWatchLargeOk_push_one_oom habs4 hdw4' hdm4 href3 rfl
                        hl1_lt' hw0_2_lt hw0_2_f hw4 hpw2_f rfl rfl hdm5
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨h5, vs5, hcfg34.trans hcfg45, hb5, hlen5, hcw5,
                          hnd3, hdm5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdw_o2, hrefs3, hun5,
                          rfl, hm5⟩
                  · have hpw2_t : Dense.PushWatchPost h4 vs4.watch_vec vs4.watch_stk l1
                        (l0 &&& 0x7FFFFFFF#32) cref 2#32 true h5.wlen vs5.watch_vec vs5.watch_stk
                        vs5.wsort :=
                      hpw2
                    have hdw_ok2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h5 vs5 :=
                      fun hdw0 =>
                        viv_denseWatchLargeOk_push_two_ok (h0 := h3) (h1 := h4) (h2 := h5)
                          (vs0 := vs3) (vs1 := vs4) (vs2 := vs5)
                          (habs3 hdw0) (hdw3 hdw0) hdm3 hoom3 href3 hgarb3
                          (fun _ _ _ => rfl) rfl rfl hl0_lt' hl1_lt' hl0_slot' hl1_slot' hne_lits'
                          hw3 hpw1_t rfl rfl hdm4 hoom4 hw4 hpw2_t rfl rfl hdm5 hoom5
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact viv_commit_shrink_post hb5 hlen5 hcw5
                          (fun hfd => viv_frameDecOk_congr (hfd3 hfd) (Nat.le_refl _) rfl rfl rfl
                            rfl rfl)
                          hnd3 hcfg03
                          (FullHdr.CfgEq.trans hcfg34 hcfg45) hdm5 hcv3 hal3 hfr3 hpr3 hfl3 htl3
                          hmcl3 hext3
                          rfl rfl rfl rfl rfl hcl3 rfl rfl rfl hdw_ok2
                          hrefs3 hun3 hun5 hgu3 (Or.inl rfl) (fun h20 => False.elim (by cases h20))
                          hQ hm5

/-! ## 6. Shrink Glue/Shrk/Flags Entry (`3 ≤ olen`) -/

private theorem viv_commit_nhdr_core_wp {Γ : Env}
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {arL2 : List (BitVec 32)} {Rf : Mem 64 → Prop} {mL2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hsz3 : 3 ≤ old_sz_bv.toNat)
    (hcref_bd : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (hcref_lt : cref.toNat < arL2.length)
    (hpre_lt : cref.toNat + 3 + old_sz_bv.toNat - 1 < arL2.length)
    (hmL2 : (array (t := i32) ar_ptr arL2 ⋆ Rf) mL2)
    (hPost : ∀ m_f,
      let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ olen
        then hdr0 &&& ~~~524287#32 ||| (olen - 1#32) &&& 524287#32 else hdr0
      let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
      let ar_pre := if hdr0 &&& 8388608#32 = 0#32
        then arL2.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else arL2
      (array (t := i32) ar_ptr (ar_pre.set cref.toNat nh1) ⋆ Rf) m_f →
      wp Γ Q X (vivCommitPushTwoExpr hp ws2_ptr cref) m_f) :
    wp Γ Q X (vivCommitNhdrFlagsExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) mL2 := by
  unfold vivCommitNhdrFlagsExpr
  have hbits_all := viv_bv32_glue_shrk_bits hdr0 olen
  let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ olen
    then hdr0 &&& ~~~524287#32 ||| (olen - 1#32) &&& 524287#32 else hdr0
  let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
  let ar_pre := if hdr0 &&& 8388608#32 = 0#32
    then arL2.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32 else arL2
  have har_pre_len : ar_pre.length = arL2.length := by
    by_cases h0 : hdr0 &&& 8388608#32 = 0#32 <;> simp [ar_pre, h0]
  have hidx_sub : ((BitVec.setWidth 64 cref + 3#64 + BitVec.setWidth 64 old_sz_bv - 1#64) *
      4#64).toNat / 4 = cref.toNat + 3 + old_sz_bv.toNat - 1 :=
    viv_commit_word_off_sub1 cref old_sz_bv hsz3 hcref_bd
  have hidx0 : (BitVec.setWidth 64 cref * 4#64).toNat / 4 = cref.toNat := by
    simpa using viv_commit_word_off cref 0 (by omega)
  refine wp_join_group (ts := [i32]) (fun (p0, _) m_0 => m_0 = mL2 ∧ p0 = nh0) ?_ ?_
  · intro _ (p0, _) m_0 ⟨hm0_eq, hp0_eq⟩
    subst m_0; subst hp0_eq
    rw [Blocks.get_here]
    refine wp_join_group (ts := [i32]) (fun (p1, _) m_1 =>
      p1 = nh1 ∧ (array (t := i32) ar_ptr ar_pre ⋆ Rf) m_1) ?_ ?_
    · intro _ (p1, _) m_1 ⟨hp1_eq, hm_1⟩
      subst hp1_eq
      rw [Blocks.get_here]
      have hcref_pre_lt : cref.toNat < ar_pre.length := by omega
      dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i m_f pk_f pk_fh _ hm_f
          rw [pk_fh] at hm_f
          exact hPost m_f hm_f
    · intro Js_sh hJs_sh
      sym =>
        fsteps_nogrp
        · ftactic =>
            have h0 : nh0 &&& 8388608#32 = 0#32 := by assumption
            have h0_ar : hdr0 &&& 8388608#32 = 0#32 := hbits_all.2.2.2.2.2.mp h0
            rename_i m_1 pk1 pk1_h _ hm_1
            have hsub_eq : cref.toNat + old_sz_bv.toNat + 2 =
                cref.toNat + 3 + old_sz_bv.toNat - 1 := by omega
            rw [pk1_h, hsub_eq] at hm_1
            have hm_1' : (array (t := i32) ar_ptr ar_pre ⋆ Rf) m_1 := by
              dsimp only [ar_pre]; rwa [ite_eq_left_of_eq_true _ _ (eq_true h0_ar)]
            have hnh1 : nh1 = nh0 ||| 8388608#32 := by
              dsimp only [nh1]; rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
            exact ⟨hnh1.symm, hm_1'⟩
        · ftactic =>
            have hnz : ¬(nh0 &&& 8388608#32 = 0#32) := by assumption
            have hnz_ar : hdr0 &&& 8388608#32 ≠ 0#32 := fun h0 => hnz (hbits_all.2.2.2.2.2.mpr h0)
            have hm_1' : (array (t := i32) ar_ptr ar_pre ⋆ Rf) mL2 := by
              dsimp only [ar_pre]; rwa [ite_eq_right_of_eq_false _ _ (eq_false hnz_ar)]
            have hnh1 : nh1 = nh0 := by
              dsimp only [nh1]; rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)]
            exact ⟨hnh1.symm, hm_1'⟩
  · intro Js_g hJs_g
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hred : hdr0 &&& 4194304#32 ≠ 0#32 := by assumption
          refine wp_join_group (ts := [i32]) (fun (p_in, _) m_in =>
            m_in = mL2 ∧ p_in = nh0) ?_ ?_
          · intro _ (p_in, _) m_in ⟨hm_eq, hp_eq⟩
            subst m_in; subst hp_eq; rw [Blocks.get_here]
            exact hJs_g (nh0, PUnit.unit) mL2 ⟨rfl, rfl⟩
          · intro Js_in hJs_in
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hge : hdr0 &&& 524287#32 ≥ olen := by assumption
                  have hnh0 : nh0 = hdr0 &&& ~~~524287#32 ||| (olen - 1#32) &&& 524287#32 := by
                    dsimp only [nh0]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hred, hge⟩)]
                  exact ⟨rfl, hnh0.symm⟩
              · ftactic =>
                  have hnge : ¬(hdr0 &&& 524287#32 ≥ olen) := by assumption
                  have hnh0 : nh0 = hdr0 := by
                    dsimp only [nh0]
                    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hnge h.2))]
                  exact ⟨rfl, hnh0.symm⟩
      · ftactic =>
          have hnred : hdr0 &&& 4194304#32 = 0#32 := by assumption
          have hnh0 : nh0 = hdr0 := by
            dsimp only [nh0]
            rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 hnred))]
          exact ⟨rfl, hnh0.symm⟩

private theorem viv_commit_nhdr_flags_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals} {arL arL2 : List (BitVec 32)}
    {R : Mem 64 → Prop} {mL2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivCommitArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2)
    (hfd2 : VivFrameDecOk h0 vs0 → VivFrameDecOk h2 vs2)
    (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hna2 : NonActiveReason h2 vs2 cref.toNat)
    (hcfg02 : h0.CfgEq h2) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (hcl2 : h2.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (har_ptr : h2.arena = ar_ptr) (hws2_ptr : h2.work_stk2 = ws2_ptr)
    (hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (hcref_lt : cref.toNat < vs2.arena.length)
    (hcref_bd : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (hszo : old_sz_bv.toNat = arenaClauseSize vs2.arena cref.toNat)
    (holen3 : 3 ≤ olen.toNat) (holen_lt : olen.toNat < arenaClauseSize vs2.arena cref.toNat)
    (holen_mv : olen.toNat ≤ h2.max_vars.toNat)
    (harL_len : arL.length = vs2.arena.length)
    (houtL : ∀ q, q < cref.toNat + 3 ∨ cref.toNat + 3 + olen.toNat ≤ q → arL[q]? = vs2.arena[q]?)
    (hprefL : ∀ q, q < olen.toNat → arL[cref.toNat + 3 + q]? = vs2.work_stk2[q]?)
    (harL2_eq : arL2 = (arL.set (cref.toNat + 2) olen).set (cref.toNat + 1) 2#32)
    (hlits_lt : ∀ i < olen.toNat, (vs2.work_stk2[i]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat)
    (hlits_nd : ((vs2.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs2.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hmL2 : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena arL2 ⋆
      ArrSet h2 vivCommitArenaRem vs2 ⋆ R) mL2) :
    wp Γ Q X (vivCommitNhdrFlagsExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) mL2 := by
  unfold vivCommitNhdrFlagsExpr
  rw [← har_ptr, ← hws2_ptr]
  have hbits_all := viv_bv32_glue_shrk_bits hdr0 olen
  let nh0 := if hdr0 &&& 4194304#32 ≠ 0#32 ∧ hdr0 &&& 524287#32 ≥ olen
    then hdr0 &&& ~~~524287#32 ||| (olen - 1#32) &&& 524287#32 else hdr0
  let nh1 := if nh0 &&& 8388608#32 = 0#32 then nh0 ||| 8388608#32 else nh0
  have hhdr_eq : hdr0 = arenaHdr vs2.arena cref.toNat := by
    rw [hhdr0]; unfold arenaHdr
    rw [List.getElem?_eq_getElem hcref_lt, Option.getD_some]
  let ar_pre := if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
    then arL2.set (cref.toNat + 3 + old_sz_bv.toNat - 1) 4294967295#32
    else arL2
  have harL2_len : arL2.length = vs2.arena.length := by rw [harL2_eq]; simp [harL_len]
  have har2_cap : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := by
    have := hb2.arena_len_le; omega
  have hal_2bd : h2.arena_len.toNat < 2 * dimacsBound := by
    have := hb2.arena_len_le; have := hb2.arena_cap_lt; unfold dimacsBound at *; omega
  have hcv_2bd : h2.cur_vars.toNat < 2 * dimacsBound := by
    have := hb2.cur_vars_le; have := hb2.max_vars_lt; unfold dimacsBound at *; omega
  have hcb := viv_arena_clause_bounds hcw2.arena hal_len hal_2bd hcv_2bd href2 hgarb2
  have hpre_lt : cref.toNat + 3 + old_sz_bv.toNat - 1 < arL2.length := by
    rw [harL2_len, hszo]; have := hcb.1; have := hcb.2.1; omega
  have har_pre_len : ar_pre.length = vs2.arena.length := by
    by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32 <;>
      simp [ar_pre, h0, harL2_len]
  refine viv_commit_nhdr_core_wp (by rw [hszo]; exact hcb.2.1) hcref_bd
    (by rw [harL2_len]; exact hcref_lt) hpre_lt
    (Rf := Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArenaRem vs2 ⋆ R)
    (by framecalc using hmL2) fun m_f hm_f => ?_
  rw [hhdr_eq] at hm_f
  let ar_fin := ar_pre.set cref.toNat nh1
  let vs3 := { vs2 with arena := ar_fin }
  have harf_eq : ar_fin = (if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
      then ((arL.set (cref.toNat + 2) (BitVec.ofNat 32 olen.toNat)).set
        (cref.toNat + 1) 2#32).set
        (cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat - 1) 4294967295#32
      else (arL.set (cref.toNat + 2) (BitVec.ofNat 32 olen.toNat)).set
        (cref.toNat + 1) 2#32).set cref.toNat nh1 := by
    have hb_ol : BitVec.ofNat 32 olen.toNat = olen := BitVec.eq_of_toNat_eq (by simp)
    rw [hb_ol, ← harL2_eq, ← hszo]
  have har_fin_len : ar_fin.length = vs2.arena.length := by simp [ar_fin, har_pre_len]
  have hfin_sz : arenaClauseSize ar_fin cref.toNat = olen.toNat := by
    unfold arenaClauseSize
    have hget2 : ar_fin[cref.toNat + 2]? = some olen := by
      rw [show ar_fin = ar_pre.set cref.toNat nh1 from rfl, List.getElem?_set_ne (by omega)]
      have hp2 : ar_pre[cref.toNat + 2]? = arL2[cref.toNat + 2]? := by
        by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
        · simp only [ar_pre, h0, ↓reduceIte]
          rw [List.getElem?_set_ne (by rw [hszo]; omega)]
        · simp only [ar_pre, h0, ↓reduceIte]
      rw [hp2, harL2_eq, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    rw [hget2]; simp
  have hfin_end : cref.toNat + 3 + arenaClauseSize ar_fin cref.toNat ≤ ar_fin.length := by
    rw [hfin_sz, har_fin_len]; have := hcb.1; omega
  have hfin_lits : arenaClauseLits ar_fin cref.toNat =
      (vs2.work_stk2.take olen.toNat).map BitVec.toNat := by
    rw [viv_slice_eq_range_map hfin_sz (by rw [← hfin_sz]; exact hfin_end)]
    congr 1
    have hws2_len : vs2.work_stk2.length = 2 * h2.max_vars.toNat :=
      hlen2 .work_stk2 (by decide)
    have hws_le : olen.toNat ≤ vs2.work_stk2.length := by omega
    refine List.ext_getElem (by simp [hws_le]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    have hj : j < olen.toNat := by simpa using hj1
    have harf_j : ar_fin[cref.toNat + 3 + j]? = vs2.work_stk2[j]? := by
      rw [show ar_fin = ar_pre.set cref.toNat nh1 from rfl, List.getElem?_set_ne (by omega)]
      have hpj : ar_pre[cref.toNat + 3 + j]? = arL2[cref.toNat + 3 + j]? := by
        by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
        · simp only [ar_pre, h0, ↓reduceIte]
          rw [List.getElem?_set_ne (by rw [hszo]; omega)]
        · simp only [ar_pre, h0, ↓reduceIte]
      rw [hpj, harL2_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hprefL j hj
    rw [harf_j, List.getElem?_eq_getElem (by omega)]; rfl
  have hbits' : let mid := if arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
                 then arenaHdr vs2.arena cref.toNat ||| 8388608#32
                 else arenaHdr vs2.arena cref.toNat
               nh1 &&& 524288#32 = mid &&& 524288#32 ∧
                 nh1 &&& 8388608#32 = mid &&& 8388608#32 ∧
                 nh1 &&& 4194304#32 = mid &&& 4194304#32 ∧
                 nh1 &&& 2097152#32 = mid &&& 2097152#32 ∧
                 nh1 &&& 16777216#32 = mid &&& 16777216#32 := by
    rw [← hhdr_eq]
    exact ⟨hbits_all.1, hbits_all.2.1, hbits_all.2.2.1,
      hbits_all.2.2.2.1, hbits_all.2.2.2.2.1⟩
  have hcw_s := viv_commit_shrink_cw hb2 hlen2 hcw2 hnd2 hna2 hdm2 href2 hgarb2
    holen3 holen_lt harL_len houtL harf_eq hbits'
    (by rw [hfin_lits]; intro l hl
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hl
        subst hjeq
        simp only [List.length_map, List.length_take] at hj
        have hj' : j < olen.toNat := by omega
        have hlj := hlits_lt j hj'
        simp only [List.getElem_map, List.getElem_take]
        rwa [List.getElem?_eq_getElem (by
          have := hlen2 .work_stk2 (by decide); omega), Option.getD_some] at hlj)
    (by rw [hfin_lits, List.map_map]; exact hlits_nd)
    (by rw [hfin_lits]; exact hlits_ent)
  have hrem3 : ArrSet h2 vivCommitArenaRem vs2 = ArrSet h2 vivCommitArenaRem vs3 := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun h => by subst h; simp [vivCommitArenaRem] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  have hm3 : (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs3 ⋆ R) m_f := by
    have hm_f' : (Eq (h2.At hp) ⋆ array (t := i32) h2.arena ar_fin ⋆
        ArrSet h2 vivCommitArenaRem vs3 ⋆ R) m_f := by
      rw [← hrem3]; framecalc using hm_f
    exact viv_commit_merge_arena (h := h2) (vs := vs3) hm_f'
  have hlen3 := hcw_s.1
  have hcw3 := hcw_s.2.1
  have hnd3 := hcw_s.2.2.1
  have hrefs3 : arenaClauseRefs vs3.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat :=
    hcw_s.2.2.2.1.trans hrefs2
  have href3 := hcw_s.2.2.2.2.1
  have hgarb3 := hcw_s.2.2.2.2.2
  have hdw3 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs3 := by
    intro hdw0
    refine viv_denseWatchLargeOk_of_abs_upd (hdw2 hdw0) rfl rfl
      hcw_s.2.2.2.1 (habs2 hdw0) fun r hr hne => ?_
    have hwf_r := hcw2.arena.refs_wf r hr
    have hwf_c := hcw2.arena.refs_wf cref.toNat href2
    have hdisj := Forward.arenaRefs_disjoint hr href2 hne
    have hno_r := hwf_r.2.2.1
    have hno_c := hwf_c.2.2.1
    have hsz_r : 2 ≤ arenaClauseSize vs2.arena r := by have := hwf_r.2.1; omega
    have hsz_c : 2 ≤ arenaClauseSize vs2.arena cref.toNat := by have := hwf_c.2.1; omega
    have har_r : ∀ k, r ≤ k → k < r + 5 → ar_fin[k]? = vs2.arena[k]? := fun k hk1 hk2 => by
      have hout_r :
          k < cref.toNat ∨ cref.toNat + 3 + arenaClauseSize vs2.arena cref.toNat ≤ k := by
        rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega)
      rw [harf_eq, List.getElem?_set_ne (by rcases hout_r with h | h <;> omega)]
      split
      · rw [List.getElem?_set_ne (by rcases hout_r with h | h <;> omega),
          List.getElem?_set_ne (by rcases hout_r with h | h <;> omega),
          List.getElem?_set_ne (by rcases hout_r with h | h <;> omega)]
        exact houtL k
          (by rcases hout_r with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
      · rw [List.getElem?_set_ne (by rcases hout_r with h | h <;> omega),
          List.getElem?_set_ne (by rcases hout_r with h | h <;> omega)]
        exact houtL k
          (by rcases hout_r with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    exact ⟨by unfold arenaClauseGarb arenaHdr; dsimp only [vs3]
              exact congrArg (fun x => (x.getD 0#32 &&& 0x00080000#32) != 0#32)
                (har_r r (Nat.le_refl _) (by omega)),
      by dsimp only [vs3]; rw [har_r (r + 3) (by omega) (by omega)],
      by dsimp only [vs3]; rw [har_r (r + 4) (by omega) (by omega)]⟩
  have harf_slot0 : (ar_fin[cref.toNat + 3]?.getD 0#32).toNat =
      (vs2.work_stk2[0]?.getD 0#32).toNat := by
    have h0 : ar_fin[cref.toNat + 3]? = vs2.work_stk2[0]? := by
      rw [show ar_fin = ar_pre.set cref.toNat nh1 from rfl, List.getElem?_set_ne (by omega)]
      have hp0 : ar_pre[cref.toNat + 3]? = arL2[cref.toNat + 3]? := by
        by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
        · simp only [ar_pre, h0, ↓reduceIte]
          rw [List.getElem?_set_ne (by rw [hszo]; omega)]
        · simp only [ar_pre, h0, ↓reduceIte]
      rw [hp0, harL2_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hprefL 0 (by omega)
    rw [h0]
  have harf_slot1 : (ar_fin[cref.toNat + 4]?.getD 0#32).toNat =
      (vs2.work_stk2[1]?.getD 0#32).toNat := by
    have h1 : ar_fin[cref.toNat + 4]? = vs2.work_stk2[1]? := by
      rw [show ar_fin = ar_pre.set cref.toNat nh1 from rfl, List.getElem?_set_ne (by omega)]
      have hp1 : ar_pre[cref.toNat + 4]? = arL2[cref.toNat + 4]? := by
        by_cases h0 : arenaHdr vs2.arena cref.toNat &&& 8388608#32 = 0#32
        · simp only [ar_pre, h0, ↓reduceIte]
          rw [List.getElem?_set_ne (by rw [hszo]; omega)]
        · simp only [ar_pre, h0, ↓reduceIte]
      rw [hp1, harL2_eq, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hprefL 1 (by omega)
    rw [h1]
  have hne_lits2 : vs2.work_stk2[0]?.getD 0#32 ≠ vs2.work_stk2[1]?.getD 0#32 := by
    have hws2_len : vs2.work_stk2.length = 2 * h2.max_vars.toNat :=
      hlen2 .work_stk2 (by decide)
    have hws_le : olen.toNat ≤ vs2.work_stk2.length := by omega
    have h01 := (List.pairwise_iff_getElem.mp hlits_nd) 0 1
      (by simp [hws_le]; omega) (by simp [hws_le]; omega) (by omega)
    simp only [List.getElem_map, List.getElem_take] at h01
    intro heq
    apply h01
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some] at heq
    rw [heq]
  have hun3 : ∀ a, a ∉ vivCommitArrs → vs3 a = vs0 a := fun a ha => by
    have h32 : vs3 a = vs2 a := by
      cases a <;> first | rfl | exact absurd (by decide) ha
    exact h32.trans (hun2 a ha)
  have hcref_ne : cref ≠ 4294967295#32 := fun h => by
    apply hcb.2.2.2.2.2.1; rw [h]; decide
  have hcref_lt' : cref.toNat < 2147483648 := by
    have := hcb.1; have := hal_2bd; unfold dimacsBound at *; omega
  have hmv_pos : 0 < h2.max_vars.toNat := by omega
  exact viv_commit_push_two_wp hBt hPush hb2 hlen3 hcw3
    (fun hfd => viv_frameDecOk_congr (hfd2 hfd) (Nat.le_refl _) rfl rfl rfl rfl rfl)
    hnd3 hcfg02 hdm2
    hcv2 hal2 hfr2 hpr2 hfl2 hcl2 htl2 hmcl2 hext2 hoom2 hdw3 habs2
    (hlits_lt 0 (by omega)) (hlits_lt 1 (by omega))
    harf_slot0 harf_slot1 hne_lits2 hgarb3
    rfl hrefs3 hun3 hgu2 hcref_ne hcref_lt' href3 hmv_pos hQ hm3

public theorem viv_commit_shrink_wp {Γ : Env}
    (hBt : Γ.Has "kissat_backtrack" Backtrack.backtrackSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMarkAdded : Γ.Has "kissat_mark_added_literal" Limits.markAddedLiteralSpec)
    {hp ar_ptr ws2_ptr : BitVec 64} {cref olen hdr0 old_sz_bv : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h2 : FullHdr} {vs0 vs2 : ArrVals}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hb2 : DenseHdrBounds h2) (hlen2 : ArrLensOk h2 vivCommitArrs vs2)
    (hcw2 : CoreWitnessInv F0 F_cur h2 vs2)
    (hfd2 : VivFrameDecOk h0 vs0 → VivFrameDecOk h2 vs2)
    (hnd2 : ArenaVarsNodup h2.arena_len.toNat vs2.arena)
    (hna2 : NonActiveReason h2 vs2 cref.toNat)
    (hcfg02 : h0.CfgEq h2) (hdm2 : h2.dense_mode = 0#64)
    (hcv2 : h2.cur_vars = h0.cur_vars) (hal2 : h2.arena_len = h0.arena_len)
    (hfr2 : h2.first_reducible = h0.first_reducible)
    (hpr2 : h2.probing = h0.probing) (hfl2 : h2.fuel = h0.fuel)
    (hcl2 : h2.cur_level.toNat ≤ h0.cur_level.toNat)
    (htl2 : h2.tmp_len = h0.tmp_len) (hmcl2 : h2.min_clr_len = h0.min_clr_len)
    (hext2 : h2.extend_len = h0.extend_len) (hoom2 : h2.oom = 0#64)
    (hdw2 : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs2)
    (habs2 : DenseWatchLargeOk h0 vs0 → ∀ l < 2 * h2.cur_vars.toNat,
      ∀ pr ∈ arenaWatchLargePairs vs2.watch_stk (watchOff vs2.watch_vec l)
        (watchSize vs2.watch_vec l), pr.2 ≠ cref)
    (har_ptr : h2.arena = ar_ptr) (hws2_ptr : h2.work_stk2 = ws2_ptr)
    (hrefs2 : arenaClauseRefs vs2.arena h2.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hun2 : ∀ a, a ∉ vivCommitArrs → vs2 a = vs0 a)
    (hgu2 : vs2.glue_used[23]? = vs0.glue_used[23]?)
    (hcref_lt : cref.toNat < vs2.arena.length)
    (hcref_bd : cref.toNat + 3 + old_sz_bv.toNat < 2 * dimacsBound)
    (href2 : cref.toNat ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat)
    (hgarb2 : arenaClauseGarb vs2.arena cref.toNat = false)
    (hhdr0 : hdr0 = vs2.arena[cref.toNat]'hcref_lt)
    (hszo : old_sz_bv.toNat = arenaClauseSize vs2.arena cref.toNat)
    (holen3 : 3 ≤ olen.toNat) (holen_lt : olen.toNat < arenaClauseSize vs2.arena cref.toNat)
    (holen_mv : olen.toNat ≤ h2.max_vars.toNat)
    (hlits_lt : ∀ i < olen.toNat, (vs2.work_stk2[i]?.getD 0#32).toNat < 2 * h2.cur_vars.toNat)
    (hlits_nd : ((vs2.work_stk2.take olen.toNat).map fun x => x.toNat / 2).Nodup)
    (hlits_ent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs2.work_stk2.take olen.toNat).map BitVec.toNat)))
    (hQ : ∀ r h' vs' m', VivCommitPostCond F0 F_cur h0 vs0 hp R Q r h' vs' m')
    (hm2 : (Eq (h2.At hp) ⋆ ArrSet h2 vivCommitArrs vs2 ⋆ R) m2) :
    wp Γ Q X (vivCommitShrinkExpr hp ar_ptr ws2_ptr cref olen hdr0 old_sz_bv) m2 := by
  unfold vivCommitShrinkExpr
  have har2_cap : vs2.arena.length = h2.arena_cap.toNat := hlen2 .arena (by decide)
  have hal_len : h2.arena_len.toNat ≤ vs2.arena.length := by
    have := hb2.arena_len_le; omega
  have hal_2bd : h2.arena_len.toNat < 2 * dimacsBound := by
    have := hb2.arena_len_le; have := hb2.arena_cap_lt; unfold dimacsBound at *; omega
  have hcv_2bd : h2.cur_vars.toNat < 2 * dimacsBound := by
    have := hb2.cur_vars_le; have := hb2.max_vars_lt; unfold dimacsBound at *; omega
  have hcb := viv_arena_clause_bounds hcw2.arena hal_len hal_2bd hcv_2bd href2 hgarb2
  have hbd_ar2 : cref.toNat + 3 + old_sz_bv.toNat ≤ vs2.arena.length := by
    rw [hszo]; have := hcb.1; omega
  have hlits_old : ∀ k < old_sz_bv.toNat, ∀ hk : cref.toNat + 3 + k < vs2.arena.length,
      (vs2.arena[cref.toNat + 3 + k]'hk).toNat < 2 * h2.max_vars.toNat := by
    intro k hk_l hk_ar
    have hlt_cv : (vs2.arena[cref.toNat + 3 + k]'hk_ar).toNat < 2 * h2.cur_vars.toNat := by
      refine hcw2.arena.lits_lt cref.toNat href2 hgarb2 _
        ((arenaClauseLits_mem_iff (by rw [← hszo]; exact hbd_ar2)).mpr ⟨k, by omega, ?_⟩)
      rw [List.getElem?_eq_getElem hk_ar]; rfl
    have := hb2.cur_vars_le; omega
  refine viv_commit_elim_c_if_wp hb2 hlen2 har_ptr hbd_ar2 hcref_bd hlits_old hm2 ?_
  intro fl1 m2' hfl1 hm2'
  let vs2' := { vs2 with flags := fl1 }
  have hlen2' : ArrLensOk h2 vivCommitArrs vs2' := by
    refine viv_arrLensOk_with_tag hlen2 fun a _ => ?_
    cases a <;> simp only [arrset_simp, vs2']
    all_goals first | rfl | exact hfl1
  have hcref_ar : cref.toNat + 3 + olen.toNat ≤ vs2'.arena.length := by
    change cref.toNat + 3 + olen.toNat ≤ vs2.arena.length; omega
  have hcref_ol_bd : cref.toNat + 3 + olen.toNat < 2 * dimacsBound := by
    rw [hszo] at hcref_bd; omega
  refine viv_commit_copy_loop_wp hb2 hlen2' har_ptr hws2_ptr hcref_ol_bd hcref_ar holen_mv hm2' ?_
  intro arL mL harL_len houtL hprefL hmL
  let vsL := { vs2' with arena := arL }
  have hlenL : ArrLensOk h2 vivCommitArrs vsL := by
    refine viv_arrLensOk_with_tag hlen2' fun a _ => ?_
    cases a <;> simp only [arrset_simp, vsL]
    all_goals first | rfl | exact harL_len
  have hbd_arL : cref.toNat + 3 + old_sz_bv.toNat ≤ vsL.arena.length := by
    change cref.toNat + 3 + old_sz_bv.toNat ≤ arL.length; rw [harL_len]; exact hbd_ar2
  refine viv_commit_mark_added_if_wp hMarkAdded hb2 hlenL har_ptr hbd_arL hcref_bd hmL ?_
  intro fl2 gu2 mL_ma hfl2_len hgu2_len hgu23_ma hmL_ma
  let vs_base := { vs2 with flags := fl2, glue_used := gu2 }
  have hlen_base : ArrLensOk h2 vivCommitArrs vs_base := by
    refine viv_arrLensOk_with_tag hlen2 fun a _ => ?_
    cases a <;> simp only [arrset_simp, vs_base]
    all_goals first | rfl | exact hfl2_len.trans hfl1 | exact hgu2_len
  have hcw_base : CoreWitnessInv F0 F_cur h2 vs_base :=
    viv_commit_cw_with_watches hcw2 rfl rfl rfl rfl
      (fun hinc => hcw2.inconsistent_sound hinc) rfl rfl rfl rfl rfl rfl rfl hcw2.watches
  have hdw_base : DenseWatchLargeOk h0 vs0 → DenseWatchLargeOk h2 vs_base := fun hdw0 =>
    viv_denseWatchLargeOk_of_arenaKeep (hdw2 hdw0) rfl rfl rfl (fun ho => ho)
      rfl rfl rfl (fun _ _ => ⟨rfl, rfl, rfl⟩)
  have hun_base : ∀ a, a ∉ vivCommitArrs → vs_base a = vs0 a := fun a ha => by
    have hb2' : vs_base a = vs2 a := by
      cases a <;> first | rfl | exact absurd (by decide) ha
    exact hb2'.trans (hun2 a ha)
  have hvsL_eq : { vsL with flags := fl2, glue_used := gu2 } = { vs_base with arena := arL } := by
    cases vs2; rfl
  rw [hvsL_eq] at hmL_ma
  rw [← har_ptr]
  have hmL_c := viv_commit_carve_arena (h := h2) (vs := { vs_base with arena := arL }) hmL_ma
  clear hmL_ma
  have hrem_eq : ArrSet h2 vivCommitArenaRem { vs_base with arena := arL } =
      ArrSet h2 vivCommitArenaRem vs_base := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .arena := fun h => by subst h; simp [vivCommitArenaRem] at ha
    cases a <;> first | exact False.elim (hne rfl) | rfl
  rw [hrem_eq] at hmL_c
  have hidx2 : ((BitVec.setWidth 64 cref + 2#64) * 4#64).toNat / 4 = cref.toNat + 2 :=
    viv_commit_word_off cref 2 (by omega)
  have hidx1 : ((BitVec.setWidth 64 cref + 1#64) * 4#64).toNat / 4 = cref.toNat + 1 :=
    viv_commit_word_off cref 1 (by omega)
  have hcref2_lt : cref.toNat + 2 < arL.length := by omega
  have hcref1_lt : cref.toNat + 1 < (arL.set (cref.toNat + 2) olen).length := by
    simp [harL_len]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i _ pk1 pk1_h _ _ mL2 pk2 pk2_h _ hmL2
      rw [pk2_h, pk1_h] at hmL2
      exact viv_commit_nhdr_flags_wp hBt hPush hb2 hlen_base hcw_base
        (fun hfd => viv_frameDecOk_congr (hfd2 hfd) (Nat.le_refl _) rfl rfl rfl rfl rfl)
        hnd2 hna2 hcfg02 hdm2
        hcv2 hal2 hfr2 hpr2 hfl2 hcl2 htl2 hmcl2 hext2 hoom2 hdw_base habs2
        rfl hws2_ptr hrefs2 hun_base (hgu23_ma.trans hgu2) hcref_lt hcref_bd href2 hgarb2
        hhdr0 hszo holen3 holen_lt holen_mv harL_len houtL hprefL rfl
        hlits_lt hlits_nd hlits_ent hQ (by simpa only [sep_assoc] using hmL2)

end LeanQbe.T.Examples.Kissat.Proofs.Vivify
