/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_literal
public import LeanQbe.T.Examples.Kissat.Src.Deduce
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_analyze_literal`
(`Proofs.Deduce.kissat_analyze_literal`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Src.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem anaLit_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h anaLitArrs vs =
      (array (t := i8) h.mark vs.mark ⋆ array (t := i32) h.level vs.level ⋆
        array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk1 vs.work_stk1) := by
  simp only [anaLitArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private abbrev AnaLitQ (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop)
    (lit skip_var : BitVec 32) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' ws1' : List (BitVec 32))
    (tc' tl' mcl' ant' res' : BitVec 64) (m' : Mem 64),
    let h' := anaLitHdr h mcl' tc' tl' ant' res'
    let vs' := { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' }
    AnaLitOk h' vs' → AnaMarksCov h' mrk' ws1' →
    h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.tmp_len.toNat + 1 →
    tl'.toNat ≤ h.cur_vars.toNat → h.tmp_cnt.toNat ≤ tc'.toNat →
    ant' = h.ant_sz +
      (if lit.toNat / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
       then 1#64 else 0#64) →
    res' = h.res_sz +
      (if lit.toNat / 2 < h.cur_vars.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8
       then 1#64 else 0#64) →
    tc' = h.tmp_cnt +
      (if lit.toNat / 2 < h.cur_vars.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
       then 1#64 else 0#64) →
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
    (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      lit.toNat / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
      0 < (vs.level[v]?.getD 0#32).toNat ∧
      (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
    (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
      (tmp'[j]?.getD 0#32).toNat = lit.toNat ∧ lit.toNat / 2 < h.cur_vars.toNat ∧
      lit.toNat / 2 ≠ skip_var.toNat ∧ vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 ∧
      0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat ∧
      (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) →
    (ok = true → lit.toNat / 2 < h.cur_vars.toNat ∧
      (lit.toNat / 2 ≠ skip_var.toNat →
        (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
          mrk'[lit.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
        (vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 →
          (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
          (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
            tc' = h.tmp_cnt + 1#64) ∧
          (0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat →
            (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
            tl' = h.tmp_len + 1#64 ∧ tmp'[h.tmp_len.toNat]? = some lit)))) →
    (Eq (h'.At hp) ⋆ ArrSet h' anaLitArrs vs' ⋆ R) m' → Q (ok, ()) m'

private theorem anaLitHdr_self (h : FullHdr) :
    anaLitHdr h h.min_clr_len h.tmp_cnt h.tmp_len h.ant_sz h.res_sz = h := by
  cases h; rfl

private theorem list_idx_congr {α : Type _} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

private theorem bv8_zext32_eq0_iff (x : BitVec 8) :
    x.setWidth 32 = BitVec.ofNat 32 0 ↔ x = 0#8 := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))] at ht
    exact ht
  · intro h; subst h; rfl

private theorem mk_lit_ne_skip {lit skip_var : BitVec 32} (h : lit >>> 1#32 ≠ skip_var) :
    lit.toNat / 2 ≠ skip_var.toNat :=
  fun heq => h (BitVec.eq_of_toNat_eq (by rw [bv32_lshr1_toNat]; exact heq))

private theorem mk_lvl_pos {lvl : List (BitVec 32)} {v : Nat} {hv : v < lvl.length}
    (hnz : lvl[v]'hv ≠ 0#32) : 0 < (lvl[v]?.getD 0#32).toNat := by
  rw [List.getElem?_eq_getElem hv, Option.getD_some]
  exact Nat.pos_of_ne_zero fun hz => hnz (BitVec.eq_of_toNat_eq hz)

private theorem mrk_getD_ne_zero {mrk : List (BitVec 8)} {v : Nat} {hv : v < mrk.length}
    (h : mrk[v]'hv ≠ 0#8) : mrk[v]?.getD 0#8 ≠ 0#8 := by
  rwa [List.getElem?_eq_getElem hv, Option.getD_some]

private theorem lvl_lt_cur_of_le_ne {lvl : List (BitVec 32)} {v : Nat} {cl : BitVec 64}
    {hv : v < lvl.length} (hcl32 : cl.toNat < 2 ^ 32)
    (hle : ¬ cl.toNat % 2 ^ 32 < (lvl[v]'hv).toNat)
    (hne : lvl[v]'hv ≠ cl.setWidth 32) :
    (lvl[v]?.getD 0#32).toNat < cl.toNat := by
  rw [List.getElem?_eq_getElem hv, Option.getD_some]
  rw [Nat.mod_eq_of_lt hcl32] at hle
  have hle' : (lvl[v]'hv).toNat ≤ cl.toNat := Nat.le_of_not_gt hle
  refine Nat.lt_of_le_of_ne hle' fun heq => hne (BitVec.eq_of_toNat_eq ?_)
  rw [bv64_setWidth32_toNat hcl32, heq]

private theorem anaLit_ret_false {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} (lit skip_var : BitVec 32)
    (hok : AnaLitOk h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (hm : (Eq (h.At hp) ⋆ ArrSet h anaLitArrs vs ⋆ R) m)
    (hQ : AnaLitQ hp h vs R lit skip_var Q)
    (hbad : ¬ (lit.toNat / 2 < h.cur_vars.toNat ∧
      (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)) : Q (false, ()) m := by
  refine hQ false vs.mark vs.tmp_lits vs.work_stk1 h.tmp_cnt h.tmp_len h.min_clr_len
    h.ant_sz h.res_sz m ?_ ?_ (Nat.le_refl _) (by omega) hok.tmp_len_le (Nat.le_refl _)
    ?_ ?_ ?_ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ h0 hnz => absurd h0 hnz)
    (fun _ h1 h2 => by omega) (fun hc => by cases hc) ?_
  · rw [anaLitHdr_self]; exact hok
  · rw [anaLitHdr_self]; exact hcov
  · split
    · exfalso; rename_i h_and; exact hbad ⟨h_and.1, h_and.2.2⟩
    · simp
  · split
    · exfalso; rename_i h_and; exact h_and.2.2 h_and.2.1
    · simp
  · split
    · exfalso; rename_i h_and; exact h_and.2.2.1 h_and.2.1
    · simp
  · rw [anaLitHdr_self]; exact hm

private theorem anaLit_ret_lvl0 {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} (lit skip_var : BitVec 32)
    (hok : AnaLitOk h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (hm : (Eq (h.At hp) ⋆ ArrSet h anaLitArrs vs ⋆ R) m)
    (hQ : AnaLitQ hp h vs R lit skip_var Q)
    (hvlt : lit.toNat / 2 < h.cur_vars.toNat)
    (h0 : (vs.level[lit.toNat / 2]?.getD 0#32).toNat = 0) : Q (true, ()) m := by
  refine hQ true vs.mark vs.tmp_lits vs.work_stk1 h.tmp_cnt h.tmp_len h.min_clr_len
    h.ant_sz h.res_sz m ?_ ?_ (Nat.le_refl _) (by omega) hok.tmp_len_le (Nat.le_refl _)
    (by simp [h0]) ?_ ?_ (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ h0 hnz => absurd h0 hnz)
    (fun _ h1 h2 => by omega)
    (fun _ => ⟨hvlt, fun _ => ⟨fun hp0 => by omega, fun _ =>
      ⟨by omega, fun hp0 _ => by omega, fun hp0 _ => by omega⟩⟩⟩) ?_
  · rw [anaLitHdr_self]; exact hok
  · rw [anaLitHdr_self]; exact hcov
  · split
    · exfalso; rename_i h_and; exact h_and.2.2 h_and.2.1
    · simp
  · split
    · exfalso; rename_i h_and; exact h_and.2.2.1 h_and.2.1
    · simp
  · rw [anaLitHdr_self]; exact hm

private theorem anaLit_ret_skip {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m' : Mem 64} {Q : Post [.bool]} (lit skip_var : BitVec 32)
    (hok : AnaLitOk h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (hQ : AnaLitQ hp h vs R lit skip_var Q)
    (hvlt : lit.toNat / 2 < h.cur_vars.toNat)
    (hcase : lit.toNat / 2 = skip_var.toNat ∨ vs.mark[lit.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hpos : 0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat)
    (hle : (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hm' : (Eq ((anaLitHdr h h.min_clr_len h.tmp_cnt h.tmp_len (h.ant_sz + 1#64)
        h.res_sz).At hp) ⋆ ArrSet h anaLitArrs vs ⋆ R) m') : Q (true, ()) m' := by
  have hok' : AnaLitOk (anaLitHdr h h.min_clr_len h.tmp_cnt h.tmp_len (h.ant_sz + 1#64) h.res_sz)
      vs :=
    { hok with }
  have hcov' : AnaMarksCov (anaLitHdr h h.min_clr_len h.tmp_cnt h.tmp_len (h.ant_sz + 1#64)
      h.res_sz) vs.mark vs.work_stk1 := hcov
  refine hQ true vs.mark vs.tmp_lits vs.work_stk1 h.tmp_cnt h.tmp_len h.min_clr_len
    (h.ant_sz + 1#64) h.res_sz m' hok' hcov' (Nat.le_refl _) (by omega) hok.tmp_len_le
    (Nat.le_refl _) (by simp [hvlt, hpos, hle]) ?_ ?_ (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h0 hnz => absurd h0 hnz) (fun _ h1 h2 => by omega)
    (fun _ => ⟨hvlt, fun hne =>
      hcase.elim (fun he => absurd he hne) fun hm => ⟨fun _ => hm, fun hm0 => absurd hm0 hm⟩⟩) ?_
  · split
    · exfalso; rename_i h_and; exact h_and.2.2 h_and.2.1
    · simp
  · split
    · exfalso; rename_i h_and; exact h_and.2.2.1 h_and.2.1
    · simp
  · rw [ArrSet.congr_hdr (h := anaLitHdr h h.min_clr_len h.tmp_cnt h.tmp_len
      (h.ant_sz + 1#64) h.res_sz) (h' := h) rfl]
    exact hm'

private theorem anaLit_ret_mark {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} (lit skip_var : BitVec 32)
    (ok : Bool) (tmp' : List (BitVec 32)) (tc' tl' : BitVec 64)
    (hok : AnaLitOk h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (hvlt : lit.toNat / 2 < h.cur_vars.toNat) (hvne : lit.toNat / 2 ≠ skip_var.toNat)
    (hm0 : vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8)
    (hvl_pos : 0 < (vs.level[lit.toNat / 2]?.getD 0#32).toNat)
    (hvl_le : (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (htmp_len : tmp'.length = h.max_vars.toNat) (htl_ge : h.tmp_len.toNat ≤ tl'.toNat)
    (htl_inc : tl'.toNat ≤ h.tmp_len.toNat + 1) (htl_cv : tl'.toNat ≤ h.cur_vars.toNat)
    (htc_ge : h.tmp_cnt.toNat ≤ tc'.toNat)
    (htpres : ∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?)
    (hnewt : ∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat → (tmp'[j]?.getD 0#32).toNat = lit.toNat ∧
      (vs.level[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (htc_eq : tc' = h.tmp_cnt +
      if (vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat then 1#64 else 0#64)
    (hok_post : ok = true → ((vs.level[lit.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
        tc' = h.tmp_cnt + 1#64) ∧ ((vs.level[lit.toNat / 2]?.getD 0#32).toNat <
        h.cur_level.toNat → tl' = h.tmp_len + 1#64 ∧ tmp'[h.tmp_len.toNat]? = some lit))
    (hQ : AnaLitQ hp h vs R lit skip_var Q)
    (hm : (Eq ((anaLitHdr h (h.min_clr_len + 1#64) tc' tl' (h.ant_sz + 1#64)
        (h.res_sz + 1#64)).At hp) ⋆
      ArrSet h anaLitArrs { vs with
        mark := vs.mark.set (lit.toNat / 2) 1#8
        tmp_lits := tmp'
        work_stk1 := vs.work_stk1.set h.min_clr_len.toNat (lit >>> 1#32) } ⋆ R) m) :
    Q (ok, ()) m := by
  have hmv := hok.max_vars_lt; unfold dimacsBound at hmv
  have hcv := hok.cur_vars_le
  have hstep := anaMarksCov_push hok.max_vars_lt hcv hok.mark_len hok.work_stk1_len hcov hvlt hm0
    (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hmcl_lt := hstep.1
  have hcov' := hstep.2
  have hv32 : lit.toNat / 2 < 2 ^ 32 := by omega
  have hmcl1 : (h.min_clr_len + 1#64).toNat = h.min_clr_len.toNat + 1 :=
    bv64_add1_toNat (by omega)
  let h' := anaLitHdr h (h.min_clr_len + 1#64) tc' tl' (h.ant_sz + 1#64) (h.res_sz + 1#64)
  let mrk1 := vs.mark.set (lit.toNat / 2) 1#8
  let ws1 := vs.work_stk1.set h.min_clr_len.toNat (lit >>> 1#32)
  have hws_eq : ws1 = vs.work_stk1.set h.min_clr_len.toNat (BitVec.ofNat 32 (lit.toNat / 2)) := by
    dsimp only [ws1]; congr 1
    exact BitVec.eq_of_toNat_eq (by rw [bv32_lshr1_toNat, bv32_ofNat_toNat hv32])
  have hcov_fin : AnaMarksCov h' mrk1 ws1 := by
    rw [hws_eq]
    exact hcov'
  have hok_fin : AnaLitOk h' { vs with mark := mrk1, tmp_lits := tmp', work_stk1 := ws1 } :=
    { max_vars_lt := hok.max_vars_lt
      cur_vars_le := hcv
      min_clr_len_le := by change (h.min_clr_len + 1#64).toNat ≤ h.max_vars.toNat; omega
      mark_len := by change mrk1.length = h.max_vars.toNat; rw [List.length_set, hok.mark_len]
      work_stk1_len := by
        change ws1.length = 2 * h.max_vars.toNat; rw [List.length_set, hok.work_stk1_len]
      tmp_len_le := htl_cv
      cur_level_lt32 := hok.cur_level_lt32
      level_len := hok.level_len
      tmp_lits_len := htmp_len }
  have hm1 : mrk1[lit.toNat / 2]?.getD 0#8 ≠ 0#8 := by
    rw [List.getElem?_set_self (by rw [hok.mark_len]; omega)]; decide
  refine hQ ok mrk1 tmp' ws1 tc' tl' (h.min_clr_len + 1#64) (h.ant_sz + 1#64) (h.res_sz + 1#64)
    m hok_fin hcov_fin htl_ge htl_inc htl_cv htc_ge
    (by simp [hvlt, hvl_pos, hvl_le]) (by simp [hvlt, hm0, hm1])
    (by simpa [hvlt, hm0, hm1] using htc_eq)
    (fun _ _ hnz => by rw [List.getElem?_set_ne fun heq => hnz (by rw [← heq, hm0])])
    htpres
    (fun w _ hw0 hnz' => if hwe : w = lit.toNat / 2 then by
        subst w; exact ⟨rfl, hvlt, hvne, hvl_pos, hvl_le⟩
      else absurd hw0 (by rwa [List.getElem?_set_ne (Ne.symm hwe)] at hnz'))
    (fun j h1 h2 => let ⟨hl, hlt⟩ := hnewt j h1 h2; ⟨hl, hvlt, hvne, hm0, hvl_pos, hlt, hm1⟩)
    (fun heq => ⟨hvlt, fun _ => ⟨fun _ => hm1, fun _ =>
      ⟨hvl_le, fun _ hcl => (hok_post heq).1 hcl, fun _ hlt => (hok_post heq).2 hlt⟩⟩⟩) ?_
  rw [ArrSet.congr_hdr (h := h') (h' := h) rfl]
  exact hm

/-- Canonical `Func.wp` proof for `kissat_analyze_literal` (`analyze` / `deduce`). -/
public theorem kissat_analyze_literal_wp (Γ : Env) :
    ∀ a m Q X, analyzeLiteralSpec a m Q X →
      Func.wp Γ kissat_analyze_literal_body a m Q X := by
  rintro ⟨hp, lit, skip_var, ⟨⟩⟩ m Q X ⟨h, vs, R, hok, hcov, htc_lt, hm, hQ⟩
  have hmv32 := hok.max_vars_lt; unfold dimacsBound at hmv32
  have hcv_le := hok.cur_vars_le; have hmcl_le := hok.min_clr_len_le
  have htl_le := hok.tmp_len_le; have hcl32 := hok.cur_level_lt32
  have hm_len := hok.mark_len; have hl_len := hok.level_len
  have htl_len := hok.tmp_lits_len; have hws_len := hok.work_stk1_len
  have hv32 : (lit >>> 1#32).toNat = lit.toNat / 2 := bv32_lshr1_toNat lit
  have hv_lt_of (hc : ¬ h.cur_vars.toNat ≤ (lit >>> 1#32).toNat % 2 ^ 64) :
      lit.toNat / 2 < h.cur_vars.toNat := by
    rw [hv32, Nat.mod_eq_of_lt (by omega)] at hc; omega
  have hlvl_congr (hvlt : lit.toNat / 2 < h.cur_vars.toNat) :
      vs.level[(lit >>> 1#32).toNat]'(by rw [hv32]; omega) =
      vs.level[lit.toNat / 2]'(by omega) :=
    list_idx_congr (by rw [hv32]; omega) (by omega) hv32
  have hmrk_congr (hvlt : lit.toNat / 2 < h.cur_vars.toNat) :
      vs.mark[(lit >>> 1#32).toNat]'(by rw [hv32]; omega) =
      vs.mark[lit.toNat / 2]'(by omega) :=
    list_idx_congr (by rw [hv32]; omega) (by omega) hv32
  have hm0_of (hvlt : lit.toNat / 2 < h.cur_vars.toNat)
      (hz : (vs.mark[(lit >>> 1#32).toNat]'(by rw [hv32]; omega)).setWidth 32 =
        BitVec.ofNat 32 0) :
      vs.mark[lit.toNat / 2]?.getD 0#8 = 0#8 := by
    rw [bv8_zext32_eq0_iff] at hz
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hmrk_congr hvlt]; exact hz
  have hmrk_set_eq :
      vs.mark.set (lit >>> 1#32).toNat ((1#64 : BitVec 64).setWidth 8) =
      vs.mark.set (lit.toNat / 2) 1#8 := by
    rw [hv32]; rfl
  have hws_set_eq :
      vs.work_stk1.set ((h.min_clr_len * 4#64).toNat / 4) (lit >>> 1#32) =
      vs.work_stk1.set h.min_clr_len.toNat (lit >>> 1#32) := by
    have h4 : (h.min_clr_len * 4#64).toNat / 4 = h.min_clr_len.toNat := by
      rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h4]
  have htmp_set_eq :
      vs.tmp_lits.set ((h.tmp_len * 4#64).toNat / 4) lit =
      vs.tmp_lits.set h.tmp_len.toNat lit := by
    have h4 : (h.tmp_len * 4#64).toNat / 4 = h.tmp_len.toNat := by
      rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h4]
  rw [anaLit_arrSet_eq] at hm
  unfold kissat_analyze_literal_body Func.wp
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact anaLit_ret_false lit skip_var hok hcov (by rw [anaLit_arrSet_eq]; exact hm) hQ
          (by have hc : h.cur_vars.toNat ≤ (lit >>> 1#32).toNat % 2 ^ 64 := by assumption
              rw [hv32, Nat.mod_eq_of_lt (by omega)] at hc; omega)
    · ftactic =>
        have hvlt := hv_lt_of ‹_›
        apply anaLit_ret_lvl0 lit skip_var hok hcov (by rw [anaLit_arrSet_eq]; exact hm) hQ hvlt
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hlvl_congr hvlt]
        have hz : vs.level[(lit >>> 1#32).toNat]'(by rw [hv32]; omega) = 0#32 := by assumption
        rw [hz]; rfl
    · ftactic =>
        have hvlt := hv_lt_of ‹_›
        apply anaLit_ret_false lit skip_var hok hcov (by rw [anaLit_arrSet_eq]; exact hm) hQ
        rintro ⟨_, hle⟩; rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
          ← hlvl_congr hvlt] at hle
        have hgt : h.cur_level.toNat % 2 ^ 32 <
            (vs.level[(lit >>> 1#32).toNat]'(by rw [hv32]; omega)).toNat := by assumption
        rw [Nat.mod_eq_of_lt hcl32] at hgt; omega
    · ftactic =>
        have hvlt := hv_lt_of ‹_›
        have hle_lvl : ¬ h.cur_level.toNat % 2 ^ 32 <
            (vs.level[(lit >>> 1#32).toNat]'(by rw [hv32]; omega)).toNat := by assumption
        have hle : (vs.level[lit.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some, ← hlvl_congr hvlt]
          rw [Nat.mod_eq_of_lt hcl32] at hle_lvl; omega
        have hnz : vs.level[lit.toNat / 2]'(by omega) ≠ 0#32 := by
          rw [← hlvl_congr hvlt]; exact (by assumption)
        refine wp_join_group (ts := []) (fun () mj => Q (true, ()) mj) ?_ ?_
        · rintro _ ⟨⟩ mj hmj
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic => exact hmj
        · intro _ hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hm0 := hm0_of hvlt ‹_›
                refine wp_join_group (ts := []) (fun () mj1 =>
                  (Eq ((anaLitHdr h (h.min_clr_len + 1#64) h.tmp_cnt h.tmp_len (h.ant_sz + 1#64)
                      h.res_sz).At hp) ⋆
                    ArrSet h anaLitArrs { vs with
                      mark := vs.mark.set (lit.toNat / 2) 1#8
                      work_stk1 := vs.work_stk1.set h.min_clr_len.toNat (lit >>> 1#32) } ⋆ R) mj1)
                  ?_ ?_
                · rintro _ ⟨⟩ mj1 hmj1
                  dsimp only [anaLitArrs, ArrSet.cons, ArrSet.nil, arrAtom,
                    sep_emp, sep_assoc] at hmj1
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group (ts := []) (fun () mj2 => Q (true, ()) mj2) ?_ ?_
                      · rintro _ ⟨⟩ mj2 hmj2
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic => exact hmj2
                      · intro _ hJs2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hvl_eq_raw :
                                  vs.level[(lit >>> 1#32).toNat]'(by rw [hv32]; omega) =
                                  h.cur_level.setWidth 32 := by assumption
                              have hvl_eq : (vs.level[lit.toNat / 2]?.getD 0#32).toNat =
                                  h.cur_level.toNat := by
                                rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                                  ← hlvl_congr hvlt, hvl_eq_raw, bv64_setWidth32_toNat hcl32]
                              refine anaLit_ret_mark lit skip_var true vs.tmp_lits
                                (h.tmp_cnt + 1#64) h.tmp_len hok hcov hvlt (mk_lit_ne_skip ‹_›)
                                hm0 (mk_lvl_pos hnz) hle htl_len (Nat.le_refl _) (by omega)
                                htl_le (by rw [bv64_add1_toNat htc_lt]; omega) (fun _ _ => rfl)
                                (fun _ h1 h2 => by omega) (by simp [hvl_eq])
                                (fun _ => ⟨fun _ => rfl, fun h => by omega⟩) hQ ?_
                              have hheq : anaLitHdr h (h.min_clr_len + 1#64) (h.tmp_cnt + 1#64)
                                  h.tmp_len (h.ant_sz + 1#64) (h.res_sz + 1#64) =
                                  ((anaLitHdr h (h.min_clr_len + 1#64) h.tmp_cnt h.tmp_len
                                    (h.ant_sz + 1#64) h.res_sz).set_res_sz
                                    (h.res_sz + 1#64)).set_tmp_cnt (h.tmp_cnt + 1#64) := by
                                cases h; rfl
                              rw [hheq]
                              dsimp only [anaLitArrs, ArrSet.cons, ArrSet.nil, arrAtom,
                                sep_emp, sep_assoc] at *
                              framecalc
                          · ftactic =>
                              have hle_nat : ¬ h.cur_level.toNat % 2 ^ 32 <
                                  (vs.level[lit.toNat / 2]'(by omega)).toNat := by
                                rw [← hlvl_congr hvlt]; exact hle_lvl
                              have hne_cur : vs.level[lit.toNat / 2]'(by omega) ≠
                                  h.cur_level.setWidth 32 := by
                                rw [← hlvl_congr hvlt]; exact (by assumption)
                              have hvl_lt := lvl_lt_cur_of_le_ne hcl32 hle_nat hne_cur
                              refine anaLit_ret_mark lit skip_var false vs.tmp_lits h.tmp_cnt
                                h.tmp_len hok hcov hvlt (mk_lit_ne_skip ‹_›) hm0
                                (mk_lvl_pos hnz) hle htl_len (Nat.le_refl _) (by omega) htl_le
                                (Nat.le_refl _) (fun _ _ => rfl) (fun _ h1 h2 => by omega)
                                (by split; { exfalso; omega }; { simp })
                                (fun hc => by cases hc) hQ ?_
                              have hheq : anaLitHdr h (h.min_clr_len + 1#64) h.tmp_cnt
                                  h.tmp_len (h.ant_sz + 1#64) (h.res_sz + 1#64) =
                                  (anaLitHdr h (h.min_clr_len + 1#64) h.tmp_cnt h.tmp_len
                                    (h.ant_sz + 1#64) h.res_sz).set_res_sz
                                    (h.res_sz + 1#64) := by
                                cases h; rfl
                              rw [hheq]
                              dsimp only [anaLitArrs, ArrSet.cons, ArrSet.nil, arrAtom,
                                sep_emp, sep_assoc] at *
                              framecalc
                          · ftactic =>
                              have htl_b : ¬ h.cur_vars.toNat ≤ h.tmp_len.toNat := by assumption
                              have htl_lt_cv : h.tmp_len.toNat < h.cur_vars.toNat := by omega
                              have hle_nat : ¬ h.cur_level.toNat % 2 ^ 32 <
                                  (vs.level[lit.toNat / 2]'(by omega)).toNat := by
                                rw [← hlvl_congr hvlt]; exact hle_lvl
                              have hne_cur : vs.level[lit.toNat / 2]'(by omega) ≠
                                  h.cur_level.setWidth 32 := by
                                rw [← hlvl_congr hvlt]; exact (by assumption)
                              have hvl_lt := lvl_lt_cur_of_le_ne hcl32 hle_nat hne_cur
                              have htl1 : (h.tmp_len + 1#64).toNat = h.tmp_len.toNat + 1 :=
                                bv64_add1_toNat (by omega)
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine anaLit_ret_mark lit skip_var true
                                    (vs.tmp_lits.set h.tmp_len.toNat lit) h.tmp_cnt
                                    (h.tmp_len + 1#64) hok hcov hvlt (mk_lit_ne_skip ‹_›) hm0
                                    (mk_lvl_pos hnz) hle (by simp [htl_len]) (by omega) (by omega)
                                    (by omega) (Nat.le_refl _)
                                    (fun _ hk => List.getElem?_set_ne (by omega))
                                    (fun j h1 h2 => ⟨by
                                      have hje : j = h.tmp_len.toNat := by omega
                                      subst hje
                                      rw [List.getElem?_set_self (by omega)]; rfl, hvl_lt⟩)
                                    (by split; { exfalso; omega }; { simp })
                                    (fun _ => ⟨fun he => by omega,
                                      fun _ => ⟨rfl, List.getElem?_set_self (by omega)⟩⟩)
                                    hQ ?_
                                  rw [← htmp_set_eq]
                                  have hheq : anaLitHdr h (h.min_clr_len + 1#64) h.tmp_cnt
                                      (h.tmp_len + 1#64) (h.ant_sz + 1#64) (h.res_sz + 1#64) =
                                      ((anaLitHdr h (h.min_clr_len + 1#64) h.tmp_cnt h.tmp_len
                                        (h.ant_sz + 1#64) h.res_sz).set_res_sz
                                        (h.res_sz + 1#64)).set_tmp_len (h.tmp_len + 1#64) := by
                                    cases h; rfl
                                  rw [hheq]
                                  dsimp only [anaLitArrs, ArrSet.cons, ArrSet.nil, arrAtom,
                                    sep_emp, sep_assoc] at *
                                  framecalc
                · intro _ hJs1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rw [hmrk_set_eq, hws_set_eq] at *
                        rw [anaLit_arrSet_eq]
                        framecalc
                    · ftactic =>
                        have hm0 := hm0_of hvlt ‹_›
                        exact absurd (anaMarksCov_lt_cur_vars hcv_le hws_len hcov hvlt hm0) ‹_›
            · ftactic =>
                have hnot0 : vs.mark[lit.toNat / 2]?.getD 0#8 ≠ 0#8 := by
                  have hne : ¬ (vs.mark[(lit >>> 1#32).toNat]'(by rw [hv32]; omega)).setWidth 32 =
                      BitVec.ofNat 32 0 := by assumption
                  rw [bv8_zext32_eq0_iff] at hne
                  exact mrk_getD_ne_zero (hv := by omega) (by rw [← hmrk_congr hvlt]; exact hne)
                exact anaLit_ret_skip lit skip_var hok hcov hQ hvlt (Or.inr hnot0)
                  (mk_lvl_pos hnz) hle (by rw [anaLit_arrSet_eq]; framecalc)
            · ftactic =>
                have heq : lit.toNat / 2 = skip_var.toNat := by
                  have := congrArg BitVec.toNat (‹lit >>> 1#32 = skip_var›)
                  rwa [bv32_lshr1_toNat] at this
                exact anaLit_ret_skip lit skip_var hok hcov hQ hvlt (Or.inl heq)
                  (mk_lvl_pos hnz) hle (by rw [anaLit_arrSet_eq]; framecalc)

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
