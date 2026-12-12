/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_xor_k
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_has_clause_k
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_emit_xor4
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorExtHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_congruence_extract_xor_k`
(`Proofs.Congruence.kissat_congruence_extract_xor_k`)

Certifies `Src.Congruence.kissat_congruence_extract_xor_k` against canonical
`Spec.Congruence.congExtractXorKSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Watch


local macro "step_exk" : tactic =>
  `(tactic| (
    repeat (first
      | rw [wp_let_add_eq] | rw [wp_let_sub_eq] | rw [wp_let_mul_eq]
      | rw [wp_let_zext_eq] | rw [wp_let_sext_eq] | rw [wp_let_trunc_eq]
      | rw [wp_let_and_eq] | rw [wp_let_or_eq] | rw [wp_let_xor_eq]
      | rw [wp_let_shl_eq] | rw [wp_let_lshr_eq] | rw [wp_let_cmp_eq _ _ rfl])
    try dsimp only [Arg.val, vals, cast_eq, lift1, lift2, liftCmp, CmpOp.evalBits,
      i64, i32, i8, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
    repeat (first
      | refine ⟨by decide, ?_⟩
      | rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)])
    try rw [show (BitVec.signExtend 64 32).toNat % 64 = 32 from by decide]))

local macro "exk_dsimp_cmp" h:ident : tactic =>
  `(tactic| dsimp only [Arg.val, vals, cast_eq, liftCmp, CmpOp.evalBits, CmpOp.evalBool,
    i32, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at $h:ident)

local macro "exk_split" h:ident : tactic =>
  `(tactic| (rw [Blocks.get_here]; step_exk; refine ⟨fun $h:ident => ?_, fun $h:ident => ?_⟩))

local macro "exk_ult_t" h:ident : tactic =>
  `(tactic| (dsimp only [Arg.val] at $h:ident; rw [BitVec.ult, decide_eq_true_eq] at $h:ident))

local macro "exk_ult_f" h:ident : tactic =>
  `(tactic| (dsimp only [Arg.val] at $h:ident
             rw [BitVec.ult, decide_eq_false_iff_not] at $h:ident))

private theorem exk_carve_ws2 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractXorKArrs) (vs := vs) [.work_stk2]
    (by decide) congExtractXorKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem exk_carve_p3 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs =
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        array (t := i32) h.work_stk1 vs.work_stk1 ⋆
        array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        ArrSet h (congExtractXorKArrs.filter
          (· ∉ [.work_stk2, .work_stk1, .tarjan_reach])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractXorKArrs) (vs := vs)
    [.work_stk2, .work_stk1, .tarjan_reach] (by decide) congExtractXorKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem exk_carve_hck (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs =
      (ArrSet h congHasClauseKArrs vs ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs) :=
  ArrSet.carve (h := h) (as := congExtractXorKArrs) (vs := vs) congHasClauseKArrs
    congHasClauseKArrs_sub_extractXorK congExtractXorKArrs_nodup congHasClauseKArrs_nodup

private theorem exk_carve_hck_tmp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congHasClauseKArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congHasClauseKArrs) (vs := vs) [.tmp_lits]
    (by decide) congHasClauseKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem exk_merge_hck_tmp (h : FullHdr) (vs : ArrVals) (xs : List (BitVec 32)) :
    (array (t := i32) h.tmp_lits xs ⋆
        ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs) =
      ArrSet h congHasClauseKArrs (vs.set .tmp_lits xs) := by
  have hrem := (ArrSet.set_of_not_mem (h := h)
    (as := congHasClauseKArrs.filter (· ∉ [.tmp_lits]))
    (vs := vs) (a := .tmp_lits) (by decide) xs).symm
  have hm := ArrSet.merge (h := h) (as := congHasClauseKArrs) (vs := vs.set .tmp_lits xs)
    [.tmp_lits] (by decide) congHasClauseKArrs_nodup (by decide)
  change (array (t := i32) h.tmp_lits (vs.set .tmp_lits xs).tmp_lits ⋆
    ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs) = _
  rw [hrem]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

private theorem exk_carve_tmp (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.tmp_lits])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractXorKArrs) (vs := vs) [.tmp_lits]
    (by decide) congExtractXorKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem exk_merge_tmp (h : FullHdr) (vs : ArrVals) (xs : List (BitVec 32)) :
    (array (t := i32) h.tmp_lits xs ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.tmp_lits])) vs) =
      ArrSet h congExtractXorKArrs (vs.set .tmp_lits xs) := by
  have hrem := (ArrSet.set_of_not_mem (h := h)
    (as := congExtractXorKArrs.filter (· ∉ [.tmp_lits]))
    (vs := vs) (a := .tmp_lits) (by decide) xs).symm
  have hm := ArrSet.merge (h := h) (as := congExtractXorKArrs) (vs := vs.set .tmp_lits xs)
    [.tmp_lits] (by decide) congExtractXorKArrs_nodup (by decide)
  change (array (t := i32) h.tmp_lits (vs.set .tmp_lits xs).tmp_lits ⋆
    ArrSet h (congExtractXorKArrs.filter (· ∉ [.tmp_lits])) vs) = _
  rw [hrem]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

private theorem exk_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs =
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.scratch_buf])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractXorKArrs) (vs := vs) [.scratch_buf]
    (by decide) congExtractXorKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem exk_merge_scr (h : FullHdr) (vs : ArrVals) (xs : List (BitVec 32)) :
    (array (t := i32) h.scratch_buf xs ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.scratch_buf])) vs) =
      ArrSet h congExtractXorKArrs (vs.set .scratch_buf xs) := by
  have hrem := (ArrSet.set_of_not_mem (h := h)
    (as := congExtractXorKArrs.filter (· ∉ [.scratch_buf]))
    (vs := vs) (a := .scratch_buf) (by decide) xs).symm
  have hm := ArrSet.merge (h := h) (as := congExtractXorKArrs) (vs := vs.set .scratch_buf xs)
    [.scratch_buf] (by decide) congExtractXorKArrs_nodup (by decide)
  change (array (t := i32) h.scratch_buf (vs.set .scratch_buf xs).scratch_buf ⋆
    ArrSet h (congExtractXorKArrs.filter (· ∉ [.scratch_buf])) vs) = _
  rw [hrem]
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

private theorem exk_arrs_congr_tmp_lm_scr {h : FullHdr} {vs vs' : ArrVals}
    {tmp' : List (BitVec 32)} {lm' : List (BitVec 8)} {scr' : List (BitVec 32)}
    (htmp : vs'.tmp_lits = tmp') (hlm : vs'.lit_mark = lm') (hscr : vs'.scratch_buf = scr')
    (hfr : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf → vs'.get t = vs.get t) :
    ArrSet h congExtractXorKArrs vs' =
      ArrSet h congExtractXorKArrs
        (((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr') := by
  refine ArrSet.congr_vals fun t ht => ?_
  cases t with
  | tmp_lits => exact htmp
  | lit_mark => exact hlm
  | scratch_buf => exact hscr
  | _ => exact hfr _ (by decide) (by decide) (by decide)

private theorem exk_arrs_congr_set_rest {h : FullHdr} {vs vs' : ArrVals}
    (hfr : ∀ t, t ∉ congHasClauseKArrs → vs'.get t = vs.get t) :
    ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs' =
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs := by
  refine ArrSet.congr_vals fun t ht => ?_
  rw [List.mem_filter] at ht
  exact hfr t (by simpa using ht.2)

private abbrev ExkPhase4Inv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (F_cur : List (List Nat)) (k : BitVec 32) (R : Mem 64 → Prop)
    (mask : BitVec 32) (m4 : Mem 64) : Prop :=
  1 ≤ mask.toNat ∧ mask.toNat ≤ 2 ^ k.toNat ∧
  ∃ vs4 : ArrVals, ArrLensOk h congExtractXorKArrs vs4 ∧
    (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs4.get t = vs.get t) ∧
    CongLitMarksClear h.max_vars.toNat vs4.lit_mark ∧
    (∀ mc < mask.toNat, xorKBitParity k.toNat mc = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (xorKClause vs.work_stk2 k.toNat mc))) ∧
    (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs4 ⋆ R) m4

private abbrev ExkPhase5Inv (maxA : Nat) (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (F_cur : List (List Nat)) (k : BitVec 32) (g_len g_cap : BitVec 64)
    (R : Mem 64 → Prop) (cur_g : BitVec 64) (i : BitVec 32) (m5 : Mem 64) : Prop :=
  i.toNat ≤ k.toNat ∧ cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1) ∧
  ∃ vs5 : ArrVals, ArrLensOk h congExtractXorKArrs vs5 ∧
    (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf → vs5.get t = vs.get t) ∧
    CongLitMarksClear h.max_vars.toNat vs5.lit_mark ∧
    (∀ idx < g_len.toNat, vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur h.cur_vars.toNat vs5.scratch_buf cur_g.toNat 0 ∧
    (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m5

private abbrev ExkPhase5aInv (hp : BitVec 64) (h : FullHdr) (vs vs5 : ArrVals)
    (scr_h : List (BitVec 32)) (k i : BitVec 32) (R : Mem 64 → Prop)
    (cnt j : BitVec 32) (m5a : Mem 64) : Prop :=
  j.toNat ≤ k.toNat ∧ cnt.toNat ≤ j.toNat ∧ cnt.toNat ≤ k.toNat - 1 ∧
  (i.toNat < j.toNat → cnt.toNat = j.toNat - 1) ∧
  (j.toNat ≤ i.toNat → cnt.toNat = j.toNat) ∧
  ∃ tmp_j : List (BitVec 32), tmp_j.length = h.max_vars.toNat ∧
    List.Perm ((List.range cnt.toNat).map fun q => tmp_j[q]?.getD 0#32)
      (((List.range j.toNat).filter (· ≠ i.toNat)).map fun q =>
        vs.work_stk2[q]?.getD 0#32 &&& ~~~1#32) ∧
    (array (t := i32) h.tmp_lits tmp_j ⋆
      (array (t := i32) h.scratch_buf scr_h ⋆
        array (t := i32) h.work_stk2 vs5.work_stk2 ⋆
        Eq (h.At hp) ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆
        R)) m5a

private abbrev ExkPhase5bInv (hp : BitVec 64) (h : FullHdr) (vs5 : ArrVals)
    (g_cap cur_g : BitVec 64) (k : BitVec 32) (scr_h tmp_s : List (BitVec 32))
    (R : Mem 64 → Prop) (q : BitVec 32) (m5c : Mem 64) : Prop :=
  q.toNat ≤ k.toNat - 1 ∧
  ∃ scr_q : List (BitVec 32), scr_q.length = h.scratch_cap.toNat ∧
    (∀ idx < cur_g.toNat + 2, scr_q[idx]? = scr_h[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scr_q[idx]? = scr_h[idx]?) ∧
    (∀ r < q.toNat, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?) ∧
    (array (t := i32) h.tmp_lits tmp_s ⋆
      array (t := i32) h.scratch_buf scr_q ⋆
      array (t := i32) h.work_stk2 vs5.work_stk2 ⋆
      Eq (h.At hp) ⋆
      ArrSet h (congExtractXorKArrs.filter (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆
      R) m5c

private theorem exk_merge_ws2_rest (h : FullHdr) (vs : ArrVals) :
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
          (· ∉ [.work_stk2])) vs) =
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs := by
  have hm := ArrSet.merge (h := h) (as := congExtractXorKArrs.filter (· ∉ congHasClauseKArrs))
    (vs := vs) [.work_stk2] (by decide) (congExtractXorKArrs_nodup.filter _) (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using hm

private theorem exk_carve_hck_tmp_ws2 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs ⋆
        ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
          (· ∉ [.work_stk2])) vs) := by
  rw [exk_carve_hck h vs, exk_carve_hck_tmp h vs, ← exk_merge_ws2_rest h vs]
  ac_rfl

private theorem exk_carve_p5 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs =
      (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        ArrSet h (congExtractXorKArrs.filter
          (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs) := by
  have h1 := ArrSet.carve (h := h) (as := congExtractXorKArrs) (vs := vs)
    [.tmp_lits, .scratch_buf, .work_stk2] (by decide) congExtractXorKArrs_nodup (by decide)
  simpa only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc] using h1

private theorem exk_merge_p5 (h : FullHdr) (vs : ArrVals)
    (tmp_s scr_q : List (BitVec 32)) :
    (array (t := i32) h.tmp_lits tmp_s ⋆
        array (t := i32) h.scratch_buf scr_q ⋆
        array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        ArrSet h (congExtractXorKArrs.filter
          (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs) =
      ArrSet h congExtractXorKArrs ((vs.set .tmp_lits tmp_s).set .scratch_buf scr_q) := by
  let vs' := (vs.set .tmp_lits tmp_s).set .scratch_buf scr_q
  have heq : ArrSet h (congExtractXorKArrs.filter
        (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs' =
      ArrSet h (congExtractXorKArrs.filter
        (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs :=
    ArrSet.congr_vals fun t ht => by
      cases t <;> first | exact absurd ht (by decide) | rfl
  have h0 : vs'.tmp_lits = tmp_s := rfl
  have h1 : vs'.scratch_buf = scr_q := rfl
  have hws2 : vs'.work_stk2 = vs.work_stk2 := rfl
  rw [exk_carve_p5 h vs', h0, h1, hws2, heq]

private theorem exk_vs_set2_get (vs : ArrVals) (tmp : List (BitVec 32))
    (lm : List (BitVec 8)) {t : ArrayFieldTag} (h1 : t ≠ .tmp_lits) (h2 : t ≠ .lit_mark) :
    ((vs.set .tmp_lits tmp).set .lit_mark lm) t = vs t := by
  cases t <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

private theorem exk_vs_set1_lm_get (vs : ArrVals) (lm : List (BitVec 8))
    {t : ArrayFieldTag} (h : t ≠ .lit_mark) : (vs.set .lit_mark lm) t = vs t := by
  cases t <;> first | exact absurd rfl h | rfl

private theorem exk_vs_set1_scr_get (vs : ArrVals) (scr : List (BitVec 32))
    {t : ArrayFieldTag} (h : t ≠ .scratch_buf) : (vs.set .scratch_buf scr) t = vs t := by
  cases t <;> first | exact absurd rfl h | rfl

private theorem exk_call_hasClK {Γ : Env}
    (hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs4 : ArrVals}
    {hp ht_off ht_sz : BitVec 64} {k : BitVec 32} {tmp_q : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop}
    {X : XPost}
    {K : Tup Val [.bool] → Expr Val Cont [i64]}
    (hwb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen4 : ArrLensOk h congExtractXorKArrs vs4)
    (hfr4 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs4.get t = vs.get t)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hwt : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk)
    (hvdom : ∀ l < 2 * h.cur_vars.toNat,
      vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
      vs.values[l]?.getD 0#8 = 0xFF#8)
    (hvf : ∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hext : ExtUnsatSound F0 h.cur_vars.toNat F_cur)
    (hmk4 : CongLitMarksClear h.max_vars.toNat vs4.lit_mark)
    (hcl0 : h.cur_level = 0#64) (hht : CongClHtInv h vs ht_off.toNat ht_sz.toNat)
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (htmp_len : tmp_q.length = h.max_vars.toNat)
    (htmp_lt : ∀ j < k.toNat, (tmp_q[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (htmp_nd : ∀ a b, a < b → b < k.toNat →
      (tmp_q[a]?.getD 0#32).toNat / 2 ≠ (tmp_q[b]?.getD 0#32).toNat / 2)
    (hm : (array (t := i32) h.tmp_lits tmp_q ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4 ⋆ R)) m)
    (hK : ∀ (ok : Bool) (vs5 : ArrVals) (m5 : Mem 64),
      ArrLensOk h congExtractXorKArrs vs5 →
      (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs5.get t = vs.get t) →
      CongLitMarksClear h.max_vars.toNat vs5.lit_mark →
      (ok = true → (cnfOfClauses F_cur).EntailsClause (cnfClause
        ((List.range k.toNat).map fun j => (tmp_q[j]?.getD 0#32).toNat))) →
      (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m5 →
      wp Γ Q X (K (ok, ())) m5) :
    wp Γ Q X (.call (as := [i64, i32, i64, i64]) (bs := [.bool])
      "kissat_congruence_has_clause_k"
      (.var hp, .var k, .var ht_off, .var ht_sz, ()) K) m := by
  let vs4t := vs4.set .tmp_lits tmp_q
  have hlen4t : ArrLensOk h congHasClauseKArrs vs4t :=
    cg_arrLensOk_set (fun t ht => hlen4 t (congHasClauseKArrs_sub_extractXorK ht))
      (by change tmp_q.length = h.max_vars.toNat; exact htmp_len)
  have har4 : vs4t.arena = vs.arena := hfr4 .arena (by decide) (by decide)
  have hwv4 : vs4t.watch_vec = vs.watch_vec := hfr4 .watch_vec (by decide) (by decide)
  have hws4 : vs4t.watch_stk = vs.watch_stk := hfr4 .watch_stk (by decide) (by decide)
  have hva4 : vs4t.values = vs.values := hfr4 .values (by decide) (by decide)
  have hsc4 : vs4t.scratch_buf = vs.scratch_buf := hfr4 .scratch_buf (by decide) (by decide)
  have hht4t : CongClHtInv h vs4t ht_off.toNat ht_sz.toNat :=
    cg_clht_of_tmp_lm hht har4 hsc4
  have hrest_eq : ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4 =
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4t :=
    ArrSet.congr_vals fun t ht => by
      cases t <;> first | exact absurd ht (by decide) | rfl
  have hm' : (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs4t ⋆
      (ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4t ⋆ R)) m := by
    rw [← exk_merge_hck_tmp h vs4 tmp_q, ← hrest_eq]; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hHasClK
  refine ⟨F0, F_cur, h, vs4t, _, hwb, hcb, hlen4t, har4 ▸ har, har4 ▸ hnd,
    har4 ▸ hwv4 ▸ hws4 ▸ hwt, hva4 ▸ hvdom, hva4 ▸ hvf, hext, hmk4, hcl0,
    by omega, by omega, hkcv, hht4t, htmp_lt, htmp_nd, hm',
    fun ok lm' m5 hlml' hmk5 hent5 hm5 => ?_⟩
  let vs5 := vs4t.set .lit_mark lm'
  have hlen5 : ArrLensOk h congExtractXorKArrs vs5 := by
    intro t ht
    by_cases ht1 : t = .tmp_lits
    · subst ht1; exact htmp_len
    · by_cases ht2 : t = .lit_mark
      · subst ht2; exact hlml'
      · have h54 : vs5 t = vs4 t := exk_vs_set2_get vs4 tmp_q lm' ht1 ht2
        simpa only [h54] using hlen4 t ht
  have hfr5 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs5.get t = vs.get t := fun t h1 h2 => by
    change vs5 t = vs t
    rw [exk_vs_set2_get vs4 tmp_q lm' h1 h2]
    exact hfr4 t h1 h2
  have hrest5 : ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4t =
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs5 :=
    ArrSet.congr_vals fun t ht => by
      have hne : t ≠ .lit_mark := fun heq => by subst heq; exact absurd ht (by decide)
      exact (exk_vs_set1_lm_get vs4t lm' hne).symm
  have hm5' : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m5 := by
    rw [exk_carve_hck h vs5, ← hrest5]
    exact sep_cast hm5 (by ac_rfl)
  exact hK ok vs5 m5 hlen5 hfr5 hmk5 hent5 hm5'

private theorem exk_k4_finish {Γ : Env}
    (hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs4 : ArrVals}
    {hp g_len g_cap : BitVec 64} {k : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hmax4 : 4 ≤ maxA) (hmax64 : maxA ≤ congAndArityMax)
    (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hlen4 : ArrLensOk h congExtractXorKArrs vs4)
    (hfr4 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs4.get t = vs.get t)
    (hmk4 : CongLitMarksClear h.max_vars.toNat vs4.lit_mark)
    (hk4 : k.toNat = 4) (hcv : 3 ≤ h.cur_vars.toNat)
    (hg20 : g_len.toNat + 20 ≤ g_cap.toNat) (hcap_bd : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hws2_len : 4 ≤ vs.work_stk2.length)
    (hws2_lt : ∀ j < k.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat) =
        true)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs4 ⋆ R) m)
    (hQ : ∀ (ret : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
      (scr' : List (BitVec 32)) (m' : Mem 64),
      let vs' := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
      tmp'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
      scr'.length = h.scratch_cap.toNat →
      CongLitMarksClear h.max_vars.toNat lm' →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
      (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs' ⋆ R) m' → Q (ret, ()) m') :
    let l0 := vs.work_stk2[0]'(by omega)
    let l1 := vs.work_stk2[1]'(by omega)
    let l2 := vs.work_stk2[2]'(by omega)
    let l3 := vs.work_stk2[3]'(by omega)
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
      "kissat_congruence_emit_xor4"
      (Arg.var h.scratch_buf, Arg.var g_len, Arg.var l0, Arg.var l1, Arg.var l2, Arg.var l3, ())
      fun p1 => .call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
        "kissat_congruence_emit_xor4"
        (Arg.var h.scratch_buf, Arg.var p1.fst, Arg.var l1, Arg.var l0, Arg.var l2, Arg.var l3,
          ())
        fun p2 => .call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
          "kissat_congruence_emit_xor4"
          (Arg.var h.scratch_buf, Arg.var p2.fst, Arg.var l2, Arg.var l0, Arg.var l1, Arg.var l3,
            ())
          fun p3 => .call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
            "kissat_congruence_emit_xor4"
            (Arg.var h.scratch_buf, Arg.var p3.fst, Arg.var l3, Arg.var l0, Arg.var l1,
              Arg.var l2, ())
            fun p4 => .ret (rs := [i64]) (Arg.var p4.fst, ())) m := by
  dsimp only
  obtain ⟨⟨hl0, hl1, hl2, hl3⟩, hd0, hd1, hd2, hd3⟩ :=
    xorK_k4_gates hk4 hws2_lt hws2_len hodd
  have hscr4_eq : vs4.scratch_buf = vs.scratch_buf := hfr4 .scratch_buf (by decide) (by decide)
  have hscrl4 : vs4.scratch_buf.length = h.scratch_cap.toNat := hlen4 .scratch_buf (by decide)
  have hm_scr : (array (t := i32) h.scratch_buf vs4.scratch_buf ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter (· ∉ [.scratch_buf])) vs4 ⋆ R)) m := by
    rw [exk_carve_scr] at hm; exact sep_cast hm (by ac_rfl)
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor4
  refine ⟨maxA, F_cur, h.cur_vars.toNat, vs4.scratch_buf, _, by omega, hmax64,
    hl0, hl1, hl2, hl3, hcv, by omega, by omega, hd0, by rwa [hscr4_eq], hm_scr,
    fun scr1 m1 hl1' hp1 hp1_hi hs1 hm1 => ?_⟩
  have hg5 : (g_len + 5#64).toNat = g_len.toNat + 5 := by bv_omega
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor4
  refine ⟨maxA, F_cur, h.cur_vars.toNat, scr1, _, by omega, hmax64,
    hl1, hl0, hl2, hl3, hcv, by omega, by omega, hd1, by rwa [hg5], hm1,
    fun scr2 m2 hl2' hp2 hp2_hi hs2 hm2 => ?_⟩
  have hg10 : (g_len + 5#64 + 5#64).toNat = g_len.toNat + 10 := by bv_omega
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor4
  refine ⟨maxA, F_cur, h.cur_vars.toNat, scr2, _, by omega, hmax64,
    hl2, hl0, hl1, hl3, hcv, by omega, by omega, hd2,
    by rw [hg10]; rw [hg5] at hs2; exact hs2, hm2,
    fun scr3 m3 hl3' hp3 hp3_hi hs3 hm3 => ?_⟩
  have hg15 : (g_len + 5#64 + 5#64 + 5#64).toNat = g_len.toNat + 15 := by bv_omega
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor4
  refine ⟨maxA, F_cur, h.cur_vars.toNat, scr3, _, by omega, hmax64,
    hl3, hl0, hl1, hl2, hcv, by omega, by omega, hd3,
    by rw [hg15]; rw [hg10] at hs3; exact hs3, hm3,
    fun scr4 m4 hl4' hp4 hp4_hi hs4 hm4 => ?_⟩
  have hg20' : (g_len + 5#64 + 5#64 + 5#64 + 5#64).toNat = g_len.toNat + 20 := by bv_omega
  rw [hg15] at hs4
  have hm4' : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs
      (((vs.set .tmp_lits vs4.tmp_lits).set .lit_mark vs4.lit_mark).set
        .scratch_buf scr4) ⋆ R) m4 := by
    have hcongr : ArrSet h congExtractXorKArrs (vs4.set .scratch_buf scr4) =
        ArrSet h congExtractXorKArrs
          (((vs.set .tmp_lits vs4.tmp_lits).set .lit_mark vs4.lit_mark).set
            .scratch_buf scr4) :=
      exk_arrs_congr_tmp_lm_scr rfl rfl rfl fun t h1 h2 h3 => by
        change (vs4.set .scratch_buf scr4) t = vs t
        rw [exk_vs_set1_scr_get vs4 scr4 h3]; exact hfr4 t h1 h2
    rw [← hcongr, ← exk_merge_scr h vs4 scr4]
    exact sep_cast hm4 (by ac_rfl)
  dsimp only [wp, vals, Arg.val]
  exact hQ (g_len + 5#64 + 5#64 + 5#64 + 5#64) vs4.tmp_lits vs4.lit_mark scr4 m4
    (hlen4 .tmp_lits (by decide)) (hlen4 .lit_mark (by decide)) (by omega) hmk4
    (by omega) (by omega)
    (fun idx hidx => by
      rw [hp4 idx (by rw [hg15]; omega), hp3 idx (by rw [hg10]; omega),
        hp2 idx (by rw [hg5]; omega), hp1 idx hidx, hscr4_eq])
    (fun idx hidx => by
      rw [hp4_hi idx (by rw [hg15]; omega), hp3_hi idx (by rw [hg10]; omega),
        hp2_hi idx (by rw [hg5]; omega), hp1_hi idx (by omega), hscr4_eq])
    (by rw [hg20']; simpa only [show g_len.toNat + 20 = g_len.toNat + 15 + 5 by omega] using hs4)
    hm4'

private theorem exk_ret_noop {hp : BitVec 64} {h : FullHdr} {g_len g_cap : BitVec 64}
    {maxA : Nat} {F_cur : List (List Nat)} {vs vs' : ArrVals} {R : Mem 64 → Prop}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop} {m' : Mem 64}
    (hscrl : vs.scratch_buf.length = h.scratch_cap.toNat) (hg_le : g_len.toNat ≤ g_cap.toNat)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hl' : ArrLensOk h congExtractXorKArrs vs')
    (hfr : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs'.get t = vs.get t)
    (hmk' : CongLitMarksClear h.max_vars.toNat vs'.lit_mark)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs' ⋆ R) m')
    (hQ : ∀ (ret : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
      (scr' : List (BitVec 32)) (m' : Mem 64),
      let vs'' := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
      tmp'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
      scr'.length = h.scratch_cap.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
      (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs'' ⋆ R) m' → Q (ret, ()) m') :
    Q (g_len, ()) m' := by
  have hscr' : vs'.scratch_buf = vs.scratch_buf := hfr .scratch_buf (by decide) (by decide)
  have hcongr := exk_arrs_congr_tmp_lm_scr (h := h) rfl rfl hscr' fun t h1 h2 _ => hfr t h1 h2
  exact hQ g_len vs'.tmp_lits vs'.lit_mark vs.scratch_buf m'
    (hl' .tmp_lits (by decide)) (hl' .lit_mark (by decide)) hscrl hmk' (Nat.le_refl _) hg_le
    (fun _ _ => rfl) (fun _ _ => rfl) hseq0 (hcongr ▸ hm')

private theorem exk_p3_bounds {h : FullHdr} {vs : ArrVals} {k i3 : BitVec 32}
    (hi3_lt : i3.toNat < k.toNat) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hws1l : vs.work_stk1.length = 2 * h.max_vars.toNat)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (htrjl : vs.tarjan_reach.length = 2 * h.max_vars.toNat)
    (hws2_lt : ∀ j < k.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) :
    ∃ hi3_ws2 : (i3.setWidth 64).toNat < vs.work_stk2.length,
      ((vs.work_stk2[(i3.setWidth 64).toNat]'hi3_ws2 &&& ~~~1#32 ^^^ 1#32).setWidth 64).toNat <
        vs.work_stk1.length ∧
      (((vs.work_stk2[(i3.setWidth 64).toNat]'hi3_ws2 &&& ~~~1#32 ||| 1#32) ^^^
        1#32).setWidth 64).toNat < vs.work_stk1.length ∧
      ((vs.work_stk2[(i3.setWidth 64).toNat]'hi3_ws2 &&& ~~~1#32).setWidth 64).toNat <
        vs.tarjan_reach.length ∧
      (((vs.work_stk2[(i3.setWidth 64).toNat]'hi3_ws2 &&& ~~~1#32) ||| 1#32).setWidth 64).toNat <
        vs.tarjan_reach.length := by
  have hi3_ws2 : (i3.setWidth 64).toNat < vs.work_stk2.length := by
    rw [cg_bv_zext32_toNat]; omega
  have hw3_lt : (vs.work_stk2[(i3.setWidth 64).toNat]'hi3_ws2).toNat < 2 * h.cur_vars.toNat := by
    have : vs.work_stk2[(i3.setWidth 64).toNat]'hi3_ws2 = vs.work_stk2[i3.toNat]?.getD 0#32 := by
      rw [wt_list_getElem_congr hi3_ws2 (cg_bv_zext32_toNat i3),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [this]; exact hws2_lt _ hi3_lt
  rcases xorK_wvec_bounds hw3_lt hcv_le hwvl hws1l htrjl with
    ⟨_, _, hw1_x1, hw1_o1, _, _, htrj_pos, htrj_neg⟩
  exact ⟨hi3_ws2, hw1_x1, hw1_o1, htrj_pos, htrj_neg⟩

private theorem exk_p5_outer_next {maxA : Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {vs vs5 : ArrVals} {g_len g_cap cur_g : BitVec 64}
    {k neg_p i q : BitVec 32} {scr_q tmp_j tmp_s : List (BitVec 32)} {R : Mem 64 → Prop}
    {m5c : Mem 64}
    (hmax4 : 4 ≤ maxA) (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hi_lt : i.toNat < k.toNat) (_hg_le : g_len.toNat ≤ g_cap.toNat)
    (hcg_eq : cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1))
    (hcap_k : g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat) (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hscr5l : vs5.scratch_buf.length = h.scratch_cap.toNat)
    (hscrl_q : scr_q.length = h.scratch_cap.toNat)
    (htmpl_j : tmp_j.length = h.max_vars.toNat) (htmpl_s : tmp_s.length = tmp_j.length)
    (hl5 : ArrLensOk h congExtractXorKArrs vs5)
    (hfr5 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf → vs5.get t = vs.get t)
    (hmk5 : CongLitMarksClear h.max_vars.toNat vs5.lit_mark)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat) (hws25 : vs5.work_stk2 = vs.work_stk2)
    (hws2_lt : ∀ j < k.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat) =
        true)
    (hnp_par : (neg_p &&& 1#32).toNat =
      (List.range k.toNat).foldl (fun acc j => acc ^^^ (vs.work_stk2[j]?.getD 0#32).toNat % 2) 0)
    (hi_ws2 : (i.setWidth 64).toNat < vs5.work_stk2.length)
    (hpres5 : ∀ idx < g_len.toNat, vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hpres5_hi : ∀ idx, g_cap.toNat ≤ idx → vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hseq5 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs5.scratch_buf cur_g.toNat 0)
    (hpres_q : ∀ idx < cur_g.toNat + 2,
      scr_q[idx]? = ((vs5.scratch_buf.set cur_g.toNat
        ((vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
          (1#32 ^^^ (neg_p &&& 1#32)))).set
        (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32)))[idx]?)
    (hpres_q_hi : ∀ idx, g_cap.toNat ≤ idx →
      scr_q[idx]? = ((vs5.scratch_buf.set cur_g.toNat
        ((vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
          (1#32 ^^^ (neg_p &&& 1#32)))).set
        (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32)))[idx]?)
    (hq_lt : ¬ BitVec.toNat q < (k - 1#32).toNat) (hq_le : q.toNat ≤ k.toNat - 1)
    (hcov_q : ∀ r < q.toNat, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?)
    (hperm_s : (tmp_s.take (k - 1#32).toNat).Perm (tmp_j.take (k - 1#32).toNat))
    (hperm_j : ((List.range (k.toNat - 1)).map fun q => tmp_j[q]?.getD 0#32).Perm
      (((List.range k.toNat).filter (· ≠ i.toNat)).map fun q =>
        vs.work_stk2[q]?.getD 0#32 &&& ~~~1#32))
    (hm5c : (array (t := i32) h.tmp_lits tmp_s ⋆ array (t := i32) h.scratch_buf scr_q ⋆
      array (t := i32) h.work_stk2 vs5.work_stk2 ⋆ Eq (h.At hp) ⋆
      ArrSet h (congExtractXorKArrs.filter (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆
      R) m5c) :
    ExkPhase5Inv maxA hp h vs F_cur k g_len g_cap R
      (cur_g + 2#64 + (k - 1#32).setWidth 64) (i + 1#32) m5c := by
  have hi_ws2' : (i.setWidth 64).toNat < vs.work_stk2.length := by rw [← hws25]; exact hi_ws2
  have hwi : vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 =
      vs.work_stk2[(i.setWidth 64).toNat]'hi_ws2' :=
    Option.some.inj (by simp only [← List.getElem?_eq_getElem, hws25])
  have hcg_k : cur_g.toNat + (k.toNat + 1) ≤ g_cap.toNat := by
    rw [hcg_eq]
    have : i.toNat * (k.toNat + 1) + (k.toNat + 1) ≤ k.toNat * (k.toNat + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hcg1_lt : (cur_g + 1#64).toNat = cur_g.toNat + 1 := by bv_omega
  have hkm1 : (k - 1#32).toNat = k.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ k.toNat; omega))]; rfl
  have ⟨hcgr_eq, hpres_next, hpres_hi_next, hseq_next⟩ := xorK_k35_post_ok (hmw := rfl)
    hmax4 hk3 hk5 hkcv hi_lt hcg_eq hcap_k hg_cap hsc hscr5l hscrl_q htmpl_j htmpl_s
    (by omega) (by rwa [← hws25]) (by rw [hws2l]; omega) hws2_lt hodd hnp_par
    (by rw [hwi]) hpres5 hpres5_hi hseq5 hpres_q hpres_q_hi hq_lt
    hq_le hcov_q hperm_s hperm_j
  have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
  let vs_next := (vs5.set .tmp_lits tmp_s).set .scratch_buf scr_q
  have hl_next : ArrLensOk h congExtractXorKArrs vs_next := fun t ht => by
    cases t with
    | tmp_lits => change tmp_s.length = h.max_vars.toNat; rw [htmpl_s, htmpl_j]
    | scratch_buf => change scr_q.length = h.scratch_cap.toNat; exact hscrl_q
    | _ => exact hl5 _ ht
  have hfr_next : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf →
      vs_next.get t = vs.get t := fun t h1 h2 h3 => by
    change vs_next t = vs t
    have : vs_next t = vs5 t := by
      cases t <;> first | exact absurd rfl h1 | exact absurd rfl h3 | rfl
    rw [this]; exact hfr5 t h1 h2 h3
  have hm5c_m : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs_next ⋆ R) m5c := by
    rw [← exk_merge_p5 h vs5 tmp_s scr_q]; exact sep_cast hm5c (by ac_rfl)
  exact ⟨by omega, by rw [hi1]; exact hcgr_eq, vs_next, hl_next, hfr_next, hmk5,
    hpres_next, hpres_hi_next, hseq_next, hm5c_m⟩

private theorem exk_k4_ws_idx {h : FullHdr} {vs vs4 : ArrVals}
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hws24 : vs4.work_stk2 = vs.work_stk2) (hmax4 : 4 ≤ h.max_vars.toNat)
    (q : Nat) (hq : q < 4)
    (hq' : (BitVec.ofNat 64 q).toNat < vs4.work_stk2.length) :
    vs4.work_stk2[(BitVec.ofNat 64 q).toNat]'hq' =
      vs.work_stk2[q]'(by rw [hws2l]; omega) := by
  have hqn : (BitVec.ofNat 64 q).toNat = q := by
    change q % 2 ^ 64 = q; exact Nat.mod_eq_of_lt (by omega)
  exact Option.some.inj (by simp only [← List.getElem?_eq_getElem, hws24, hqn])

private theorem exk_p5a_init_scr {h : FullHdr} {vs vs5 : ArrVals}
    {cur_g : BitVec 64} {k neg_p i : BitVec 32}
    (hws25 : vs5.work_stk2 = vs.work_stk2) (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hi_cv : i.toNat < h.cur_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcg1 : (cur_g + 1#64).toNat = cur_g.toNat + 1)
    (hi_ws2 : (i.setWidth 64).toNat < vs5.work_stk2.length) :
    (vs5.scratch_buf.set cur_g.toNat ((vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&&
        ~~~1#32) ||| (1#32 ^^^ (neg_p &&& 1#32)))).set
      (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32)) =
    (vs5.scratch_buf.set cur_g.toNat
      (vs5.work_stk2[i.toNat]'(by rw [hws25, hws2l]; omega) &&& ~~~1#32 |||
        1#32 ^^^ neg_p &&& 1#32)).set
      (cur_g.toNat + 1) (268435456#32 ||| k - 1#32) := by
  have hwi5 : vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 =
      vs5.work_stk2[i.toNat]'(by rw [hws25, hws2l]; omega) :=
    Option.some.inj (by simp only [← List.getElem?_eq_getElem, cg_bv_zext32_toNat])
  rw [hwi5, hcg1, show (1#32 : BitVec 32) = 1 from rfl,
    show (1 : BitVec 32) <<< 28 = 268435456#32 from by decide]

private theorem exk_p5a_step_inv {hp : BitVec 64} {h : FullHdr} {vs vs5 : ArrVals}
    {scr_h : List (BitVec 32)} {k i cnt j : BitVec 32} {tmp_j : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat) (hws25 : vs5.work_stk2 = vs.work_stk2)
    (hi_lt : i.toNat < k.toNat) (hj_lt : j.toNat < k.toNat)
    (_hj_le : j.toNat ≤ k.toNat) (hcnt_km1 : cnt.toNat ≤ k.toNat - 1)
    (hgt : i.toNat < j.toNat → cnt.toNat = j.toNat - 1)
    (hle : j.toNat ≤ i.toNat → cnt.toNat = j.toNat)
    (htmpl_j : tmp_j.length = h.max_vars.toNat)
    (hperm_j : ((List.range cnt.toNat).map fun q => tmp_j[q]?.getD 0#32).Perm
      (((List.range j.toNat).filter (· ≠ i.toNat)).map fun q =>
        vs.work_stk2[q]?.getD 0#32 &&& ~~~1#32))
    (hne : j.toNat ≠ i.toNat)
    (_hcnt_tmp : (cnt.setWidth 64).toNat < tmp_j.length)
    (hj_ws2 : (j.setWidth 64).toNat < vs5.work_stk2.length)
    (hm : (array (t := i32) h.tmp_lits
      (tmp_j.set (cnt.setWidth 64).toNat
        (vs5.work_stk2[(j.setWidth 64).toNat]'hj_ws2 &&& ~~~1#32)) ⋆
      (array (t := i32) h.scratch_buf scr_h ⋆ array (t := i32) h.work_stk2 vs5.work_stk2 ⋆
        Eq (h.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter
          (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆ R)) m) :
    ExkPhase5aInv hp h vs vs5 scr_h k i R (cnt + 1#32) (j + 1#32) m := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
  have hcnt_lt : cnt.toNat < k.toNat - 1 := by
    by_cases j.toNat < i.toNat <;>
      first | (have := hle (by omega); omega) | (have := hgt (by omega); omega)
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := by bv_omega
  have hws_j : vs5.work_stk2[(j.setWidth 64).toNat]'hj_ws2 =
      vs.work_stk2[j.toNat]'(by rw [hws2l]; omega) :=
    Option.some.inj (by simp only [← List.getElem?_eq_getElem, hws25, cg_bv_zext32_toNat])
  refine ⟨by rw [hj1]; omega, by rw [hcnt1, hj1]; omega, by rw [hcnt1]; omega,
    fun h => by rw [hcnt1, hj1]; have := hgt (by rw [hj1] at h; omega); omega,
    fun h => by rw [hcnt1, hj1]; have := hle (by rw [hj1] at h; omega); omega,
    _, by simp [htmpl_j], ?_, hm⟩
  rw [hcnt1, hj1, cg_bv_zext32_toNat, hws_j]
  exact xorK_perm_set_step (cnt := cnt.toNat) (j := j.toNat) (i := i.toNat)
    (by omega) (by rw [hws2l]; omega) hperm_j hne

private theorem exk_p5b_step_bounds {k q i : BitVec 32} {g_len g_cap cur_g : BitVec 64}
    {tmp_s tmp_j scr_q scr_h : List (BitVec 32)} {scratch_cap max_vars : Nat}
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5) (hk_mv : k.toNat ≤ max_vars)
    (hi_lt : i.toNat < k.toNat) (_hg_le : g_len.toNat ≤ g_cap.toNat)
    (hcg_eq : cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1))
    (hcap_k : g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ scratch_cap) (hsc : scratch_cap < 2 ^ 28)
    (htmpl_j : tmp_j.length = max_vars) (htmpl_s : tmp_s.length = tmp_j.length)
    (hkm1 : (k - 1#32).toNat = k.toNat - 1) (hq_lt : q.toNat < k.toNat - 1)
    (hscrl_q : scr_q.length = scratch_cap)
    (hpres_q : ∀ idx < cur_g.toNat + 2, scr_q[idx]? = scr_h[idx]?)
    (hpres_q_hi : ∀ idx, g_cap.toNat ≤ idx → scr_q[idx]? = scr_h[idx]?)
    (hcov_q : ∀ r < q.toNat, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?) :
    ∃ hq_tmp : (q.setWidth 64).toNat < tmp_s.length,
      (cur_g + 2#64 + q.setWidth 64).toNat = cur_g.toNat + 2 + q.toNat ∧
      (q + 1#32).toNat = q.toNat + 1 ∧
      (∀ idx < cur_g.toNat + 2,
        (scr_q.set (cur_g + 2#64 + q.setWidth 64).toNat
          (tmp_s[(q.setWidth 64).toNat]'hq_tmp))[idx]? = scr_h[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx →
        (scr_q.set (cur_g + 2#64 + q.setWidth 64).toNat
          (tmp_s[(q.setWidth 64).toNat]'hq_tmp))[idx]? = scr_h[idx]?) ∧
      (∀ r < (q + 1#32).toNat,
        (scr_q.set (cur_g + 2#64 + q.setWidth 64).toNat
          (tmp_s[(q.setWidth 64).toNat]'hq_tmp))[cur_g.toNat + 2 + r]? = tmp_s[r]?) := by
  have hq_tmp : (q.setWidth 64).toNat < tmp_s.length := by
    rw [cg_bv_zext32_toNat, htmpl_s, htmpl_j]; omega
  have hcg_le_cap : cur_g.toNat + (k.toNat + 1) ≤ g_cap.toNat := by
    rw [hcg_eq]
    have : i.toNat * (k.toNat + 1) + (k.toNat + 1) ≤ k.toNat * (k.toNat + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hcg_add : (cur_g + 2#64 + q.setWidth 64).toNat = cur_g.toNat + 2 + q.toNat := by
    have : (cur_g + 2#64).toNat = cur_g.toNat + 2 := by bv_omega
    rw [BitVec.toNat_add, this, cg_bv_zext32_toNat, Nat.mod_eq_of_lt (by omega)]
  have hq1 : (q + 1#32).toNat = q.toNat + 1 := by bv_omega
  have ⟨hp_q, hp_q_hi, hc_q⟩ := xorK_k35_q_step hq_tmp (by omega) (by omega) hcg_add hq_lt (by
    have : cur_g.toNat + 2 + (k.toNat - 1) = g_len.toNat + (i.toNat + 1) * (k.toNat + 1) := by
      rw [hcg_eq, Nat.add_mul]; omega
    have : (i.toNat + 1) * (k.toNat + 1) ≤ k.toNat * (k.toNat + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega) hpres_q hpres_q_hi hcov_q
  exact ⟨hq_tmp, hcg_add, hq1, hp_q, hp_q_hi, by rw [hq1]; exact hc_q⟩

private def ExkPhase4bInv (hp : BitVec 64) (h : FullHdr) (vs vs4 : ArrVals) (k mask : BitVec 32)
    (R : Mem 64 → Prop) (q : BitVec 32) (m : Mem 64) : Prop :=
  q.toNat ≤ k.toNat ∧ ∃ tmp_q : List (BitVec 32), tmp_q.length = h.max_vars.toNat ∧
    (∀ r < q.toNat, (tmp_q[r]?.getD 0#32).toNat =
      ((vs.work_stk2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1))) ∧
    (array (t := i32) h.tmp_lits tmp_q ⋆ array (t := i32) h.work_stk2 vs4.work_stk2 ⋆
      (Eq (h.At hp) ⋆ ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
        ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
          (· ∉ [.work_stk2])) vs4 ⋆ R)) m

private theorem exk_p4b_step_cov {h : FullHdr} {vs vs4 : ArrVals} {k mask q : BitVec 32}
    {tmp_q : List (BitVec 32)}
    (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat) (hws24 : vs4.work_stk2 = vs.work_stk2)
    (hq_lt : q.toNat < k.toNat) (htmpl_q : tmp_q.length = h.max_vars.toNat)
    (hcov_q : ∀ r < q.toNat, (tmp_q[r]?.getD 0#32).toNat =
      ((vs.work_stk2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1)))
    (hq_ws2 : (q.setWidth 64).toNat < vs4.work_stk2.length)
    (hq_tmp : (q.setWidth 64).toNat < tmp_q.length) :
    let val := vs4.work_stk2[(q.setWidth 64).toNat]'hq_ws2 ^^^ ((mask >>> (q.toNat % 32)) &&& 1#32)
    (q + 1#32).toNat = q.toNat + 1 ∧
    ∀ r < (q + 1#32).toNat, ((tmp_q.set (q.setWidth 64).toNat val)[r]?.getD 0#32).toNat =
      ((vs.work_stk2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1)) := by
  have hq1 : (q + 1#32).toNat = q.toNat + 1 := by bv_omega
  have hws_q : vs4.work_stk2[(q.setWidth 64).toNat]'hq_ws2 = vs.work_stk2[q.toNat]?.getD 0#32 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem hq_ws2, hws24,
      cg_bv_zext32_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hval_eq : (vs4.work_stk2[(q.setWidth 64).toNat]'hq_ws2 ^^^
      ((mask >>> (q.toNat % 32)) &&& 1#32)).toNat =
      (vs.work_stk2[q.toNat]?.getD 0#32).toNat ^^^ ((mask.toNat >>> q.toNat) &&& 1) := by
    simp only [hws_q, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (1#32 : BitVec 32).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨hq1, by rw [hq1]; exact xorK_tmp_set_step hq_tmp hval_eq hcov_q⟩

private theorem exk_load32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {xs : List (BitVec 32)} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 32 → Expr Val Cont rs}
    (ha : a.val = base + idx * 4) (hi : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : wp Γ Q X (k (xs[idx.toNat]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_array (t := i32) (by decide)
    (ha.trans (by dsimp only [Ty.bytes, Ty.size]; congr 1
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]))
    hi hm hk

private theorem exk_store32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base idx : BitVec 64} {xs : List (BitVec 32)} {v : Arg Val i32} {a : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (ha : a.val = base + idx * 4) (hi : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m :=
  wp_store_array (t := i32) (by decide)
    (ha.trans (by dsimp only [Ty.bytes, Ty.size]; congr 1
                  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]))
    hi hm hk

private theorem exk_sep_l2r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_cast h (by ac_rfl)

private theorem exk_sep_l2r2 {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (((A ⋆ B) ⋆ C) ⋆ D) m) : (A ⋆ (B ⋆ (C ⋆ D))) m := sep_cast h (by ac_rfl)

private theorem exk_sep_swap2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (Q ⋆ R)) m) : (Q ⋆ (P ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem exk_sep_swap3 {P Q S R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (Q ⋆ (S ⋆ R))) m) : (S ⋆ (P ⋆ (Q ⋆ R))) m := sep_cast h (by ac_rfl)

private theorem exk_sep_c_of_a_bcd {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ ((((B ⋆ C) ⋆ D) ⋆ E) ⋆ F)) m) :
    (C ⋆ (A ⋆ (B ⋆ (D ⋆ (E ⋆ F))))) m := sep_cast h (by ac_rfl)

private theorem exk_sep_ab_6 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (((((A ⋆ B) ⋆ C) ⋆ D) ⋆ E) ⋆ F) m) :
    (A ⋆ (B ⋆ (C ⋆ (D ⋆ (E ⋆ F))))) m := sep_cast h (by ac_rfl)

private theorem exk_p5_sort_copy {Γ : Env} {Q : Post [i64]} {X : XPost}
    {J5 : Cont [i64, i32]} (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs5 : ArrVals}
    {hp g_len g_cap cur_g : BitVec 64} {k neg_p i : BitVec 32}
    {tmp_j : List (BitVec 32)} {R : Mem 64 → Prop} {m5a : Mem 64}
    (hmax4 : 4 ≤ maxA)
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmx : h.max_vars.toNat < 2 * 2 ^ 28)
    (hi_lt : i.toNat < k.toNat) (hg_le : g_len.toNat ≤ g_cap.toNat)
    (hcg_eq : cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1))
    (hcap_k : g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat) (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hscr5l : vs5.scratch_buf.length = h.scratch_cap.toNat)
    (htmpl_j : tmp_j.length = h.max_vars.toNat)
    (hl5 : ArrLensOk h congExtractXorKArrs vs5)
    (hfr5 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf → vs5.get t = vs.get t)
    (hmk5 : CongLitMarksClear h.max_vars.toNat vs5.lit_mark)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat) (hws25 : vs5.work_stk2 = vs.work_stk2)
    (hws2_lt : ∀ q < k.toNat, (vs.work_stk2[q]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat) =
        true)
    (hnp_par : (neg_p &&& 1#32).toNat =
      List.foldl (fun acc i => acc ^^^ (vs.work_stk2[i]?.getD 0#32).toNat % 2) 0
        (List.range k.toNat))
    (hi_ws2 : (i.setWidth 64).toNat < vs5.work_stk2.length)
    (hpres5 : ∀ idx < g_len.toNat, vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hpres5_hi : ∀ idx, g_cap.toNat ≤ idx → vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hseq5 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs5.scratch_buf cur_g.toNat 0)
    (hkm1 : (k - 1#32).toNat = k.toNat - 1) (hk1_len : (k - 1#32).toNat ≤ tmp_j.length)
    (hperm_j : List.Perm ((List.range (k.toNat - 1)).map fun q => tmp_j[q]?.getD 0#32)
      (((List.range k.toNat).filter (· ≠ i.toNat)).map fun q =>
        vs.work_stk2[q]?.getD 0#32 &&& ~~~1#32))
    (hm5a : (array (t := i32) h.tmp_lits tmp_j ⋆
      (array (t := i32) h.scratch_buf
        ((vs5.scratch_buf.set cur_g.toNat
          ((vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
            (1#32 ^^^ (neg_p &&& 1#32)))).set
          (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32))) ⋆
        array (t := i32) h.work_stk2 vs5.work_stk2 ⋆
        Eq (h.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter
          (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆ R)) m5a)
    (ih5 : ∀ (ys : Tup Val [i64, i32]) (m' : Mem 64),
      k.toNat - ys.2.1.toNat < k.toNat - i.toNat →
      ExkPhase5Inv maxA hp h vs F_cur k g_len g_cap R ys.1 ys.2.1 m' → J5 ys m') :
    wp Γ Q X (.call (as := [i64, i32]) (bs := []) "kissat_sort_u32"
      (Arg.var h.tmp_lits, Arg.var (k - 1#32), ()) fun _ =>
      .group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
        .let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool (by decide),
                 args := (Arg.var p.fst, Arg.var (k - 1#32), ()) } fun p_1 =>
          .jnz (.var p_1.fst)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var cur_g, Arg.imm 2, ()) } fun p_2 =>
              .let_ { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var p.fst, ()) } fun p_3 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_2.fst, Arg.var p_3.fst, ()) } fun p_4 =>
                  .let_ { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                    .let_ { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var h.scratch_buf, Arg.var p_5.fst, ()) } fun p_6 =>
                      .let_ { sig := [i32], code := OpCode.zext 32 64,
                              args := (Arg.var p.fst, ()) } fun p_7 =>
                        .let_ { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
                          .let_ { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var h.tmp_lits, Arg.var p_8.fst, ()) } fun p_9 =>
                            .load i32 (.var p_9.fst) fun ld =>
                              .store (.var ld) (.var p_6.fst)
                                (.let_ { sig := [i32, i32], code := OpCode.add i32,
                                         args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                                  .jump Js.fst (Arg.var p.fst, ())))
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var cur_g, Arg.imm 2, ()) } fun p =>
              .let_ { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var (k - 1#32), ()) } fun p_2 =>
                .let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.var p_2.fst, ()) } fun p =>
                  .let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var i, Arg.imm 1, ()) } fun p_3 =>
                    .jump J5 (Arg.var p.fst, Arg.var p_3.fst, ())))
        .nil) fun Js => .jump Js.fst (Arg.imm 0, ())) m5a := by
  let lhs := (vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
    (1#32 ^^^ (neg_p &&& 1#32))
  let scr_h := (vs5.scratch_buf.set cur_g.toNat lhs).set
    (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32))
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨tmp_j, (array (t := i32) h.scratch_buf scr_h ⋆
      array (t := i32) h.work_stk2 vs5.work_stk2 ⋆
      Eq (h.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter
        (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆ R),
    hk1_len, hm5a, fun tmp_s m5b htmpl_s hperm_s _ hm5b => ?_⟩
  dsimp only
  refine LeanQbe.T.wp_loop_inv (ts := [i32])
    (fun (q, ()) m5c => ExkPhase5bInv hp h vs5 g_cap cur_g k scr_h tmp_s R q m5c)
    (fun (q, ()) _ => k.toNat - 1 - q.toNat)
    (fun J5b hJ5b => by
      dsimp only [wp, vals, Arg.val]
      exact hJ5b (0#32, ()) m5b ⟨Nat.zero_le _, scr_h,
        by simp [scr_h, hscr5l], fun _ _ => rfl, fun _ _ => rfl,
        fun _ h => by simp at h, sep_cast hm5b (by ac_rfl)⟩)
    (fun J5b (q, ()) m5c ⟨hq_le, scr_q, hscrl_q, hpres_q, hpres_q_hi, hcov_q, hm5c⟩ ih5b => ?_)
  rw [Blocks.get_here]; step_exk
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · dsimp only [Arg.val] at hc; rw [BitVec.ult, decide_eq_true_eq] at hc
    have hq_lt : q.toNat < k.toNat - 1 := by rw [← hkm1]; exact hc
    have ⟨hq_tmp, hcg_add, hq1, hp_q, hp_q_hi, hc_q⟩ := exk_p5b_step_bounds
      hk3 hk5 (by omega) hi_lt hg_le hcg_eq hcap_k hg_cap hsc htmpl_j htmpl_s hkm1
      hq_lt hscrl_q hpres_q hpres_q_hi hcov_q
    have : i.toNat * (k.toNat + 1) + (k.toNat + 1) ≤ k.toNat * (k.toNat + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hq_scr : (cur_g + 2#64 + q.setWidth 64).toNat < scr_q.length := by omega
    clear hc; step_exk
    refine exk_load32 rfl hq_tmp (exk_sep_ab_6 hm5c) ?_
    refine exk_store32 rfl hq_scr (exk_sep_swap2 (exk_sep_ab_6 hm5c)) fun m hm => ?_
    step_exk
    refine ih5b (q + 1#32, ()) m (by dsimp only; rw [hq1]; omega)
      ⟨by omega, _, by simp [hscrl_q], hp_q, hp_q_hi, hc_q, by
        rw [show (2#64 : BitVec 64) = 2 from rfl]; exact sep_cast hm (by ac_rfl)⟩
  · dsimp only [Arg.val] at hc; rw [BitVec.ult, decide_eq_false_iff_not] at hc
    have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
    step_exk
    refine ih5 (cur_g + 2#64 + (k - 1#32).setWidth 64, i + 1#32, ()) m5c
      (by dsimp only; omega)
      (exk_p5_outer_next hmax4 hk3 hk5 hkcv hcv_le hmx hi_lt
        hg_le hcg_eq hcap_k hg_cap hsc hscr5l hscrl_q htmpl_j htmpl_s hl5 hfr5 hmk5
        hws2l hws25 hws2_lt hodd hnp_par hi_ws2 hpres5 hpres5_hi hseq5 hpres_q
        hpres_q_hi hc hq_le hcov_q hperm_s hperm_j hm5c)

private noncomputable def exkSortCopyExpr (pTmp pScr cur_g : BitVec 64) (kArity i : BitVec 32)
    (J5 : Cont [i64, i32]) : Expr Val Cont [i64] :=
  .call (as := [i64, i32]) (bs := []) "kissat_sort_u32"
    (Arg.var pTmp, Arg.var kArity, ()) fun _ =>
    .group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
      .let_ { sig := [i32, i32], code := OpCode.cmp .ult i32 .bool (by decide),
               args := (Arg.var p.fst, Arg.var kArity, ()) } fun p_1 =>
        .jnz (.var p_1.fst)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var cur_g, Arg.imm 2, ()) } fun p_2 =>
            .let_ { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p.fst, ()) } fun p_3 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_2.fst, Arg.var p_3.fst, ()) } fun p_4 =>
                .let_ { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_4.fst, Arg.imm 4, ()) } fun p_5 =>
                  .let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var pScr, Arg.var p_5.fst, ()) } fun p_6 =>
                    .let_ { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var p.fst, ()) } fun p_7 =>
                      .let_ { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_7.fst, Arg.imm 4, ()) } fun p_8 =>
                        .let_ { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var pTmp, Arg.var p_8.fst, ()) } fun p_9 =>
                          .load i32 (.var p_9.fst) fun ld =>
                            .store (.var ld) (.var p_6.fst)
                              (.let_ { sig := [i32, i32], code := OpCode.add i32,
                                       args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                                .jump Js.fst (Arg.var p.fst, ())))
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var cur_g, Arg.imm 2, ()) } fun p =>
            .let_ { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var kArity, ()) } fun p_2 =>
              .let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.var p_2.fst, ()) } fun p =>
                .let_ { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var i, Arg.imm 1, ()) } fun p_3 =>
                  .jump J5 (Arg.var p.fst, Arg.var p_3.fst, ())))
      .nil) fun Js => .jump Js.fst (Arg.imm 0, ())

private noncomputable def exkAfterPhase4Expr (pWs2 pTmp pScr g_len : BitVec 64)
    (k neg_p : BitVec 32) : Expr Val Cont [i64] :=
  Expr.let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (Arg.var k, Arg.imm 4, ())) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun p =>
     Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
     Expr.let_ (Op.mk (.add i64) (Arg.var pWs2, Arg.var p.fst, ())) fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld =>
     Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p =>
     Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
     Expr.let_ (Op.mk (.add i64) (Arg.var pWs2, Arg.var p.fst, ())) fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld_1 =>
     Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun p =>
     Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
     Expr.let_ (Op.mk (.add i64) (Arg.var pWs2, Arg.var p.fst, ())) fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld_2 =>
     Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 3, ())) fun p =>
     Expr.let_ (Op.mk (.mul i64) (Arg.var p.fst, Arg.imm 4, ())) fun p =>
     Expr.let_ (Op.mk (.add i64) (Arg.var pWs2, Arg.var p.fst, ())) fun p =>
     Expr.load i32 (Arg.var p.fst) fun ld_3 =>
     Expr.call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
       "kissat_congruence_emit_xor4"
       (Arg.var pScr, Arg.var g_len, Arg.var ld, Arg.var ld_1, Arg.var ld_2, Arg.var ld_3, ())
       fun p1 =>
     Expr.call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
       "kissat_congruence_emit_xor4"
       (Arg.var pScr, Arg.var p1.fst, Arg.var ld_1, Arg.var ld, Arg.var ld_2, Arg.var ld_3, ())
       fun p2 =>
     Expr.call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
       "kissat_congruence_emit_xor4"
       (Arg.var pScr, Arg.var p2.fst, Arg.var ld_2, Arg.var ld, Arg.var ld_1, Arg.var ld_3, ())
       fun p3 =>
     Expr.call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
       "kissat_congruence_emit_xor4"
       (Arg.var pScr, Arg.var p3.fst, Arg.var ld_3, Arg.var ld, Arg.var ld_1, Arg.var ld_2, ())
       fun p4 => Expr.ret (Arg.var p4.fst, ()))
    (Expr.let_ (Op.mk (.sub i32) (Arg.var k, Arg.imm 1, ())) fun p_ar =>
     Expr.let_ (Op.mk (.and i32) (Arg.var neg_p, Arg.imm 1, ())) fun p_1 =>
     Expr.let_ (Op.mk (.xor i32) (Arg.imm 1, Arg.var p_1.fst, ())) fun p_2 =>
     Expr.group (sig := [[i64, i32]])
       (fun Js =>
         Blocks.cons
           (fun p_3 =>
             Expr.let_ (Op.mk (.cmp .ult i32 .bool (by decide))
               (Arg.var p_3.snd.fst, Arg.var k, ())) fun p_4 =>
             Expr.jnz (Arg.var p_4.fst)
               (Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_3.snd.fst, ())) fun p_5 =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var p_5.fst, Arg.imm 4, ())) fun p_6 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var pWs2, Arg.var p_6.fst, ())) fun p_7 =>
                Expr.load i32 (Arg.var p_7.fst) fun ld =>
                Expr.let_ (Op.mk (.not i32) (Arg.imm 1, ())) fun p_8 =>
                Expr.let_ (Op.mk (.and i32) (Arg.var ld, Arg.var p_8.fst, ())) fun p_9 =>
                Expr.let_ (Op.mk (.or i32) (Arg.var p_9.fst, Arg.var p_2.fst, ())) fun p_10 =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var p_3.fst, Arg.imm 4, ())) fun p_11 =>
                Expr.let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var p_11.fst, ())) fun p_12 =>
                Expr.store (t := i32) (Arg.var p_10.fst) (Arg.var p_12.fst)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var p_3.fst, Arg.imm 1, ())) fun p_13 =>
                   Expr.let_ (Op.mk (.mul i64) (Arg.var p_13.fst, Arg.imm 4, ())) fun p_14 =>
                   Expr.let_ (Op.mk (.add i64) (Arg.var pScr, Arg.var p_14.fst, ())) fun p_15 =>
                   Expr.let_ (Op.mk (.shl i32) (Arg.imm 1, Arg.imm 28, ())) fun p_16 =>
                   Expr.let_ (Op.mk (.or i32) (Arg.var p_16.fst, Arg.var p_ar.fst, ())) fun p_17 =>
                   Expr.store (t := i32) (Arg.var p_17.fst) (Arg.var p_15.fst)
                     (Expr.group (sig := [[i32, i32]])
                       (fun Js_1 =>
                         Blocks.cons
                           (fun p_18 =>
                             Expr.let_ (Op.mk (.cmp .ult i32 .bool (by decide))
                               (Arg.var p_18.snd.fst, Arg.var k, ())) fun p_19 =>
                             Expr.jnz (Arg.var p_19.fst)
                               (Expr.group (sig := [[i32]])
                                 (fun _ =>
                                   Blocks.cons
                                     (fun pc =>
                                       Expr.let_ (Op.mk (.add i32)
                                         (Arg.var p_18.snd.fst, Arg.imm 1, ())) fun pj1 =>
                                       Expr.jump Js_1.fst (Arg.var pc.fst, Arg.var pj1.fst, ()))
                                     Blocks.nil)
                                 fun Js_c =>
                                 Expr.let_ (Op.mk (.cmp .ne i32 .bool (by decide))
                                   (Arg.var p_18.snd.fst, Arg.var p_3.snd.fst, ())) fun p_ne =>
                                 Expr.jnz (Arg.var p_ne.fst)
                                   (Expr.let_ (Op.mk (.zext 32 64)
                                     (Arg.var p_18.fst, ())) fun pa =>
                                    Expr.let_ (Op.mk (.mul i64)
                                     (Arg.var pa.fst, Arg.imm 4, ())) fun pb =>
                                    Expr.let_ (Op.mk (.add i64)
                                     (Arg.var pTmp, Arg.var pb.fst, ())) fun pc =>
                                    Expr.let_ (Op.mk (.zext 32 64)
                                     (Arg.var p_18.snd.fst, ())) fun pd =>
                                    Expr.let_ (Op.mk (.mul i64)
                                     (Arg.var pd.fst, Arg.imm 4, ())) fun pe =>
                                    Expr.let_ (Op.mk (.add i64)
                                     (Arg.var pWs2, Arg.var pe.fst, ())) fun pf =>
                                    Expr.load i32 (Arg.var pf.fst) fun ld_b =>
                                    Expr.let_ (Op.mk (.not i32) (Arg.imm 1, ())) fun pg =>
                                    Expr.let_ (Op.mk (.and i32)
                                      (Arg.var ld_b, Arg.var pg.fst, ())) fun ph =>
                                    Expr.store (t := i32) (Arg.var ph.fst) (Arg.var pc.fst)
                                      (Expr.let_ (Op.mk (.add i32)
                                        (Arg.var p_18.fst, Arg.imm 1, ())) fun pi =>
                                       Expr.jump Js_c.fst (Arg.var pi.fst, ())))
                                   (Expr.jump Js_c.fst (Arg.var p_18.fst, ())))
                               (exkSortCopyExpr pTmp pScr p_3.fst p_ar.fst p_3.snd.fst Js.fst))
                           Blocks.nil)
                       (fun Js_1 => Expr.jump Js_1.fst (Arg.imm 0, Arg.imm 0, ())))))
               (Expr.ret (Arg.var p_3.fst, ())))
           Blocks.nil)
       (fun Js => Expr.jump Js.fst (Arg.var g_len, Arg.imm 0, ())))

private theorem exk_after_phase4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs4 : ArrVals}
    {hp g_len g_cap : BitVec 64} {k neg_p : BitVec 32}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hmax4 : 4 ≤ maxA) (hmax64 : maxA ≤ congAndArityMax)
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hmx : h.max_vars.toNat < 2 * 2 ^ 28) (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hcap_k : g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat)
    (hws2_lt : ∀ q < k.toNat, (vs.work_stk2[q]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hnp_par : (neg_p &&& 1#32).toNat =
      (List.range k.toNat).foldl (fun acc j => acc ^^^ ((vs.work_stk2[j]?.getD 0#32).toNat % 2)) 0)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hl4 : ArrLensOk h congExtractXorKArrs vs4)
    (hfr4 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs4.get t = vs.get t)
    (hmk4 : CongLitMarksClear h.max_vars.toNat vs4.lit_mark)
    (heven_all : ∀ mc < 2 ^ k.toNat, xorKBitParity k.toNat mc = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (xorKClause vs.work_stk2 k.toNat mc)))
    (hm4 : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs4 ⋆ R) m4)
    (hQ : ∀ (ret : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
      (scr' : List (BitVec 32)) (m' : Mem 64),
      let vs' := ((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr'
      tmp'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
      scr'.length = h.scratch_cap.toNat → CongLitMarksClear h.max_vars.toNat lm' →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
      (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs' ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X (exkAfterPhase4Expr h.work_stk2 h.tmp_lits h.scratch_buf g_len k neg_p) m4 := by
  have hws24 : vs4.work_stk2 = vs.work_stk2 := hfr4 .work_stk2 (by decide) (by decide)
  have hws24_len : vs4.work_stk2.length = 2 * h.max_vars.toNat := by rw [hws24, hws2l]
  have hodd := xorK_eval_odd_of_even_clauses heven_all
  have hws24_b : ∀ n < 4, (BitVec.ofNat 64 n).toNat < vs4.work_stk2.length := fun n hn => by
    rw [hws24_len]; change n % 2 ^ 64 < _; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h0_4 := hws24_b 0 (by omega); have h1_4 := hws24_b 1 (by omega)
  have h2_4 := hws24_b 2 (by omega); have h3_4 := hws24_b 3 (by omega)
  have hm4_ws2 : (array (t := i32) h.work_stk2 vs4.work_stk2 ⋆ (Eq (h.At hp) ⋆
      ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs4 ⋆ R)) m4 := by
    rw [exk_carve_ws2] at hm4; exact sep_cast hm4 (by ac_rfl)
  unfold exkAfterPhase4Expr
  step_exk
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · dsimp only [Arg.val] at hc; rw [decide_eq_true_eq] at hc
    have hk4 : k.toNat = 4 := congrArg BitVec.toNat hc
    have hg20 : g_len.toNat + 20 ≤ g_cap.toNat := by rw [hk4] at hcap_k; omega
    clear hc; step_exk
    refine exk_load32 (by dsimp only [Arg.val]; exact congrArg (h.work_stk2 + ·) (by decide))
      h0_4 hm4_ws2 ?_; step_exk
    refine exk_load32 (by dsimp only [Arg.val]; exact congrArg (h.work_stk2 + ·) (by decide))
      h1_4 hm4_ws2 ?_; step_exk
    refine exk_load32 (by dsimp only [Arg.val]; exact congrArg (h.work_stk2 + ·) (by decide))
      h2_4 hm4_ws2 ?_; step_exk
    refine exk_load32 (by dsimp only [Arg.val]; exact congrArg (h.work_stk2 + ·) (by decide))
      h3_4 hm4_ws2 ?_; step_exk
    rw [exk_k4_ws_idx hws2l hws24 (by omega) 0 (by omega) h0_4,
      exk_k4_ws_idx hws2l hws24 (by omega) 1 (by omega) h1_4,
      exk_k4_ws_idx hws2l hws24 (by omega) 2 (by omega) h2_4,
      exk_k4_ws_idx hws2l hws24 (by omega) 3 (by omega) h3_4]
    exact exk_k4_finish hEmitXor4 hmax4 hmax64 hsc hl4 hfr4 hmk4 hk4
      (by omega) hg20 hg_cap (by rw [hws2l]; omega) hws2_lt hodd hseq0 hm4 hQ
  · have hkm1 : (k - 1#32).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ k.toNat; omega))]; rfl
    have hscr4_eq : vs4.scratch_buf = vs.scratch_buf := hfr4 .scratch_buf (by decide) (by decide)
    step_exk
    refine LeanQbe.T.wp_loop_inv (ts := [i64, i32])
      (fun (cur_g, i, ()) m5 => ExkPhase5Inv maxA hp h vs F_cur k g_len g_cap R cur_g i m5)
      (fun (_cur_g, i, ()) _ => k.toNat - i.toNat)
      (fun J5 hJ5 => by
        dsimp only [wp, vals, Arg.val]
        exact hJ5 (g_len, 0#32, ()) m4 ⟨Nat.zero_le _, by simp, vs4, hl4,
          fun t h1 h2 _ => hfr4 t h1 h2, hmk4, fun _ _ => by rw [hscr4_eq],
          fun _ _ => by rw [hscr4_eq], by rw [hscr4_eq]; exact hseq0, hm4⟩)
      (fun J5 (cur_g, i, ()) m5 ⟨hi_le, hcg_eq, vs5, hl5, hfr5, hmk5, hpres5,
        hpres5_hi, hseq5, hm5⟩ ih5 => ?_)
    have hws25 : vs5.work_stk2 = vs.work_stk2 :=
      hfr5 .work_stk2 (by decide) (by decide) (by decide)
    have hscr5l : vs5.scratch_buf.length = h.scratch_cap.toNat := hl5 .scratch_buf (by decide)
    have htmp5l : vs5.tmp_lits.length = h.max_vars.toNat := hl5 .tmp_lits (by decide)
    change vs5.scratch_buf.length = h.scratch_cap.toNat at hscr5l
    change vs5.tmp_lits.length = h.max_vars.toNat at htmp5l
    exk_split hc
    · exk_ult_t hc
      have hi_lt : i.toNat < k.toNat := hc
      have hi_ws2 : (i.setWidth 64).toNat < vs5.work_stk2.length := by
        rw [cg_bv_zext32_toNat, hws25]; omega
      have hi_add_bd : i.toNat * (k.toNat + 1) + (k.toNat + 1) ≤ k.toNat * (k.toNat + 1) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hcg0 : cur_g.toNat < vs5.scratch_buf.length := by omega
      have hcg1 : (cur_g + 1#64).toNat < vs5.scratch_buf.length := by
        have : (cur_g + 1#64).toNat = cur_g.toNat + 1 := by bv_omega
        omega
      let lhs := (vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
        (1#32 ^^^ (neg_p &&& 1#32))
      let scr_h := (vs5.scratch_buf.set cur_g.toNat lhs).set
        (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32))
      have hm5_p5 : (array (t := i32) h.tmp_lits vs5.tmp_lits ⋆
          array (t := i32) h.scratch_buf vs5.scratch_buf ⋆
          array (t := i32) h.work_stk2 vs5.work_stk2 ⋆
          Eq (h.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter
            (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆ R) m5 := by
        rw [exk_carve_p5] at hm5; exact sep_cast hm5 (by ac_rfl)
      clear hc
      sym =>
        fsteps_nogrp
        · ftactic => {
      rename_i _ pk0 hpk0 _ hm_p0 _ pk1 hpk1 _ hm_p1
      rw [hpk1, hpk0] at hm_p1; clear hm5_p5 hm_p0
      refine LeanQbe.T.wp_loop_inv (ts := [i32, i32])
        (fun (cnt, j, ()) m5a => ExkPhase5aInv hp h vs vs5 scr_h k i R cnt j m5a)
        (fun (_cnt, j, ()) _ => k.toNat - j.toNat)
        (fun J5a hJ5a => by
          dsimp only [wp, vals, Arg.val]
          exact hJ5a (0#32, 0#32, ()) _ ⟨by simp, by simp, by simp, by simp, fun _ => rfl,
            vs5.tmp_lits, htmp5l, by simp, by
              dsimp only [FullHdr.At, scr_h, lhs]
              rw [exk_p5a_init_scr hws25 hws2l (by omega) hcv_le (by bv_omega) hi_ws2]
              exact sep_cast hm_p1 (by ac_rfl)⟩)
        (fun J5a (cnt, j, ()) m5a ⟨hj_le, hcnt_j, hcnt_km1, hgt, hle, tmp_j, htmpl_j,
          hperm_j, hm5a⟩ ih5a => ?_)
      exk_split hc
      · exk_ult_t hc
        have hj_lt : j.toNat < k.toNat := hc
        have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
        clear hc; step_exk
        refine LeanQbe.T.wp_join_group (ts := [i32])
          (fun (cnt', ()) m5a' => ExkPhase5aInv hp h vs vs5 scr_h k i R cnt' (j + 1#32) m5a')
          (fun _ ⟨cnt', ⟨⟩⟩ m5a' h' => by
            rw [Blocks.get_here]; step_exk
            exact ih5a (cnt', j + 1#32, ()) m5a' (by dsimp only; omega) h') ?_
        intro Jj hJj; refine ⟨fun hc => ?_, fun hc => ?_⟩
        · exk_dsimp_cmp hc
          have hne : j.toNat ≠ i.toNat := fun heq => by
            rw [BitVec.eq_of_toNat_eq heq] at hc; simp at hc
          have hcnt_lt : cnt.toNat < k.toNat - 1 := by
            by_cases j.toNat < i.toNat <;>
              first | (have := hle (by omega); omega) | (have := hgt (by omega); omega)
          have hcnt_tmp : (cnt.setWidth 64).toNat < tmp_j.length := by
            rw [cg_bv_zext32_toNat]; omega
          have hj_ws2 : (j.setWidth 64).toNat < vs5.work_stk2.length := by
            rw [cg_bv_zext32_toNat, hws25]; omega
          clear hc; step_exk
          refine exk_load32 rfl hj_ws2 (exk_sep_c_of_a_bcd hm5a) ?_; step_exk
          refine exk_store32 rfl hcnt_tmp hm5a fun m hm => ?_; step_exk
          dsimp only [Arg.val, vals, cast_eq, lift1, lift2, i32,
            Ty.hasFloat, Bool.false_eq_true, ↓reduceIte] at hm
          have hm_step : (array (t := i32) h.tmp_lits
              (tmp_j.set (cnt.setWidth 64).toNat
                (vs5.work_stk2[(j.setWidth 64).toNat]'hj_ws2 &&& ~~~1#32)) ⋆
              (array (t := i32) h.scratch_buf scr_h ⋆ array (t := i32) h.work_stk2
                vs5.work_stk2 ⋆ Eq (h.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter
                  (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆ R)) m := by
            rw [show (1#32 : BitVec 32) = 1 from rfl]; exact sep_cast hm (by ac_rfl)
          refine hJj (cnt + 1#32, ()) m (exk_p5a_step_inv hk5 hkcv hcv_le hws2l hws25
            hi_lt hj_lt hj_le hcnt_km1 hgt hle htmpl_j hperm_j hne hcnt_tmp hj_ws2 hm_step)
        · exk_dsimp_cmp hc
          have heq : j.toNat = i.toNat := congrArg BitVec.toNat (by simpa using hc)
          refine hJj (cnt, ()) m5a ⟨by rw [hj1]; omega, by rw [hj1]; omega,
            hcnt_km1, fun _ => by rw [hj1]; have := hle (by omega); omega,
            fun h => by rw [hj1] at h; omega, tmp_j, htmpl_j, ?_, sep_cast hm5a (by ac_rfl)⟩
          rw [hj1, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
          simpa [heq] using hperm_j
      · exk_ult_f hc
        have hj_eq : j.toNat = k.toNat := by omega
        have hcnt_eq : cnt.toNat = k.toNat - 1 := by
          have := hgt (by rw [hj_eq]; exact hi_lt); omega
        have hk1_len : (k - 1#32).toNat ≤ tmp_j.length := by omega
        clear hc
        unfold exkSortCopyExpr
        exact exk_p5_sort_copy hSort hmax4 hk3 hk5 hkcv hcv_le hmx hi_lt hg_le
          hcg_eq hcap_k hg_cap hsc hscr5l htmpl_j hl5 hfr5 hmk5 hws2l hws25 hws2_lt
          hodd hnp_par hi_ws2 hpres5 hpres5_hi hseq5 hkm1 hk1_len
          (by simpa [hcnt_eq, hj_eq] using hperm_j) hm5a ih5
        }
    · exk_ult_f hc
      have hi_eq5 : i.toNat = k.toNat := by omega
      have hcongr5 : ArrSet h congExtractXorKArrs vs5 = ArrSet h congExtractXorKArrs
          (((vs.set .tmp_lits vs5.tmp_lits).set .lit_mark vs5.lit_mark).set
            .scratch_buf vs5.scratch_buf) :=
        exk_arrs_congr_tmp_lm_scr rfl rfl rfl hfr5
      exact hQ cur_g vs5.tmp_lits vs5.lit_mark vs5.scratch_buf m5
        (hl5 .tmp_lits (by decide)) (hl5 .lit_mark (by decide)) hscr5l hmk5
        (by rw [hcg_eq, hi_eq5]; omega) (by rw [hcg_eq, hi_eq5]; omega)
        hpres5 hpres5_hi hseq5 (hcongr5 ▸ hm5)

private theorem exk_init_bounds_carve {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    (hwb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractXorKArrs vs)
    (hm0 : (Eq (h.toBytes.At hp) ⋆ ArrSet h congExtractXorKArrs vs ⋆ R) m0) :
    h.max_vars.toNat < 2 * 2 ^ 28 ∧ h.scratch_cap.toNat < 2 ^ 28 ∧
    h.cur_vars.toNat ≤ h.max_vars.toNat ∧
    vs.watch_vec.length = 4 * h.max_vars.toNat ∧
    vs.work_stk1.length = 2 * h.max_vars.toNat ∧
    vs.work_stk2.length = 2 * h.max_vars.toNat ∧
    vs.scratch_buf.length = h.scratch_cap.toNat ∧
    vs.tarjan_reach.length = 2 * h.max_vars.toNat ∧
    (True → (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (Eq (h.toBytes.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs ⋆ R))
      m0) := by
  have hmx := hwb.max_vars_lt; have hsc := hcb.scratch_cap_lt
  unfold dimacsBound at hmx hsc
  refine ⟨hmx, hsc, hwb.cur_vars_le, hlen .watch_vec (by decide), hlen .work_stk1 (by decide),
    hlen .work_stk2 (by decide), hlen .scratch_buf (by decide), hlen .tarjan_reach (by decide),
    fun _ => ?_⟩
  rw [exk_carve_ws2] at hm0; exact sep_cast hm0 (by ac_rfl)

/-- FrameCalc WP proof of `kissat_congruence_extract_xor_k`. -/
public theorem kissat_congruence_extract_xor_k_wp (Γ : Env)
    (hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec)
    (hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec) :
    ∀ args m Q X, congExtractXorKSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_xor_k_body args m Q X := by
  rintro ⟨hp, k_neg, g_len, g_cap, ht_off, ht_sz, ⟨⟩⟩ m0 Q X hSpec
  dsimp only [congExtractXorKSpec] at hSpec
  unfold Func.wp kissat_congruence_extract_xor_k_body
  step_exk
  generalize hk_eq : BitVec.setWidth 32 k_neg = k at *
  generalize hnp_eq : BitVec.setWidth 32 (k_neg >>> 32) = neg_p at *
  clear hk_eq hnp_eq
  rcases hSpec with
    ⟨maxA, F0, F_cur, h, vs, R, hmax4, hmax64, hwb, hcb, hlen, har, hnd, hwt,
      hvdom, hvf, hext, hmk, hcl0, hk3, hk5, hkcv, hg_le, hg_cap, hht, hseq0,
      hws2_lt, hnp_par, hent0, hm0, hQ⟩
  dsimp only [FullHdr.At] at hm0
  obtain ⟨hmx, hsc, hcv_le, hwvl, hws1l, hws2l, hscrl, htrjl, mkWs2⟩ :=
    exk_init_bounds_carve hwb hcb hlen hm0
  refine ⟨fun _ => exk_ret_noop hscrl hg_le hseq0 hlen (fun _ _ _ => rfl) hmk hm0 hQ, fun _ => ?_⟩
  step_exk
  refine ⟨fun _ => exk_ret_noop hscrl hg_le hseq0 hlen (fun _ _ _ => rfl) hmk hm0 hQ, fun _ => ?_⟩
  step_exk
  sym =>
    fsteps_nogrp
    · ftactic => exact exk_ret_noop hscrl hg_le hseq0 hlen (fun _ _ _ => rfl) hmk hm0 hQ
    · ftactic => {
  have hm0_ws2 := mkWs2 trivial
  have hk_prod : k.toNat * (k.toNat + 1) ≤ 30 := by
    rcases (by omega : k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5) with h | h | h <;> simp [h]
  have hcap_k : g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat := by
    rename_i hc; rw [Nat.mod_eq_of_lt (by omega)] at hc; exact hc
  -- Phase 1: compute max literal and check distinct variables
  refine LeanQbe.T.wp_loop_inv (ts := [i32, i32])
    (fun (_mx, i, ()) mi => mi = m0 ∧ i.toNat ≤ k.toNat ∧
      ∀ a b, a < b → b < i.toNat →
        (vs.work_stk2[a]?.getD 0#32).toNat / 2 ≠ (vs.work_stk2[b]?.getD 0#32).toNat / 2)
    (fun (_mx, i, ()) _ => k.toNat - i.toNat)
    (fun Jl hJl => by
      dsimp only [wp, vals, Arg.val]
      exact hJl (0#32, 0#32, ()) m0 ⟨rfl, Nat.zero_le _, fun _ _ _ hb => by simp at hb⟩)
    (fun Jl (mx, i, ()) mi ⟨hm_i, hi_le, hdist_i⟩ ihl => ?_)
  have hm_ws2_i : (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.toBytes.At hp) ⋆
      ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs ⋆ R)) mi := hm_i ▸ hm0_ws2
  exk_split hc
  · exk_ult_t hc
    have hi_lt : i.toNat < k.toNat := hc
    have hi_ws2 : (i.setWidth 64).toNat < vs.work_stk2.length := by rw [cg_bv_zext32_toNat]; omega
    let li := vs.work_stk2[(i.setWidth 64).toNat]'hi_ws2
    have hi1 : (i + 1#32).toNat = i.toNat + 1 := by bv_omega
    clear hc; step_exk
    refine exk_load32 rfl hi_ws2 hm_ws2_i ?_
    refine LeanQbe.T.wp_join_group (ts := [i32]) (fun (_next_mx, ()) mj => mj = m0) ?_ ?_
    · rintro _ ⟨next_mx, ⟨⟩⟩ mj hmj
      have hm_ws2_j : (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.toBytes.At hp) ⋆
          ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs ⋆ R)) mj := hmj ▸ hm0_ws2
      rw [Blocks.get_here]; step_exk
      refine LeanQbe.T.wp_loop_inv (ts := [i32])
        (fun (j, ()) mk => mk = m0 ∧ j.toNat ≤ i.toNat ∧
          ∀ a < j.toNat, (vs.work_stk2[a]?.getD 0#32).toNat / 2 ≠ li.toNat / 2)
        (fun (j, ()) _ => i.toNat - j.toNat)
        (fun J2 hJ2 => by
          dsimp only [wp, vals, Arg.val]; exact hJ2 (0#32, ()) mj ⟨hmj, Nat.zero_le _, by simp⟩)
        (fun J2 (j, ()) mk ⟨hmk', hj_le, hdist_j⟩ ihj => ?_)
      have hm_ws2_k : (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.toBytes.At hp) ⋆
          ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs ⋆ R)) mk := hmk' ▸ hm0_ws2
      exk_split hc
      · exk_ult_t hc
        have hj_lt : j.toNat < i.toNat := hc
        have hj_ws2 : (j.setWidth 64).toNat < vs.work_stk2.length := by
          rw [cg_bv_zext32_toNat]; omega
        have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
        clear hc; step_exk
        refine exk_load32 rfl hj_ws2 hm_ws2_k ?_
        step_exk
        refine ⟨fun _ => exk_ret_noop hscrl hg_le hseq0 hlen (fun _ _ _ => rfl) hmk
            (hmk' ▸ hm0) hQ, fun hc => ?_⟩
        dsimp only [Arg.val] at hc; rw [decide_eq_false_iff_not] at hc
        step_exk
        refine ihj (j + 1#32, ()) mk (by dsimp only; omega)
          ⟨hmk', by omega, by
            rw [hj1]; exact xorK_distinct_j_step hj_ws2 (by omega) hdist_j (by
              simpa [li, cg_bv_zext32_toNat, Nat.mod_eq_of_lt (by omega : j.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : i.toNat < 2 ^ 64)] using hc)⟩
      · exk_ult_f hc
        have hj_ge : ¬ j.toNat < i.toNat := hc
        step_exk
        refine ihl (next_mx, i + 1#32, ()) mk (by dsimp only; omega)
          ⟨hmk', by omega, by
            rw [hi1]; exact xorK_distinct_i_step hi_ws2 (by omega) hdist_i
              (fun a ha => hdist_j a (by omega))⟩
    · intro J1 hJ1; step_exk
      exact ⟨fun _ => hJ1 (_, ()) mi hm_i, fun _ => hJ1 (_, ()) mi hm_i⟩
  · exk_ult_f hc
    have hi_eq : i.toNat = k.toNat := by omega
    have hws2_nodup : ∀ a b, a < b → b < k.toNat → (vs.work_stk2[a]?.getD 0#32).toNat / 2 ≠
        (vs.work_stk2[b]?.getD 0#32).toNat / 2 := by simpa [hi_eq] using hdist_i
    clear hc; step_exk
    -- Phase 2: parity / max-literal polarity check
    refine LeanQbe.T.wp_loop_inv (ts := [i32]) (fun (i2, ()) m2 => m2 = m0 ∧ i2.toNat ≤ k.toNat)
      (fun (i2, ()) _ => k.toNat - i2.toNat)
      (fun J2 hJ2 => by dsimp only [wp, vals, Arg.val]; exact hJ2 (0#32, ()) mi ⟨hm_i, by simp⟩)
      (fun J2 (i2, ()) m2 ⟨hm2, hi2_le⟩ ih2 => ?_)
    have hm_ws2_2 : (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ (Eq (h.toBytes.At hp) ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs ⋆ R)) m2 := hm2 ▸ hm0_ws2
    rw [Blocks.get_here]; step_exk
    refine ⟨fun hc => ?_, fun _ => ?_⟩
    · exk_ult_t hc
      have hi2_lt : i2.toNat < k.toNat := hc
      have hi2_ws2 : (i2.setWidth 64).toNat < vs.work_stk2.length := by
        rw [cg_bv_zext32_toNat]; omega
      have hi2_1 : (i2 + 1#32).toNat = i2.toNat + 1 := by bv_omega
      clear hc; step_exk
      refine exk_load32 rfl hi2_ws2 hm_ws2_2 ?_
      refine LeanQbe.T.wp_join_group (ts := []) (fun _ m2' => m2' = m0)
        (fun _ ⟨⟩ m2' hm2' => by
          rw [Blocks.get_here]; step_exk
          exact ih2 (i2 + 1#32, ()) m2' (by dsimp only; omega) ⟨hm2', by omega⟩)
        (fun Jskip hJskip => by
          step_exk; refine ⟨fun _ => ?_, fun _ => hJskip () m2 hm2⟩
          step_exk
          exact ⟨fun _ => exk_ret_noop hscrl hg_le hseq0 hlen (fun _ _ _ => rfl) hmk
            (hm2 ▸ hm0) hQ, fun _ => hJskip () m2 hm2⟩)
    · have hm_p3 : (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ array (t := i32) h.work_stk1
          vs.work_stk1 ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆ (Eq (h.At hp) ⋆
          ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2, .work_stk1, .tarjan_reach]))
            vs ⋆ R)) m2 := by
        have hm0_p3 := hm2 ▸ hm0; rw [exk_carve_p3] at hm0_p3; exact sep_cast hm0_p3 (by ac_rfl)
      step_exk
      -- Phase 3: occurrence count / binary count lower-bound check
      refine LeanQbe.T.wp_loop_inv (ts := [i32]) (fun (i3, ()) m3 => m3 = m0 ∧ i3.toNat ≤ k.toNat)
        (fun (i3, ()) _ => k.toNat - i3.toNat)
        (fun J3 hJ3 => by dsimp only [wp, vals, Arg.val]; exact hJ3 (0#32, ()) m2 ⟨hm2, by simp⟩)
        (fun J3 (i3, ()) m3 ⟨hm3, hi3_le⟩ ih3 => ?_)
      have hm_p3_3 : (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
          array (t := i32) h.work_stk1 vs.work_stk1 ⋆
          array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
          (Eq (h.At hp) ⋆ ArrSet h (congExtractXorKArrs.filter
            (· ∉ [.work_stk2, .work_stk1, .tarjan_reach])) vs ⋆ R)) m3 := hm3 ▸ hm2 ▸ hm_p3
      rw [Blocks.get_here]; step_exk
      refine ⟨fun hc => ?_, fun _ => ?_⟩
      · exk_ult_t hc
        have hi3_lt : i3.toNat < k.toNat := hc
        have ⟨hi3_ws2, hw1_x1', hw1_o1', htrj_pos', htrj_neg'⟩ :=
          exk_p3_bounds hi3_lt hkcv hcv_le hwvl hws1l hws2l htrjl hws2_lt
        have hi3_1 : (i3 + 1#32).toNat = i3.toNat + 1 := by bv_omega
        have hm_p3_r := exk_sep_l2r2 hm_p3_3
        clear hc; step_exk
        refine exk_load32 rfl hi3_ws2 hm_p3_r ?_; step_exk
        refine exk_load32 rfl htrj_pos' (exk_sep_swap3 hm_p3_r) ?_; step_exk
        refine exk_load32 rfl htrj_neg' (exk_sep_swap3 hm_p3_r) ?_; step_exk
        refine ⟨fun _ => exk_ret_noop hscrl hg_le hseq0 hlen
            (fun _ _ _ => rfl) hmk (hm3 ▸ hm0) hQ, fun _ => ?_⟩; step_exk
        refine ⟨fun _ => exk_ret_noop hscrl hg_le hseq0 hlen
            (fun _ _ _ => rfl) hmk (hm3 ▸ hm0) hQ, fun _ => ?_⟩; step_exk
        exact ih3 (i3 + 1#32, ()) m3 (by dsimp only; omega) ⟨hm3, by omega⟩
      · have hlim_shl : ((1 : BitVec 32) <<< (k.toNat % 32)).toNat = 2 ^ k.toNat := by
          rcases (by omega : k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5) with hk | hk | hk <;>
            simp [hk]
        step_exk
        -- Phase 4: verify all 2^(k-1) even-parity clauses exist
        refine LeanQbe.T.wp_loop_inv (ts := [i32])
          (fun (mask, ()) m4 => ExkPhase4Inv hp h vs F_cur k R mask m4)
          (fun (mask, ()) _ => 2 ^ k.toNat - mask.toNat)
          (fun J4 hJ4 => by
            dsimp only [wp, vals, Arg.val]
            refine hJ4 (1#32, ()) m3 ⟨by decide, by
              rcases (by omega : k.toNat = 3 ∨ k.toNat = 4 ∨ k.toNat = 5) with hk | hk | hk <;>
                simp [hk], vs, hlen, fun _ _ _ => rfl, hmk, fun mc hmc _ => by
                have hmz : mc = 0 := by have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; omega
                subst hmz; simpa [xorKClause, Nat.zero_shiftRight, Nat.zero_and] using hent0,
              hm3 ▸ hm0⟩)
          (fun J4 (mask, ()) m4 ⟨hm_ge1, hm_le, vs4, hl4, hfr4, hmk4, heven_i, hm4⟩ ih4 => ?_)
        have hws24 : vs4.work_stk2 = vs.work_stk2 := hfr4 .work_stk2 (by decide) (by decide)
        have hws24_len : vs4.work_stk2.length = 2 * h.max_vars.toNat := by rw [hws24, hws2l]
        exk_split hc
        · exk_ult_t hc
          have hm_lt : mask.toNat < 2 ^ k.toNat := by rw [← hlim_shl]; exact hc
          have hm1 : (mask + 1#32).toNat = mask.toNat + 1 := by bv_omega
          clear hc; step_exk
          refine LeanQbe.T.wp_loop_inv (ts := [i32, i32])
            (fun (odd, j, ()) m4a =>
              m4a = m4 ∧ j.toNat ≤ k.toNat ∧ odd.toNat = xorKBitParity j.toNat mask.toNat)
            (fun (_odd, j, ()) _ => k.toNat - j.toNat)
            (fun J4a hJ4a => by
              dsimp only [wp, vals, Arg.val]; exact hJ4a (0#32, 0#32, ()) m4 ⟨rfl, by simp, rfl⟩)
            (fun J4a (odd, j, ()) m4a ⟨hm4a, hj_le, hodd_eq⟩ ih4a => ?_)
          exk_split hc
          · exk_ult_t hc
            have hj_lt : j.toNat < k.toNat := hc
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by bv_omega
            clear hc; step_exk
            refine ih4a (odd ^^^ ((mask >>> (j.toNat % 32)) &&& 1), j + 1#32, ()) m4a
              (by dsimp only; omega) ⟨hm4a, by omega, ?_⟩
            rw [hj1, xorKBitParity, BitVec.toNat_xor, BitVec.toNat_and,
              show (1 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ushiftRight,
              Nat.mod_eq_of_lt (by omega), hodd_eq]
          · exk_ult_f hc
            have hj_eq : j.toNat = k.toNat := by omega
            clear hc; step_exk
            refine LeanQbe.T.wp_join_group (ts := [i32])
              (fun _ m4b => ∃ vs5 : ArrVals, ArrLensOk h congExtractXorKArrs vs5 ∧
                (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs5.get t = vs.get t) ∧
                CongLitMarksClear h.max_vars.toNat vs5.lit_mark ∧
                (xorKBitParity k.toNat mask.toNat = 0 → (cnfOfClauses F_cur).EntailsClause
                  (cnfClause (xorKClause vs.work_stk2 k.toNat mask.toNat))) ∧
                (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m4b) ?_ ?_
            · rintro _ ⟨_, ⟨⟩⟩ m4b ⟨vs5, hl5, hfr5, hmk5, hnew, hm5⟩
              rw [Blocks.get_here]; step_exk
              refine ih4 (mask + 1#32, ()) m4b (by dsimp only; omega)
                ⟨by omega, by omega, vs5, hl5, hfr5, hmk5, fun mc hmc hpar => by
                  by_cases hmeq : mc = mask.toNat
                  · subst hmeq; exact hnew hpar
                  · exact heven_i mc (by omega) hpar, hm5⟩
            · intro Jnext hJnext; step_exk
              refine ⟨fun hc => ?_, fun hc => ?_⟩
              · exk_dsimp_cmp hc; rw [decide_eq_true_eq] at hc
                have hpar0 : xorKBitParity k.toNat mask.toNat = 0 := by
                  rw [← hj_eq, ← hodd_eq]; exact congrArg BitVec.toNat hc
                clear hc
                have hm4_t : (array (t := i32) h.tmp_lits vs4.tmp_lits ⋆
                    array (t := i32) h.work_stk2 vs4.work_stk2 ⋆
                    (Eq (h.At hp) ⋆ ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
                      ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
                        (· ∉ [.work_stk2])) vs4 ⋆ R)) m4 := by
                  have h4 := hm4; rw [exk_carve_hck_tmp_ws2] at h4; exact sep_cast h4 (by ac_rfl)
                step_exk
                refine LeanQbe.T.wp_loop_inv (ts := [i32])
                  (fun (q, ()) m4c => ExkPhase4bInv hp h vs vs4 k mask R q m4c)
                  (fun (q, ()) _ => k.toNat - q.toNat)
                  (fun J4b hJ4b => by
                    dsimp only [wp, vals, Arg.val]
                    exact hJ4b (0#32, ()) m4a ⟨Nat.zero_le _, vs4.tmp_lits,
                      hl4 .tmp_lits (by decide), fun _ hr => by simp at hr, hm4a ▸ hm4_t⟩)
                  (fun J4b (q, ()) m4c ⟨hq_le, tmp_q, htmpl_q, hcov_q, hm4c⟩ ih4b => ?_)
                exk_split hc
                · exk_ult_t hc
                  have hq_lt : q.toNat < k.toNat := hc
                  have hq_ws2 : (q.setWidth 64).toNat < vs4.work_stk2.length := by
                    rw [cg_bv_zext32_toNat, hws24]; omega
                  have hq_tmp : (q.setWidth 64).toNat < tmp_q.length := by
                    rw [cg_bv_zext32_toNat]; omega
                  have ⟨hq1, hcov_q'⟩ := exk_p4b_step_cov hk5 hkcv hcv_le hws2l hws24 hq_lt
                    htmpl_q hcov_q hq_ws2 hq_tmp
                  clear hc; step_exk
                  refine exk_load32 rfl hq_ws2 (exk_sep_swap2 (exk_sep_l2r hm4c)) ?_; step_exk
                  refine exk_store32 rfl hq_tmp (exk_sep_l2r hm4c) fun m hm => ?_; step_exk
                  refine ih4b (q + 1#32, ()) m (by dsimp only; rw [hq1]; omega) ⟨by omega, _,
                    by simp [htmpl_q], hcov_q', by
                      rw [show (1#32 : BitVec 32) = 1 from rfl]; exact sep_cast hm (by ac_rfl)⟩
                · exk_ult_f hc
                  have h_mask : q.toNat = k.toNat := by omega
                  have ⟨htmp_lt, htmp_nd⟩ := xorK_tmp_bounds (fun r hr => hcov_q r (by omega))
                    hws2_lt hws2_nodup
                  have hm4c' : (array (t := i32) h.tmp_lits tmp_q ⋆
                      (Eq (h.At hp) ⋆ ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
                        ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4 ⋆
                        R)) m4c := by
                    rw [← exk_merge_ws2_rest h vs4]; exact sep_cast hm4c (by ac_rfl)
                  clear hc; step_exk
                  refine exk_call_hasClK hHasClK hwb hcb hl4 hfr4 har hnd hwt hvdom hvf hext hmk4
                    hcl0 hht hk3 hk5 hkcv htmpl_q htmp_lt htmp_nd hm4c'
                    fun ok vs5 m5 hl5 hfr5 hmk5 hent5 hm5 => ?_
                  refine ⟨fun hc => ?_, fun _ =>
                    exk_ret_noop hscrl hg_le hseq0 hl5 hfr5 hmk5 hm5 hQ⟩
                  refine hJnext (_, ()) m5 ⟨vs5, hl5, hfr5, hmk5, fun _ => by
                    rw [← xorK_clause_map_eq (fun r hr => hcov_q r (by omega))]
                    exact hent5 hc, hm5⟩
              · exk_dsimp_cmp hc; rw [decide_eq_false_iff_not] at hc
                have hne0 : xorKBitParity k.toNat mask.toNat ≠ 0 := fun hpar => by
                  apply hc; apply BitVec.eq_of_toNat_eq; rw [hodd_eq, hj_eq]; exact hpar
                exact hJnext (_, ()) m4a ⟨vs4, hl4, hfr4, hmk4,
                  fun h => absurd h hne0, hm4a ▸ hm4⟩
        · exk_ult_f hc
          have hm_eq : mask.toNat = 2 ^ k.toNat := by rw [hlim_shl] at hc; omega
          exact exk_after_phase4_wp hEmitXor4 hSort hmax4 hmax64 hk3 hk5 hkcv hcv_le hmx hsc
            hg_le hg_cap hcap_k hws2l hws2_lt hnp_par hseq0 hl4 hfr4 hmk4
            (fun mc hmc => heven_i mc (by omega)) hm4 hQ
  }

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
