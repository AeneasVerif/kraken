/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Learn.LearnClauseCtx
import LeanQbe.T.Examples.Kissat.Src.Learn
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalcExt.SubExprSyntax
import LeanQbe.T.Logic.ControlComb

/-!
# Modular Phases for `kissat_learn_clause` (`Proofs.Learn.LearnClausePhases`)

Witness-free `FC.Head` + `ControlComb` proofs for:
1. `learn_unit_wp`: `tmp_len == 1` unit chrono-backtrack, assignment, `iterating = 1`, and eager
   subsumption.
2. `learn_scan_wp`: `O(n)` max-level tail scan and swap moving the maximum-level tail literal to
   slot `1`.
3. `learn_pre_gc_wp`: pre-add headroom check with optional `defrag` and `kissat_reduce(h, true)`.
4. `learn_retry_step_wp`: single step of the 3-step `defrag` / `reduce(true)` / `reduce_purge`
   retry ladder.

Zero `Proof.*` imports, zero `FullMem`, zero `public section`, zero hub imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Learn

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Learn LeanQbe.T.Examples.Kissat.Src.Learn

c0_subexpr! learnUnitSub from kissat_learn_clause_body at [to_jnz, jnzT]
c0_subexpr_slice! learnScanSub from kissat_learn_clause_body at
  [to_jnz, jnzF]
  cut [raw k at [to_group, body 0, to_group, body 0]]
c0_subexpr_slice! learnPreGcSub from kissat_learn_clause_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_group]
  cut [raw k at [body 0]]
c0_subexpr! learnRetryStepSub from kissat_learn_clause_body at
  [to_jnz, jnzF, to_group, body 0, to_group, body 0, to_group, body 0, to_group,
    body 0, entry, to_jnz, jnzT, to_jnz, jnzT, entry]
private c0_subexpr! learnGcCheckSub from learnRetryStepSub at [to_jnz, jnzF, body 0]
private c0_subexpr! learnOptDefragSub from learnRetryStepSub at [to_jnz, jnzT, entry]

/-! ## 0. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

private theorem hdr_set_iterating_self (h : FullHdr) : h.set_iterating h.iterating = h := by
  cases h; rfl
private theorem lc_z64_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem lc_sub1_toNat {a : BitVec 64} (h : 0 < a.toNat) : (a - 1#64).toNat = a.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem lc_add1_toNat_lt {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h y.isLt)]
private theorem lc_addr8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [lc_z64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))]
private theorem lc_addr4 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show 4 % 2 ^ 64 = 4 from rfl, show i32.bytes = 4 from rfl, Nat.mul_comm]
private theorem lc_addr4_sext1 (base : BitVec 64) :
    base + (1#32 : BitVec 32).signExtend 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * 1) := by
  rw [show ((1#32 : BitVec 32).signExtend 64 * 4#64) = BitVec.ofNat 64 (i32.bytes * 1) by decide]
private theorem lc_div2_lt {a n : Nat} (h : a < 2 * n) : a / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem lc_bytes_at_slice {hp : BitVec 64} {a b c : List UInt8} {off : Nat}
    {val : BitVec 64} (ha : a.length = off) (hb : b = Int.toBytes 8 val.toInt)
    (hc : c.length = 1152 - (off + 8)) (hoff : off + 8 ≤ 1152) :
    Eq ((a ++ b ++ c).At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
      (Eq (a.At hp) ⋆ Eq (c.At (hp + BitVec.ofNat 64 (off + 8))))) := by
  have h2 : b.length = 8 := hb ▸ Int.toBytes_length _ _
  have hfit2 : 8 + (1152 - (off + 8)) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.sub_le _ _) 8) (by decide)
  have hfit1 : off + (8 + (1152 - (off + 8))) ≤ 2 ^ 64 :=
    Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_add_right off 8) hoff)
      (Nat.add_le_add_left (Nat.sub_le _ _) 8)) (by decide)
  rw [List.append_assoc,
    Mem.At_append_sep _ _ hp (by simp only [List.length_append, ha, h2, hc]; exact hfit1),
    Mem.At_append_sep _ _ _ (by simp only [h2, hc]; exact hfit2),
    ha, h2, hb, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← sep_assoc, sep_comm (Eq (a.At hp)), sep_assoc]; rfl
private theorem lc_hdr_slice {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) :
    Eq (h.At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
      (Eq ((h.toBytes.take off).At hp) ⋆
       Eq ((h.toBytes.drop (off + 8)).At (hp + BitVec.ofNat 64 (off + 8))))) := by
  have hbl := FullHdr.toBytes_length h
  have hsp : h.toBytes = h.toBytes.take off ++ (h.toBytes.drop off).take 8 ++
      h.toBytes.drop (off + 8) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  change Eq (h.toBytes.At hp) = _; conv => lhs; rw [hsp]
  exact lc_bytes_at_slice
    (List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff))
    hslice (by rw [List.length_drop, hbl]) hoff
private theorem lc_sep_swap {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by rw [sep_assoc, sep_comm_l A B] at h; exact h
private theorem lc_sep_f2 {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (C ⋆ (A ⋆ (B ⋆ D))) m := by
  simp only [sep_assoc] at h ⊢; rw [sep_comm_l B C, sep_comm_l A C] at h; exact h

section HeadOps
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}

private theorem lc_ld_hdr {h : FullHdr} {hp : BitVec 64} {off : Nat} {val : BitVec 64}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl <|
    head_wp_load (addr := hp + BitVec.ofNat 64 off) rfl
      (loadVal_cell64 (by rw [lc_hdr_slice hoff hslice, sep_assoc] at hm; exact hm)) hk
private theorem lc_st_hdr_imm {h h' : FullHdr} {hp : BitVec 64} {off : Nat} {v0 val : BitVec 64}
    {k : Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 val.toInt ++ h.toBytes.drop (off + 8) = h'.toBytes)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) (.imm val) (.var p.fst) k) m := by
  refine head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl <|
    head_wp_store (val := val) (addr := hp + BitVec.ofNat 64 off) rfl rfl
      (store_cell64 val (by rw [lc_hdr_slice hoff hslice, sep_assoc] at hm; exact hm))
      fun m' hm' => hk m' ?_
  have hbl := FullHdr.toBytes_length h
  have hr : Eq (h'.At hp) = (cell64 (hp + BitVec.ofNat 64 off) val ⋆
      (Eq ((h.toBytes.take off).At hp) ⋆
       Eq ((h.toBytes.drop (off + 8)).At (hp + BitVec.ofNat 64 (off + 8))))) := by
    change Eq (h'.toBytes.At hp) = _; rw [← hupd]
    exact lc_bytes_at_slice
      (List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff))
      rfl (by rw [List.length_drop, hbl]) hoff
  rw [hr, sep_assoc]; exact hm'
private theorem lc_jnz_vals_ne0 {vp : BitVec 64} {vals : List (BitVec 8)} {uip : BitVec 32}
    {eT eF : Expr Val Cont [i64]} (hlt : uip.toNat < vals.length)
    (hm : (array (t := i8) vp vals ⋆ R) m)
    (hT : vals[uip.toNat]'hlt ≠ 0#8 → wp Γ Q X eT m)
    (hF : vals[uip.toNat]'hlt = 0#8 → wp Γ Q X eF m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var uip, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var vp, .var p0.fst, ())) fun p1 =>
      .load i8 (.var p1.fst) fun ld =>
      .let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p2 =>
      .let_ (Op.mk (.sext 8 32) (.var ld, ())) fun p3 =>
      .let_ (Op.mk (.sext 8 32) (.var p2.fst, ())) fun p4 =>
      .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var p3.fst, .var p4.fst, ())) fun p5 =>
      .jnz (.var p5.fst) eT eF) m := by
  refine head_wp_zext (va := uip) rfl (by decide) <|
    head_wp_add (va := vp) (vb := uip.setWidth 64) rfl rfl <|
    head_wp_load (addr := vp + uip.setWidth 64) rfl
      ((lc_addr8 vp uip).symm ▸ loadVal_array (t := i8) (by decide) hlt hm) <|
    head_wp_trunc (va := 0#32) rfl (by decide) <|
    head_wp_sext (va := vals[uip.toNat]'hlt) rfl (by decide) <|
    head_wp_sext (va := (0#32 : BitVec 32).setWidth 8) rfl (by decide) <|
    head_wp_cmp_ne (va := _) (vb := _) rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
  · intro ht; exact hT (fun hz => by simp [hz] at ht)
  · intro hf; exact hF ((i8_sext32_eq0 _).mp (bne_eq_false_iff_eq.mp hf))
private theorem lc_ld_lvl {lp : BitVec 64} {lvl : List (BitVec 32)} {x : BitVec 32}
    {k : K1 [i64] i64} (hlt : x.toNat / 2 < lvl.length)
    (hm : (array (t := i32) lp lvl ⋆ R) m)
    (hk : wp Γ Q X (k ((lvl[x.toNat / 2]'hlt).setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) fun p0 =>
      .let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p1 =>
      .let_ (Op.mk (.lshr i64) (.var p0.fst, .var p1.fst, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (.var p2.fst, .imm 4#64, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (.var lp, .var p3.fst, ())) fun p4 =>
      .load i32 (.var p4.fst) fun ld => .let_ (Op.mk (.zext 32 64) (.var ld, ())) k) m := by
  have ha : lp + (x.setWidth 64 >>> (1 : Nat)) * 4#64 =
      lp + BitVec.ofNat 64 (i32.bytes * (x.toNat / 2)) := by
    rw [lc_addr4]; exact congrArg (fun k => lp + BitVec.ofNat 64 (i32.bytes * k))
      (bv32_zext64_lshr_1 x)
  exact head_wp_zext (va := x) rfl (by decide) <| head_wp_sext (va := 1#32) rfl (by decide) <|
    head_wp_lshr_imm (va := x.setWidth 64) (c := 1) rfl (by decide) <|
    head_wp_mul (va := x.setWidth 64 >>> (1 : Nat)) (vb := 4#64) rfl rfl <|
    head_wp_add (va := lp) (vb := (x.setWidth 64 >>> (1 : Nat)) * 4#64) rfl rfl <|
    head_wp_load (addr := lp + (x.setWidth 64 >>> (1 : Nat)) * 4#64) rfl
      (ha.symm ▸ loadVal_array (t := i32) (by decide) hlt hm) <|
    head_wp_zext (va := lvl[x.toNat / 2]'hlt) rfl (by decide) hk
private theorem lc_ld32_1 {tp : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : 1 < xs.length)
    (hm : (array (t := i32) tp xs ⋆ R) m) (hk : wp Γ Q X (k (xs[1]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.fst, .imm 4#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var tp, .var p1.fst, ())) fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  head_wp_sext (va := 1#32) rfl (by decide) <|
    head_wp_mul (va := (1#32 : BitVec 32).signExtend 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := tp) (vb := (1#32 : BitVec 32).signExtend 64 * 4#64) rfl rfl <|
    head_wp_load (addr := tp + (1#32 : BitVec 32).signExtend 64 * 4#64) rfl
      ((lc_addr4_sext1 tp).symm ▸ loadVal_array (t := i32) (by decide) hlt hm) hk
private theorem lc_st32_1 {tp : BitVec 64} {xs : List (BitVec 32)} {v : BitVec 32}
    {k : Expr Val Cont [i64]} (hlt : 1 < xs.length) (hm : (array (t := i32) tp xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) tp (xs.set 1 v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm 1#32, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.fst, .imm 4#64, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var tp, .var p1.fst, ())) fun p2 =>
      .store (t := i32) (.var v) (.var p2.fst) k) m :=
  head_wp_sext (va := 1#32) rfl (by decide) <|
    head_wp_mul (va := (1#32 : BitVec 32).signExtend 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := tp) (vb := (1#32 : BitVec 32).signExtend 64 * 4#64) rfl rfl <|
    head_wp_store (val := v) (addr := tp + (1#32 : BitVec 32).signExtend 64 * 4#64) rfl rfl
      ((lc_addr4_sext1 tp).symm ▸ store_array v (t := i32) (by decide) hlt hm) hk
private theorem lc_ld32_idx {tp idx : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont [i64]} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) tp xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun p0 =>
      .let_ (Op.mk (.add i64) (.var tp, .var p0.fst, ())) fun p1 =>
      .load i32 (.var p1.fst) k) m :=
  head_wp_mul (va := idx) (vb := 4#64) rfl rfl <|
    head_wp_add (va := tp) (vb := idx * 4#64) rfl rfl <|
    head_wp_load (addr := tp + idx * 4#64) rfl
      ((lc_addr4 tp idx).symm ▸ loadVal_array (t := i32) (by decide) hlt hm) hk
end HeadOps

/-! ## 1. Unit Branch (`tmp_len == 1`: `learn_unit_wp`) -/

public theorem learn_unit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {uip : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hDnl : ∀ a m Q X, learnDnlSpecWith F a m Q X →
      Γ "kissat_determine_new_level" [i64, i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, learnBtSpecWith F a m Q X →
      Γ "kissat_backtrack_after_conflict" [i64, i64] [] a m Q X)
    (hAsgn : ∀ a m Q X, learnAsgnSpecWith F a m Q X →
      Γ "kissat_assign_at_level" [i64, i32, i32, i32] [] a m Q X)
    (hEsub : ∀ a m Q X, learnEsubSpecWith F a m Q X →
      Γ "kissat_eagerly_subsume_last_learned" [i64, i64] [] a m Q X)
    (hinv : LearnClauseOtfsInvW F0 F_cur hp h ext vs)
    (hcur_pos : 0 < h.cur_level.toNat) (htl_is1 : h.tmp_len.toNat = 1)
    (huip_0 : vs.tmp_lits[0]? = some uip) (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.tmp_lits.take h.tmp_len.toNat).map BitVec.toNat)))
    (hm : (LearnClauseMem hp h ext vs ⋆ (F hp h ⋆ R)) m)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m') :
    wp Γ Q X (learnUnitSub hp h.values uip) m := by
  have hlen := hinv.lengths; have hcv_le := hlen.cur_vars_le
  have huip_in : 1 ≤ vs.tmp_lits.length := hlen.tmp_lits_len.symm ▸ htl_is1 ▸ hlen.tmp_len_le
  have hent_unit : (cnfOfClauses F_cur).EntailsClause (cnfClause [uip.toNat]) := by
    rwa [htl_is1, list_take1_eq huip_in huip_0] at hent
  refine head_wp_call (vs := (hp, 0#64, ())) rfl <|
    hDnl _ _ _ _ ⟨h, ext, vs, R, hlen, hm, fun nlvl_u m' _ hnlvl_bds hm' => ?_⟩
  have hnlvl_lt : nlvl_u.toNat < h.cur_level.toNat :=
    (hnlvl_bds hcur_pos (by simpa using hcur_pos)).2
  refine head_wp_call (vs := (hp, nlvl_u, ())) rfl <| hBt _ _ _ _ ⟨F0, F_cur, h, ext, vs, R, hinv,
    fun hlt => Nat.lt_of_lt_of_le hlt
      (Nat.le_trans hinv.core.cur_level_le (Nat.le_trans hlen.trail_end_le hcv_le)), hm', ?_⟩
  intro te' prop' cl' unass' ta' ba' hl' qsi' qss' vs_bt m_bt _ hbt hm_bt
  let h_bt := backtrackHdr h te' prop' cl' unass' ta' ba' hl' qsi' qss'
  have hbt_sp := learnSparse_of_backtrack hinv hbt hnlvl_lt
  have hcl_lt : h_bt.cur_level.toNat < h.cur_level.toNat := by
    rw [hbt.cur_level_eq]; exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hnlvl_lt
  have hws1_bt : vs_bt.work_stk1 = vs.work_stk1 := hbt.unowned_eq .work_stk1 (by decide)
  have hws2_bt : vs_bt.work_stk2 = vs.work_stk2 := hbt.unowned_eq .work_stk2 (by decide)
  have hgu_bt : vs_bt.glue_used[23]? = vs.glue_used[23]? :=
    congrArg (·[23]?) (hbt.unowned_eq .glue_used (by decide))
  have htmp_bt : vs_bt.tmp_lits = vs.tmp_lits := hbt.unowned_eq .tmp_lits (by decide)
  have hm_bt' : (LearnClauseMem hp h_bt ext vs_bt ⋆ (F hp h_bt ⋆ R)) m_bt := hm_bt
  clear hm_bt
  have huip_vbd : uip.toNat < vs_bt.values.length :=
    hbt_sp.lengths.values_len.symm ▸ Nat.lt_of_lt_of_le huip_lt (Nat.mul_le_mul_left 2 hcv_le)
  have hbt_vp : h_bt.values = h.values := rfl
  have hm_v := lc_sep_swap (learnMem_extract_values hm_bt')
  rw [hbt_vp] at hm_v
  refine lc_jnz_vals_ne0 huip_vbd hm_v (fun _ => head_wp_ret (vs := (0#64, ())) rfl ?_)
    (fun h0 => ?_)
  · exact hQ 0#64 h_bt ext vs_bt m_bt
      ⟨rfl, Or.inl rfl, rfl, Nat.le_refl _, rfl, rfl, hws1_bt, hws2_bt, hgu_bt,
        (fun hc => by cases hc), (fun _ => hbt_sp), (fun hc => by cases hc)⟩ hm_bt'
  · have huip_z : vs_bt.values[uip.toNat]?.getD 0#8 = 0#8 := by
      rw [List.getElem?_eq_getElem huip_vbd, Option.getD_some]; exact h0
    have hte_lt : h_bt.trail_end.toNat < h_bt.cur_vars.toNat :=
      learnOtfs_trail_end_lt_of_unassigned
        (ReduceSparseCoreInvW.toLearnSparse hbt_sp.core).toLearnOtfsCoreInvW huip_lt huip_z
    refine head_wp_call (vs := (hp, uip, 0xFFFFFFFF#32, 0#32, ())) rfl <|
      hAsgn _ _ _ _ ⟨h_bt, ext, vs_bt, R, hbt_sp.lengths, hm_bt', ?_⟩
    rw [ite_eq_right (fun hbad => by
      rcases hbad with h1 | h2 | h3
      · exact Nat.not_le.mpr (lc_div2_lt huip_lt) h1
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hte_lt hcv_le) h2
      · exact h3 huip_z)]
    intro unass' unfl' qsi' qss' qf' ql' hl' flags' qp' qn' hp' ps' phases' m_f
      hfl' hph' hqp' hqn' hhp' hps' _ _ _ hm_f
    let h_fin := assignLvlDeactHdr h_bt unass' unfl' qsi' qss' qf' ql' hl'
    let vs_fin :=
      assignLvlDeactArrVals h_bt vs_bt uip 0xFFFFFFFF#32 0#32 flags' qp' qn' hp' ps' phases'
    have hfin_sp := learnSparse_of_assignLvl hbt_sp (rsn := 0xFFFFFFFF#32) (alvl := 0#32)
      (unass' := unass') (unfl' := unfl') (qsi' := qsi') (qss' := qss') (qf' := qf')
      (ql' := ql') (hl' := hl') hfl' hph' hqp' hqn' hhp' hps' huip_lt huip_z (Nat.zero_le _)
      (fun h0 => by simp at h0) (fun _ => hent_unit)
      (fun h0 _ => by simp at h0) (fun h0 _ _ => by simp at h0)
    have hm_f' : (LearnClauseMem hp h_fin ext vs_fin ⋆ (F hp h_fin ⋆ R)) m_f := hm_f
    clear hm_f
    refine wp_join_state0 (fun it_v : BitVec 64 => fun m_it =>
      (LearnClauseMem hp (h_fin.set_iterating it_v) ext vs_fin ⋆ (F hp h_fin ⋆ R)) m_it) ?_ ?_
    · intro _ it_v m_it hm_it; rw [Blocks.get_here]
      let h_it := h_fin.set_iterating it_v
      have hit_sp := learnSparse_of_set_iterating hfin_sp it_v
      have htmp_lt : ∀ k < h_it.tmp_len.toNat,
          (vs_fin.tmp_lits[k]?.getD 0#32).toNat < 2 * h_it.max_vars.toNat := fun k hk => by
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by
          change k < h.tmp_len.toNat at hk; rw [htl_is1] at hk; exact hk))
        subst hk0; change (vs_bt.tmp_lits[0]?.getD 0#32).toNat < 2 * h.max_vars.toNat
        rw [htmp_bt, huip_0, Option.getD_some]
        exact Nat.lt_of_lt_of_le huip_lt (Nat.mul_le_mul_left 2 hcv_le)
      refine head_wp_call (vs := (hp, 0xFFFFFFFF#64, ())) rfl <|
        hEsub _ _ _ _ ⟨F0, F_cur, h_it, ext, vs_fin, R, hit_sp, htmp_lt,
          fun hlt => absurd (show (0xFFFFFFFF#64 : BitVec 64).toNat < 0x80000000 from hlt)
            (by decide), by rwa [← hF hp h_fin h_it ⟨rfl, rfl, rfl⟩], ?_⟩
      intro h_sub vs_sub m_sub hpst_es hm_sub
      exact head_wp_ret (vs := (1#64, ())) rfl <| hQ 1#64 h_sub ext vs_sub m_sub
        ⟨(show h.CfgEq h_sub from hpst_es.cfg_eq), Or.inr (Or.inl rfl), hpst_es.cur_vars_eq,
          hpst_es.fuel_eq ▸ Nat.le_refl _, hpst_es.probing_eq, hpst_es.min_clr_len_eq,
          hpst_es.work_stk1_eq.trans hws1_bt, hpst_es.work_stk2_eq.trans hws2_bt,
          hpst_es.glue_used23_eq.trans hgu_bt, (fun hc => by cases hc), (fun hc => by cases hc),
          (fun _ => ⟨hpst_es.sparse, hpst_es.cur_level_eq.symm ▸ hcl_lt⟩)⟩ hm_sub
    · intro Jit hJit
      have hm_fh := learnMem_focus_hdr hm_f'
      refine lc_ld_hdr (by decide) (FullHdr.slice_probing h_fin) hm_fh <|
        head_wp_cmp_eq (va := h_fin.probing) (vb := 0#64) rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
      · intro _
        refine lc_st_hdr_imm (by decide) (FullHdr.slice_iterating h_fin)
          (FullHdr.set_iterating_toBytes h_fin 1#64) hm_fh fun m' hm' =>
          head_wp_jump rfl rfl <| hJit 1#64 m' (learnMem_unfocus_hdr hm')
      · intro _
        exact head_wp_jump rfl rfl <| hJit h_fin.iterating m_f
          (by rw [hdr_set_iterating_self]; exact hm_f')

/-! ## 2. O(n) Max-Level Tail Scan & Swap (`learn_scan_wp`) -/

private theorem lc_swap_head_perm {α : Type} (a : α) (tl : List α) (b : Nat)
    (hb : b < tl.length) : List.Perm (tl[b]'hb :: tl.set b a) (a :: tl) := by
  induction tl generalizing b with
  | nil => exact absurd hb (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases b with
    | zero => exact List.Perm.swap a x xs
    | succ b =>
      exact (List.Perm.swap x _ _).trans <|
        (List.Perm.cons x (ih b (Nat.lt_of_succ_lt_succ hb))).trans (List.Perm.swap a x xs)

private theorem lc_swap1_tpi {xs : List (BitVec 32)} {n q : Nat}
    (hq1 : 1 < q) (hqn : q < n) (hn : n ≤ xs.length) :
    LcTpi xs ((xs.set q (xs[1]'(Nat.lt_of_lt_of_le (Nat.lt_trans hq1 hqn) hn))).set 1
      (xs[q]'(Nat.lt_of_lt_of_le hqn hn))) n := by
  have h1_lt : 1 < xs.length := Nat.lt_of_lt_of_le (Nat.lt_trans hq1 hqn) hn
  have hq0 : q ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide) hq1)
  refine ⟨by simp only [List.length_set], ?_, ?_⟩
  · rw [List.getElem?_set_ne (by decide : 1 ≠ 0), List.getElem?_set_ne hq0]
  · cases xs with
    | nil => exact absurd h1_lt (Nat.not_lt_zero _)
    | cons x0 rest =>
      cases rest with
      | nil => exact absurd (Nat.lt_of_succ_lt_succ h1_lt) (Nat.not_lt_zero _)
      | cons x1 tl =>
        obtain ⟨q1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        obtain ⟨q', rfl⟩ :=
          Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_succ_lt_succ hq1))
        obtain ⟨n1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans (by decide) hq1) hqn))
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_succ_lt_succ hq1) (Nat.lt_of_succ_lt_succ hqn)))
        have hqn' : q' < n' := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hqn)
        have hn' : n' ≤ tl.length := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hn)
        have hq_t : q' < (tl.take n').length := (List.length_take_of_le hn').symm ▸ hqn'
        change (x0 :: tl[q']'(Nat.lt_of_lt_of_le hqn' hn') :: (tl.set q' x1).take n').Perm
          (x0 :: x1 :: tl.take n')
        rw [List.take_set, ← List.getElem_take (j := n') (h := hq_t)]
        exact List.Perm.cons x0 (lc_swap_head_perm x1 (tl.take n') q' hq_t)

public theorem learn_scan_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R_tl : Mem 64 → Prop} {m : Mem 64}
    (htl_ge2 : 2 ≤ h.tmp_len.toNat) (htl_cv : h.tmp_len.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hcur_pos : 0 < h.cur_level.toNat)
    (htmp_len_arr : vs.tmp_lits.length = h.max_vars.toNat)
    (hll : vs.level.length = h.max_vars.toNat)
    (hmv : h.max_vars.toNat < 2 * dimacsBound)
    (hlits : ∀ k < h.tmp_len.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (htail_lv : ∀ k, 1 ≤ k → k < h.tmp_len.toNat →
      lcLv vs.level (vs.tmp_lits[k]?.getD 0#32) < h.cur_level.toNat)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.level vs.level ⋆ R_tl) m)
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : ∀ (t2 : List (BitVec 32)) (ml_bv : BitVec 64) (m2 : Mem 64),
      LcTpi vs.tmp_lits t2 h.tmp_len.toNat →
      (∀ j, 1 ≤ j → j < h.tmp_len.toNat →
        lcLv vs.level (t2[j]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32)) →
      ml_bv.toNat = lcLv vs.level (t2[1]?.getD 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits t2 ⋆
        array (t := i32) h.level vs.level ⋆ R_tl) m2 →
      wp Γ Q X (k (ml_bv, ())) m2) :
    wp Γ Q X (learnScanSub hp h.tmp_lits h.level k) m := by
  have _ := hmv
  have hback : (h.cur_level - 1#64).toNat = h.cur_level.toNat - 1 := lc_sub1_toNat hcur_pos
  have htl_len : h.tmp_len.toNat ≤ vs.tmp_lits.length :=
    htmp_len_arr.symm ▸ Nat.le_trans htl_cv hcv_le
  have h1_t : 1 < vs.tmp_lits.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) htl_ge2) htl_len
  let x1 := vs.tmp_lits[1]'h1_t
  have hx1_lt : x1.toNat < 2 * h.cur_vars.toNat := by
    have h1 := hlits 1 (Nat.lt_of_lt_of_le (by decide) htl_ge2)
    rwa [List.getElem?_eq_getElem h1_t, Option.getD_some] at h1
  have hx1_v : x1.toNat / 2 < vs.level.length :=
    hll.symm ▸ Nat.lt_of_lt_of_le (lc_div2_lt hx1_lt) hcv_le
  let lv1_32 := vs.level[x1.toNat / 2]'hx1_v
  have hlv1_nat : (lv1_32.setWidth 64).toNat = lcLv vs.level x1 := by
    rw [lc_z64_toNat]; unfold lcLv; rw [List.getElem?_eq_getElem hx1_v, Option.getD_some]
  have hm_hdr : (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      array (t := i32) h.level vs.level ⋆ R_tl)) m := by simpa only [sep_assoc] using hm
  have hm_tmp : (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (Eq (h.At hp) ⋆ (array (t := i32) h.level vs.level ⋆ R_tl))) m :=
    sep_comm_l (Eq (h.At hp)) (array (t := i32) h.tmp_lits vs.tmp_lits) _ ▸
      (by simpa only [sep_assoc] using hm)
  have hm_lvl : (array (t := i32) h.level vs.level ⋆
      (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ R_tl))) m := lc_sep_f2 hm
  refine lc_ld_hdr (by decide) (FullHdr.slice_tmp_len h) hm_hdr <|
    lc_ld_hdr (by decide) (FullHdr.slice_cur_level h) hm_hdr <|
    head_wp_sub (va := h.cur_level) (vb := 1#64) rfl rfl <|
    lc_ld32_1 h1_t hm_tmp <| lc_ld_lvl hx1_v hm_lvl ?_
  refine wp_join_state (ts := [i64, i32, i64])
    (α := BitVec 64 × BitVec 32 × BitVec 64 × List (BitVec 32))
    (fun st => (st.1, st.2.1, st.2.2.1, ()))
    (fun st m2 => LcTpi vs.tmp_lits st.2.2.2 h.tmp_len.toNat ∧
      (∀ j, 1 ≤ j → j < h.tmp_len.toNat →
        lcLv vs.level (st.2.2.2[j]?.getD 0#32) ≤ lcLv vs.level (st.2.2.2[1]?.getD 0#32)) ∧
      st.2.2.1.toNat = lcLv vs.level (st.2.2.2[1]?.getD 0#32) ∧
      st.2.2.1.toNat < h.cur_level.toNat ∧ (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits st.2.2.2 ⋆
        array (t := i32) h.level vs.level ⋆ R_tl) m2) ?_ ?_
  · rintro _ ⟨_q_v, _jl_v, ml_v, t2⟩ m2 ⟨ht2, hmax, hml_eq, hml_lt, hm2⟩
    dsimp only at ht2 hmax hml_eq hml_lt hm2; rw [Blocks.get_here]
    refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
      (fun ml_out m_out => m_out = m2 ∧ ml_out = ml_v)
      (fun _ ml_out m_out ⟨hm_out, hml_o⟩ => by
        rcases hm_out.symm with rfl; rcases hml_o.symm with rfl; rw [Blocks.get_here]
        exact hk t2 ml_v m2 ht2 hmax hml_eq hm2) fun _ hJml => ?_
    refine lc_ld_hdr (by decide) (FullHdr.slice_cur_level h)
        (by simpa only [sep_assoc] using hm2) <|
      head_wp_cmp_uge (va := ml_v) (vb := h.cur_level) rfl rfl <| head_wp_jnz (vc := _) rfl
        (fun ht => absurd (of_decide_eq_true ht) (Nat.not_le.mpr hml_lt))
        (fun _ => head_wp_jump rfl rfl (hJml ml_v m2 ⟨rfl, rfl⟩))
  · intro Jsc hJsc
    refine head_wp_cmp_ult (va := lv1_32.setWidth 64) (vb := h.cur_level - 1#64) rfl rfl <|
      head_wp_jnz (vc := _) rfl ?_ ?_
    · intro _
      refine wp_join_state (ts := [i64, i32, i64, i64])
        (α := BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64)
        (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
        (fun st mF => mF = m ∧ 1 ≤ st.1.toNat ∧ st.1.toNat < h.tmp_len.toNat ∧
          st.2.1 = vs.tmp_lits[st.1.toNat]?.getD 0#32 ∧ st.2.2.1.toNat = lcLv vs.level st.2.1 ∧
          ∀ j, 1 ≤ j → j < h.tmp_len.toNat →
            lcLv vs.level (vs.tmp_lits[j]?.getD 0#32) ≤ st.2.2.1.toNat) ?_ ?_
      · rintro _ ⟨qF, jlF, mlF, _iF⟩ mF ⟨hmF, hqF1, hqFn, hjlF, hmlF, hmaxF⟩
        dsimp only at hmF hqF1 hqFn hjlF hmlF hmaxF; rcases hmF.symm with rfl; rw [Blocks.get_here]
        have hqF_len : qF.toNat < vs.tmp_lits.length := Nat.lt_of_lt_of_le hqFn htl_len
        have hjlF_idx : jlF = vs.tmp_lits[qF.toNat]'hqF_len := by
          rw [hjlF, List.getElem?_eq_getElem hqF_len, Option.getD_some]
        have hqF_lt_c : mlF.toNat < h.cur_level.toNat := by
          have h1 := htail_lv qF.toNat hqF1 hqFn; rwa [← hjlF, ← hmlF] at h1
        refine wp_join_state0 (fun t2 : List (BitVec 32) => fun m2 =>
            LcTpi vs.tmp_lits t2 h.tmp_len.toNat ∧ (∀ j, 1 ≤ j → j < h.tmp_len.toNat →
              lcLv vs.level (t2[j]?.getD 0#32) ≤ lcLv vs.level (t2[1]?.getD 0#32)) ∧
            mlF.toNat = lcLv vs.level (t2[1]?.getD 0#32) ∧ (Eq (h.At hp) ⋆
              array (t := i32) h.tmp_lits t2 ⋆ array (t := i32) h.level vs.level ⋆ R_tl) m2)
          (fun _ t2 m2 ⟨ht2, hmax, hml_t2, hm2⟩ => by
            rw [Blocks.get_here, wp_jump]
            exact hJsc (qF, jlF, mlF, t2) m2 ⟨ht2, hmax, hml_t2, hqF_lt_c, hm2⟩) fun _ hJsw => ?_
        refine head_wp_cmp_ne (va := qF) (vb := 1#64) rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
        · intro hne
          have hq_gt1 : 1 < qF.toNat := Nat.lt_of_le_of_ne hqF1 fun h1 =>
            (bne_iff_ne.mp hne) (BitVec.eq_of_toNat_eq h1.symm)
          let t1 := vs.tmp_lits.set qF.toNat x1; let t_sw := t1.set 1 jlF
          have h1_t1 : 1 < t1.length := by rw [List.length_set]; exact h1_t
          have htpi : LcTpi vs.tmp_lits t_sw h.tmp_len.toNat := by
            dsimp only [t_sw, t1, x1]; rw [hjlF_idx]; exact lc_swap1_tpi hq_gt1 hqFn htl_len
          have ht1_eq : t_sw[1]?.getD 0#32 = jlF := by
            dsimp only [t_sw]; rw [List.getElem?_set_self h1_t1, Option.getD_some]
          have hmax_sw : ∀ j, 1 ≤ j → j < h.tmp_len.toNat →
              lcLv vs.level (t_sw[j]?.getD 0#32) ≤ lcLv vs.level (t_sw[1]?.getD 0#32) :=
            fun j hj1 hjn => by
              rw [ht1_eq, ← hmlF]
              by_cases hj_is1 : j = 1
              · subst hj_is1; rw [ht1_eq, hmlF]; exact Nat.le_refl _
              · dsimp only [t_sw]; rw [List.getElem?_set_ne (Ne.symm hj_is1)]
                by_cases hj_isq : j = qF.toNat
                · subst hj_isq; rw [List.getElem?_set_self hqF_len, Option.getD_some]
                  have h1 := hmaxF 1 (Nat.le_refl _) (Nat.lt_of_lt_of_le (by decide) htl_ge2)
                  rwa [List.getElem?_eq_getElem h1_t, Option.getD_some] at h1
                · rw [List.getElem?_set_ne (Ne.symm hj_isq)]; exact hmaxF j hj1 hjn
          refine head_wp_mul (va := qF) (vb := 4#64) rfl rfl <|
            head_wp_add (va := h.tmp_lits) (vb := qF * 4#64) rfl rfl <| lc_ld32_1 h1_t hm_tmp <|
            head_wp_store (val := x1) (addr := h.tmp_lits + qF * 4#64) rfl rfl
              ((lc_addr4 h.tmp_lits qF).symm ▸ store_array x1 (t := i32) (by decide) hqF_len hm_tmp)
              fun m1 hm1 => lc_st32_1 h1_t1 hm1 fun m2 hm2 =>
                head_wp_jump rfl rfl <| hJsw t_sw m2 ⟨htpi, hmax_sw, by rw [ht1_eq]; exact hmlF, by
                  have h2 : (Eq (h.At hp) ⋆ (array (t := i32) h.tmp_lits t_sw ⋆
                      (array (t := i32) h.level vs.level ⋆ R_tl))) m2 :=
                    sep_comm_l (array (t := i32) h.tmp_lits t_sw) (Eq (h.At hp)) _ ▸ hm2
                  simpa only [sep_assoc] using h2⟩
        · intro heq
          have hq_nat1 : qF.toNat = 1 := by rw [bne_eq_false_iff_eq.mp heq]; rfl
          have h1_get : vs.tmp_lits[1]?.getD 0#32 = jlF := by rw [hjlF, hq_nat1]
          exact head_wp_jump rfl rfl <| hJsw vs.tmp_lits m
            ⟨lcTpi_refl _ _, fun j hj1 hjn => by rw [h1_get, ← hmlF]; exact hmaxF j hj1 hjn,
              by rw [h1_get]; exact hmlF, hm⟩
      · intro Jbrk hJbrk
        refine wp_while_state (ts := [i64, i32, i64, i64])
          (α := BitVec 64 × BitVec 32 × BitVec 64 × BitVec 64)
          (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2, ()))
          (fun st => h.tmp_len.toNat - st.2.2.2.toNat)
          (fun st mI => mI = m ∧ 2 ≤ st.2.2.2.toNat ∧ st.2.2.2.toNat ≤ h.tmp_len.toNat ∧
            1 ≤ st.1.toNat ∧ st.1.toNat < st.2.2.2.toNat ∧
            st.2.1 = vs.tmp_lits[st.1.toNat]?.getD 0#32 ∧ st.2.2.1.toNat = lcLv vs.level st.2.1 ∧
            ∀ k, 1 ≤ k → k < st.2.2.2.toNat →
              lcLv vs.level (vs.tmp_lits[k]?.getD 0#32) ≤ st.2.2.1.toNat) ?_ ?_
        · intro _ hLi
          have h1_get0 : x1 = vs.tmp_lits[(1#64).toNat]?.getD 0#32 := by
            change x1 = vs.tmp_lits[1]?.getD 0#32
            rw [List.getElem?_eq_getElem h1_t, Option.getD_some]
          refine head_wp_jump rfl rfl <| hLi (1#64, x1, lv1_32.setWidth 64, 2#64) m
            ⟨rfl, Nat.le_refl 2, htl_ge2, Nat.le_refl 1, Nat.lt_succ_self 1, h1_get0, hlv1_nat,
              fun k hk1 hk2 => ?_⟩
          have hk : k = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hk2) hk1
          subst hk; rw [hlv1_nat, List.getElem?_eq_getElem h1_t, Option.getD_some]
          exact Nat.le_refl _
        · rintro _ ⟨qI, jlI, mlI, i⟩ mI ⟨hmI, hi2, hi_le, hqI1, hqI_lt, hjlI, hmlI, hmaxI⟩ hLi
          dsimp only at hmI hi2 hi_le hqI1 hqI_lt hjlI hmlI hmaxI
          rcases hmI.symm with rfl; rw [Blocks.get_here]
          refine head_wp_cmp_ult (va := i) (vb := h.tmp_len) rfl rfl <|
            head_wp_jnz (vc := _) rfl ?_ ?_
          · intro hlt_b
            have hi_lt : i.toNat < h.tmp_len.toNat := of_decide_eq_true hlt_b
            have hi_t : i.toNat < vs.tmp_lits.length := Nat.lt_of_lt_of_le hi_lt htl_len
            let xi := vs.tmp_lits[i.toNat]'hi_t
            have hxi_lt : xi.toNat < 2 * h.cur_vars.toNat := by
              have h1 := hlits i.toNat hi_lt
              rwa [List.getElem?_eq_getElem hi_t, Option.getD_some] at h1
            have hxi_v : xi.toNat / 2 < vs.level.length :=
              hll.symm ▸ Nat.lt_of_lt_of_le (lc_div2_lt hxi_lt) hcv_le
            let lxi_32 := vs.level[xi.toNat / 2]'hxi_v
            have hlxi_nat : (lxi_32.setWidth 64).toNat = lcLv vs.level xi := by
              rw [lc_z64_toNat]; unfold lcLv
              rw [List.getElem?_eq_getElem hxi_v, Option.getD_some]
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := lc_add1_toNat_lt hi_lt
            have hxi_get : xi = vs.tmp_lits[i.toNat]?.getD 0#32 := by
              rw [List.getElem?_eq_getElem hi_t, Option.getD_some]
            refine lc_ld32_idx hi_t hm_tmp <| lc_ld_lvl hxi_v hm_lvl ?_
            refine wp_join_state (ts := [i64, i32, i64])
              (α := BitVec 64 × BitVec 32 × BitVec 64) (fun st => (st.1, st.2.1, st.2.2, ()))
              (fun st mN => mN = m ∧ 1 ≤ st.1.toNat ∧ st.1.toNat < i.toNat + 1 ∧
                st.2.1 = vs.tmp_lits[st.1.toNat]?.getD 0#32 ∧ st.2.2.toNat = lcLv vs.level st.2.1 ∧
                ∀ k, 1 ≤ k → k < i.toNat + 1 →
                  lcLv vs.level (vs.tmp_lits[k]?.getD 0#32) ≤ st.2.2.toNat) ?_ ?_
            · rintro _ ⟨qN, jlN, mlN⟩ mN ⟨hmN, hqN1, hqNn, hjlN, hmlN, hmaxN⟩
              dsimp only at hmN hqN1 hqNn hjlN hmlN hmaxN; rcases hmN.symm with rfl
              rw [Blocks.get_here]
              refine head_wp_add (va := i) (vb := 1#64) rfl rfl <|
                head_wp_jump rfl rfl <| hLi (qN, jlN, mlN, i + 1#64) m
                  (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _))
                  ⟨rfl, by rw [hi1]; exact Nat.le_trans hi2 (Nat.le_succ _),
                    by rw [hi1]; exact Nat.succ_le_of_lt hi_lt, hqN1, by rw [hi1]; exact hqNn,
                    hjlN, hmlN, by rw [hi1]; exact hmaxN⟩
            · intro _ hJnx
              refine head_wp_cmp_ugt (va := lxi_32.setWidth 64) (vb := mlI) rfl rfl <|
                head_wp_jnz (vc := _) rfl ?_ ?_
              · intro hgt_b
                have hgt_ml : mlI.toNat < (lxi_32.setWidth 64).toNat := of_decide_eq_true hgt_b
                refine head_wp_cmp_uge (va := lxi_32.setWidth 64) (vb := h.cur_level - 1#64)
                  rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
                · intro hge_b
                  have hge_back : (h.cur_level - 1#64).toNat ≤ (lxi_32.setWidth 64).toNat :=
                    of_decide_eq_true hge_b
                  exact head_wp_jump rfl rfl <| hJbrk (i, xi, lxi_32.setWidth 64, i) m
                    ⟨rfl, Nat.le_trans (by decide) hi2, hi_lt, hxi_get, hlxi_nat, fun j hj1 hjn =>
                      Nat.le_trans (Nat.le_sub_one_of_lt (htail_lv j hj1 hjn)) (hback ▸ hge_back)⟩
                · intro _
                  exact head_wp_jump rfl rfl <| hJnx (i, xi, lxi_32.setWidth 64) m
                    ⟨rfl, Nat.le_trans (by decide) hi2, Nat.lt_succ_self _, hxi_get, hlxi_nat,
                      fun k hk1 hk2 => by
                        by_cases hki : k = i.toNat
                        · subst hki; rw [List.getElem?_eq_getElem hi_t, Option.getD_some, hlxi_nat]
                          exact Nat.le_refl _
                        · exact Nat.le_trans (hmaxI k hk1 (Nat.lt_of_le_of_ne
                            (Nat.le_of_lt_succ hk2) hki)) (Nat.le_of_lt hgt_ml)⟩
              · intro hle_b
                have hle_ml : (lxi_32.setWidth 64).toNat ≤ mlI.toNat :=
                  Nat.le_of_not_lt (of_decide_eq_false hle_b)
                exact head_wp_jump rfl rfl <| hJnx (qI, jlI, mlI) m
                  ⟨rfl, hqI1, Nat.lt_trans hqI_lt (Nat.lt_succ_self _), hjlI, hmlI,
                    fun k hk1 hk2 => by
                      by_cases hki : k = i.toNat
                      · subst hki
                        rw [List.getElem?_eq_getElem hi_t, Option.getD_some, ← hlxi_nat]
                        exact hle_ml
                      · exact hmaxI k hk1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk2) hki)⟩
          · intro hge_b
            have hi_eq : i.toNat = h.tmp_len.toNat :=
              Nat.le_antisymm hi_le (Nat.le_of_not_lt (of_decide_eq_false hge_b))
            rw [hi_eq] at hqI_lt hmaxI
            exact head_wp_jump rfl rfl <| hJbrk (qI, jlI, mlI, i) m
              ⟨rfl, hqI1, hqI_lt, hjlI, hmlI, hmaxI⟩
    · intro hge_b
      have hge_back : (h.cur_level - 1#64).toNat ≤ (lv1_32.setWidth 64).toNat :=
        Nat.le_of_not_lt (of_decide_eq_false hge_b)
      have h1_get : vs.tmp_lits[1]?.getD 0#32 = x1 := by
        rw [List.getElem?_eq_getElem h1_t, Option.getD_some]
      have h1_lt_c : (lv1_32.setWidth 64).toNat < h.cur_level.toNat := by
        rw [hlv1_nat, ← h1_get]; exact htail_lv 1 (Nat.le_refl _) htl_ge2
      exact head_wp_jump rfl rfl <| hJsc (1#64, x1, lv1_32.setWidth 64, vs.tmp_lits) m
        ⟨lcTpi_refl _ _, fun j hj1 hjn => by
          rw [h1_get, ← hlv1_nat]
          exact Nat.le_trans (Nat.le_sub_one_of_lt (htail_lv j hj1 hjn)) (hback ▸ hge_back),
         by rw [h1_get]; exact hlv1_nat, h1_lt_c, hm⟩

/-! ## 3. Pre-Add Headroom GC (`learn_pre_gc_wp`) -/

private def LcReduceJoinInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp nlvl te_bt : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (tmp_sw lvl_bt trl_bt : List (BitVec 32))
    (vals_bt : List (BitVec 8)) (F : LearnExtraFrame) (R : Mem 64 → Prop)
    (gr : BitVec 64) (h_r : FullHdr) (ext_r : List (BitVec 64)) (vs_r : ArrVals)
    (m_r : Mem 64) : Prop :=
  h.CfgEq h_r ∧ LearnClauseSparseInvW F0 F_cur hp h_r ext_r vs_r ∧
  (gr = 0#64 ∨ gr = 1#64 ∨ gr = 20#64) ∧ (gr = 20#64 → F0.Unsat) ∧
  h_r.cur_level.toNat ≤ nlvl.toNat ∧ h_r.cur_vars = h.cur_vars ∧
  h_r.fuel.toNat ≤ h.fuel.toNat ∧ vs_r.tmp_lits = tmp_sw ∧ h_r.tmp_len = h.tmp_len ∧
  h_r.probing = h.probing ∧ h_r.min_clr_len = h.min_clr_len ∧
  vs_r.work_stk1 = vs.work_stk1 ∧ vs_r.work_stk2 = vs.work_stk2 ∧
  vs_r.glue_used[23]? = vs.glue_used[23]? ∧
  (0 < h_r.cur_level.toNat → h_r.cur_level = nlvl ∧ vs_r.values = vals_bt ∧
    vs_r.level = lvl_bt ∧ vs_r.trail = trl_bt ∧ h_r.trail_end = te_bt) ∧
  (LearnClauseMem hp h_r ext_r vs_r ⋆ (F hp h ⋆ R)) m_r

private theorem lc_reduce_join_of_post {F : LearnExtraFrame}
    (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt rr : BitVec 64}
    {h h_lp h_r : FullHdr} {ext_lp ext_r : List (BitVec 64)} {vs vs_lp vs_r : ArrVals}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_r : Mem 64}
    (hpre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_lp ext_lp vs_lp)
    (hpst : LearnReducePost F0 F_cur hp h_lp h_r ext_r vs_lp vs_r rr)
    (hm_r : (LearnClauseMem hp h_r ext_r vs_r ⋆ (F hp h_r ⋆ R)) m_r) :
    LcReduceJoinInv F0 F_cur hp nlvl te_bt h vs tmp_sw lvl_bt trl_bt vals_bt F R
      rr h_r ext_r vs_r m_r :=
  ⟨hpre.cfg_eq.trans hpst.cfg_eq, hpst.sparse, hpst.ret_cases, hpst.unsat_of_20,
    by rw [← hpre.cur_level_eq]; exact hpst.cur_level_le,
    hpst.cur_vars_eq.trans hpre.cur_vars_eq, Nat.le_trans hpst.fuel_le hpre.fuel_le,
    hpst.tmp_eq.trans hpre.tmp_eq, hpst.tmp_len_eq.trans hpre.tmp_len_eq,
    hpst.probing_eq.trans hpre.probing_eq, hpst.min_clr_len_eq.trans hpre.min_clr_len_eq,
    hpst.work_stk1_eq.trans hpre.work_stk1_eq, hpst.work_stk2_eq.trans hpre.work_stk2_eq,
    hpst.glue_used23_eq.trans hpre.glue_used23_eq,
    fun hpos =>
      let ⟨h1, h2, h3, h4, h5⟩ := hpst.trail_pres hpos
      ⟨h1.trans hpre.cur_level_eq, h2.trans hpre.vals_eq, h3.trans hpre.lvl_eq,
        h4.trans hpre.trl_eq, h5.trans hpre.te_eq⟩,
    by rwa [← hF hp h h_r ⟨hpre.cfg_eq.trans hpst.cfg_eq,
      hpst.cur_vars_eq.trans hpre.cur_vars_eq,
      hpst.min_clr_len_eq.trans hpre.min_clr_len_eq⟩] at hm_r⟩

/-- Shared post-`reduce`/`reduce_purge` exit-and-guard proof used by both pre-GC and retry loop. -/
private theorem learn_gc_check_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt rr : BitVec 64}
    {h h_r : FullHdr} {ext_r : List (BitVec 64)} {vs vs_r : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_r : Mem 64} (J_ok : Cont [])
    (hinv : LcReduceJoinInv F0 F_cur hp nlvl te_bt h vs tmp_sw lvl_bt trl_bt vals_bt F R
      rr h_r ext_r vs_r m_r)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m')
    (hJ_ok : ∀ m', (LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_r ext_r vs_r ∧ (LearnClauseMem hp h_r ext_r vs_r ⋆ (F hp h ⋆ R)) m') → J_ok () m') :
    wp Γ Q X (learnGcCheckSub hp h.values uip nlvl (J_ok, ()) rr) m_r := by
  obtain ⟨hcfg, hr_sp, _hr_dom, hr_20, hr_cl_le, hr_cv, hr_fu, hr_tmp, hr_tl, hr_prb, hr_mcl,
    hr_ws1, hr_ws2, hr_gu, hr_pos, hm_r⟩ := hinv
  have hcl_lt_h : h_r.cur_level.toNat < h.cur_level.toNat := Nat.lt_of_le_of_lt hr_cl_le hnlvl_lt
  have hvals_ptr : h_r.values = h.values := congrArg FullHdrCfg.values hcfg
  have huip_vbd : uip.toNat < vs_r.values.length :=
    hr_sp.lengths.values_len.symm ▸
      Nat.lt_of_lt_of_le huip_lt (Nat.mul_le_mul_left 2 (hr_cv ▸ hr_sp.lengths.cur_vars_le))
  have hm_fr : (LearnClauseMem hp h_r ext_r vs_r ⋆ (F hp h_r ⋆ R)) m_r := by
    rwa [← hF hp h h_r ⟨hcfg, hr_cv, hr_mcl⟩]
  have hret1 : Q (1#64, ()) m_r := hQ 1#64 h_r ext_r vs_r m_r
    ⟨hcfg, Or.inr (Or.inl rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu,
      (fun hc => by cases hc), (fun hc => by cases hc), (fun _ => ⟨hr_sp, hcl_lt_h⟩)⟩ hm_fr
  refine head_wp_cmp_eq (va := rr) (vb := 20#64) rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
  · intro h20
    exact head_wp_ret (vs := (20#64, ())) rfl <| hQ 20#64 h_r ext_r vs_r m_r
      ⟨hcfg, Or.inr (Or.inr rfl), hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu,
        (fun _ => ⟨hr_20 (beq_iff_eq.mp h20), hr_sp, hcl_lt_h⟩),
        (fun hc => by cases hc), (fun hc => by cases hc)⟩ hm_fr
  · intro _
    refine head_wp_cmp_ne (va := rr) (vb := 1#64) rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
    · intro _
      exact head_wp_ret (vs := (0#64, ())) rfl <| hQ 0#64 h_r ext_r vs_r m_r
        ⟨hcfg, Or.inl rfl, hr_cv, hr_fu, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu,
          (fun hc => by cases hc), (fun _ => hr_sp), (fun hc => by cases hc)⟩ hm_fr
    · intro _
      refine lc_ld_hdr (by decide) (FullHdr.slice_cur_level h_r) (learnMem_focus_hdr hm_r) <|
        head_wp_cmp_ne (va := h_r.cur_level) (vb := nlvl) rfl rfl <|
        head_wp_jnz (vc := _) rfl (fun _ => head_wp_ret (vs := (1#64, ())) rfl hret1)
          fun hcl_b => ?_
      have hcl_eq : h_r.cur_level = nlvl := bne_eq_false_iff_eq.mp hcl_b
      have hm_v := lc_sep_swap (learnMem_extract_values hm_r); rw [hvals_ptr] at hm_v
      refine lc_jnz_vals_ne0 huip_vbd hm_v
        (fun _ => head_wp_ret (vs := (1#64, ())) rfl hret1) fun _ => ?_
      obtain ⟨_, hr_vals, hr_lvl, hr_trl, hr_te⟩ := hr_pos (hcl_eq ▸ hnlvl_pos)
      exact head_wp_jump rfl rfl <| hJ_ok m_r
        ⟨⟨hcfg, hr_sp, hcl_eq, hr_cv, hr_fu, hr_tmp, hr_tl, hr_vals, hr_lvl, hr_trl,
          hr_te, hr_prb, hr_mcl, hr_ws1, hr_ws2, hr_gu⟩, hm_r⟩

/-- Helper executing `if (h->wusable > 0) kissat_defrag_vectors(h);` and jumping to `Jd`. -/
private theorem learn_opt_defrag_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt : BitVec 64}
    {h h_c : FullHdr} {ext_c : List (BitVec 64)} {vs vs_c : ArrVals}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_c : Mem 64} (Jd : Cont [])
    (hDefrag : ∀ a m Q X, learnDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hpre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_c ext_c vs_c)
    (hm_c : (LearnClauseMem hp h_c ext_c vs_c ⋆ (F hp h ⋆ R)) m_c)
    (hJd : ∀ h_d vs_d m_d,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_d ext_c vs_d →
      (LearnClauseMem hp h_d ext_c vs_d ⋆ (F hp h ⋆ R)) m_d → Jd () m_d) :
    wp Γ Q X (learnOptDefragSub hp (Jd, ())) m_c := by
  refine lc_ld_hdr (by decide) (FullHdr.slice_wusable h_c) (learnMem_focus_hdr hm_c) <|
    head_wp_cmp_ugt (va := h_c.wusable) (vb := 0#64) rfl rfl <| head_wp_jnz (vc := _) rfl ?_
      (fun _ => head_wp_jump rfl rfl <| hJd h_c vs_c m_c hpre hm_c)
  intro _
  refine head_wp_call (vs := (hp, ())) rfl <| hDefrag _ _ _ _ ⟨h_c, ext_c, vs_c, R,
    hpre.sparse.lengths, SparseWatchesInv.toLayout hpre.sparse.core.watches,
    by rwa [← hF hp h h_c ⟨hpre.cfg_eq, hpre.cur_vars_eq, hpre.min_clr_len_eq⟩], ?_⟩
  intro wvec' wstk' wsort' wlen' m_d _ _ hwl' hlay' _ hsame' hm_d
  let h_d := defragHdr h_c wlen'
  let vs_d : ArrVals := { vs_c with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  exact head_wp_jump rfl rfl <| hJd h_d vs_d m_d
    ⟨hpre.cfg_eq, learnSparse_of_defrag hpre.sparse hwl' hlay' hsame', hpre.cur_level_eq,
      hpre.cur_vars_eq, hpre.fuel_le, hpre.tmp_eq, hpre.tmp_len_eq, hpre.vals_eq, hpre.lvl_eq,
      hpre.trl_eq, hpre.te_eq, hpre.probing_eq, hpre.min_clr_len_eq, hpre.work_stk1_eq,
      hpre.work_stk2_eq, hpre.glue_used23_eq⟩
    (by rwa [← hF hp h h_d ⟨hpre.cfg_eq, hpre.cur_vars_eq, hpre.min_clr_len_eq⟩] at hm_d)

public theorem learn_pre_gc_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl te_bt : BitVec 64}
    {h h_bt : FullHdr} {ext : List (BitVec 64)} {vs vs_bt : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {m_bt : Mem 64}
    (hDefrag : ∀ a m Q X, learnDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, learnRedSpecWith F a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hbt_pre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_bt ext vs_bt)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hm_bt : (LearnClauseMem hp h_bt ext vs_bt ⋆ (F hp h ⋆ R)) m_bt)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m')
    {k : Expr Val Cont [i64]}
    (hk : ∀ h_gc ext_gc vs_gc m_gc,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_gc ext_gc vs_gc →
      (LearnClauseMem hp h_gc ext_gc vs_gc ⋆ (F hp h ⋆ R)) m_gc → wp Γ Q X k m_gc) :
    wp Γ Q X (learnPreGcSub hp h.values uip nlvl k) m_bt := by
  refine wp_join_state0 (fun st : FullHdr × List (BitVec 64) × ArrVals => fun m_gc =>
    LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 st.2.1 st.2.2 ∧
    (LearnClauseMem hp st.1 st.2.1 st.2.2 ⋆ (F hp h ⋆ R)) m_gc) ?_ ?_
  · intro _ ⟨h_gc, ext_gc, vs_gc⟩ m_gc ⟨hgc_pre, hm_gc⟩
    dsimp only at hgc_pre hm_gc; rw [Blocks.get_here]; exact hk h_gc ext_gc vs_gc m_gc hgc_pre hm_gc
  · intro Jgc hJgc
    refine wp_join_state0 (fun _ : Unit => fun m_in => m_in = m_bt) ?_ ?_
    · intro _ _ m_in hmin; rcases hmin.symm with rfl; rw [Blocks.get_here]
      refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_d =>
        LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 ext st.2 ∧
        (LearnClauseMem hp st.1 ext st.2 ⋆ (F hp h ⋆ R)) m_d) ?_ ?_
      · intro _ ⟨h_d, vs_d⟩ m_d ⟨hd_pre, hm_d⟩
        dsimp only at hd_pre hm_d; rw [Blocks.get_here]
        refine wp_join_state0 (fun st : FullHdr × List (BitVec 64) × ArrVals => fun m_3 =>
          LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 st.2.1 st.2.2 ∧
          (LearnClauseMem hp st.1 st.2.1 st.2.2 ⋆ (F hp h ⋆ R)) m_3) ?_ ?_
        · intro _ ⟨h_3, ext_3, vs_3⟩ m_3 ⟨h3_pre, hm_3⟩
          dsimp only at h3_pre hm_3; rw [Blocks.get_here]
          exact head_wp_jump rfl rfl <| hJgc (h_3, ext_3, vs_3) m_3 ⟨h3_pre, hm_3⟩
        · intro J3 hJ3
          have hm_dh := learnMem_focus_hdr hm_d
          refine lc_ld_hdr (by decide) (FullHdr.slice_arena_len h_d) hm_dh <|
            lc_ld_hdr (by decide) (FullHdr.slice_tmp_len h_d) hm_dh <|
            head_wp_add (va := h_d.arena_len) (vb := h_d.tmp_len) rfl rfl <|
            head_wp_add (va := h_d.arena_len + h_d.tmp_len) (vb := 8#64) rfl rfl <|
            lc_ld_hdr (by decide) (FullHdr.slice_arena_cap h_d) hm_dh <|
            head_wp_cmp_ugt (va := _) (vb := h_d.arena_cap) rfl rfl <| head_wp_jnz (vc := _) rfl ?_
              (fun _ => head_wp_jump rfl rfl <| hJ3 (h_d, ext, vs_d) m_d ⟨hd_pre, hm_d⟩)
          intro _
          refine head_wp_call (vs := (hp, true, ())) rfl <| hRed _ _ _ _ ⟨rfl, F0, F_cur, h_d,
            ext, vs_d, R, hd_pre.sparse,
            by rwa [← hF hp h h_d ⟨hd_pre.cfg_eq, hd_pre.cur_vars_eq, hd_pre.min_clr_len_eq⟩], ?_⟩
          intro rr h_r ext_r vs_r m_r hpst hm_r
          exact learn_gc_check_wp hF J3 (lc_reduce_join_of_post hF hd_pre hpst hm_r)
            hnlvl_pos hnlvl_lt huip_lt hQ (fun m' hst => hJ3 (h_r, ext_r, vs_r) m' hst)
      · intro Jdef hJdef
        exact learn_opt_defrag_wp hF Jdef hDefrag hbt_pre hm_bt
          (fun h_d vs_d m_d hd hm => hJdef (h_d, vs_d) m_d ⟨hd, hm⟩)
    · intro J_in hJ_in
      have hm_btf := learnMem_focus_hdr hm_bt
      refine lc_ld_hdr (by decide) (FullHdr.slice_arena_len h_bt) hm_btf <|
        lc_ld_hdr (by decide) (FullHdr.slice_tmp_len h_bt) hm_btf <|
        head_wp_add (va := h_bt.arena_len) (vb := h_bt.tmp_len) rfl rfl <|
        head_wp_add (va := h_bt.arena_len + h_bt.tmp_len) (vb := 8#64) rfl rfl <|
        lc_ld_hdr (by decide) (FullHdr.slice_arena_cap h_bt) hm_btf <|
        head_wp_cmp_ugt (va := _) (vb := h_bt.arena_cap) rfl rfl <| head_wp_jnz (vc := _) rfl
          (fun _ => head_wp_jump rfl rfl <| hJ_in () m_bt rfl) fun _ =>
        lc_ld_hdr (by decide) (FullHdr.slice_wcap h_bt) hm_btf <|
        lc_ld_hdr (by decide) (FullHdr.slice_wlen h_bt) hm_btf <|
        head_wp_sub (va := h_bt.wcap) (vb := h_bt.wlen) rfl rfl <|
        head_wp_cmp_ult (va := _) (vb := 32#64) rfl rfl <| head_wp_jnz (vc := _) rfl
          (fun _ => head_wp_jump rfl rfl <| hJ_in () m_bt rfl)
          (fun _ => head_wp_jump rfl rfl <| hJgc (h_bt, ext, vs_bt) m_bt ⟨hbt_pre, hm_bt⟩)

/-! ## 4. 3-Step Retry Loop Step (`learn_retry_step_wp`) -/

public theorem learn_retry_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : LearnExtraFrame} (hF : ∀ hp h₁ h₂, LearnFrameInv h₁ h₂ → F hp h₁ = F hp h₂)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp nlvl step te_bt : BitVec 64}
    {h h_lp : FullHdr} {ext_lp : List (BitVec 64)} {vs vs_lp : ArrVals} {uip : BitVec 32}
    {tmp_sw lvl_bt trl_bt : List (BitVec 32)} {vals_bt : List (BitVec 8)}
    {R : Mem 64 → Prop} {mL : Mem 64}
    (hDefrag : ∀ a m Q X, learnDefragSpecWith F a m Q X →
      Γ "kissat_defrag_vectors" [i64] [] a m Q X)
    (hRed : ∀ a m Q X, learnRedSpecWith F a m Q X →
      Γ "kissat_reduce" [i64, .bool] [i64] a m Q X)
    (hRedPurge : ∀ a m Q X, learnRedPurgeSpecWith F a m Q X →
      Γ "kissat_reduce_purge" [i64] [i64] a m Q X)
    (hlp_pre : LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt
      h_lp ext_lp vs_lp)
    (huip_lt : uip.toNat < 2 * h.cur_vars.toNat)
    (hnlvl_pos : 0 < nlvl.toNat) (hnlvl_lt : nlvl.toNat < h.cur_level.toNat)
    (hmL : (LearnClauseMem hp h_lp ext_lp vs_lp ⋆ (F hp h ⋆ R)) mL)
    (hQ : ∀ r h' ext' vs' m', LearnClausePost F0 F_cur hp h h' ext' vs vs' r →
      (LearnClauseMem hp h' ext' vs' ⋆ (F hp h' ⋆ R)) m' → Q (r, ()) m')
    (J1 : Cont [])
    (hJ1 : ∀ h_pre ext_pre vs_pre m_pre,
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt h_pre ext_pre vs_pre →
      (LearnClauseMem hp h_pre ext_pre vs_pre ⋆ (F hp h ⋆ R)) m_pre → J1 () m_pre) :
    wp Γ Q X (learnRetryStepSub hp h.values uip nlvl step (J1, ())) mL := by
  refine head_wp_cmp_eq (va := step) (vb := 0#64) rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
  · intro _
    refine wp_join_state0 (fun st : FullHdr × ArrVals => fun m_d =>
      LcAddClPre F0 F_cur hp h vs nlvl tmp_sw vals_bt lvl_bt trl_bt te_bt st.1 ext_lp st.2 ∧
      (LearnClauseMem hp st.1 ext_lp st.2 ⋆ (F hp h ⋆ R)) m_d) ?_ ?_
    · intro _ ⟨h_d, vs_d⟩ m_d ⟨hd_pre, hm_d⟩
      dsimp only at hd_pre hm_d; rw [Blocks.get_here]
      exact head_wp_jump rfl rfl <| hJ1 h_d ext_lp vs_d m_d hd_pre hm_d
    · intro Jd hJd
      exact learn_opt_defrag_wp hF Jd hDefrag hlp_pre hmL
        (fun h_d vs_d m_d hd hm => hJd (h_d, vs_d) m_d ⟨hd, hm⟩)
  · intro _
    refine wp_join_state (ts := [i64])
      (fun st : BitVec 64 × FullHdr × List (BitVec 64) × ArrVals => (st.1, ()))
      (fun st m_r => LcReduceJoinInv F0 F_cur hp nlvl te_bt h vs tmp_sw lvl_bt trl_bt vals_bt
        F R st.1 st.2.1 st.2.2.1 st.2.2.2 m_r) ?_ ?_
    · intro _ ⟨gr, h_r, ext_r, vs_r⟩ m_r hinv_r; rw [Blocks.get_here]
      exact learn_gc_check_wp hF J1 hinv_r hnlvl_pos hnlvl_lt huip_lt hQ
        (fun m' ⟨hpre', hm'⟩ => hJ1 h_r ext_r vs_r m' hpre' hm')
    · intro Jr hJr
      have hmL' : (LearnClauseMem hp h_lp ext_lp vs_lp ⋆ (F hp h_lp ⋆ R)) mL := by
        rwa [← hF hp h h_lp ⟨hlp_pre.cfg_eq, hlp_pre.cur_vars_eq, hlp_pre.min_clr_len_eq⟩]
      refine head_wp_cmp_eq (va := step) (vb := 1#64) rfl rfl <| head_wp_jnz (vc := _) rfl ?_ ?_
      · intro _
        refine head_wp_call (vs := (hp, true, ())) rfl <| hRed _ _ _ _
          ⟨rfl, F0, F_cur, h_lp, ext_lp, vs_lp, R, hlp_pre.sparse, hmL', ?_⟩
        intro rr h_r ext_r vs_r m_r hpst hm_r
        exact head_wp_jump rfl rfl <| hJr (rr, h_r, ext_r, vs_r) m_r
          (lc_reduce_join_of_post hF hlp_pre hpst hm_r)
      · intro _
        refine head_wp_call (vs := (hp, ())) rfl <| hRedPurge _ _ _ _
          ⟨F0, F_cur, h_lp, ext_lp, vs_lp, R, hlp_pre.sparse, hmL', ?_⟩
        intro rr h_r ext_r vs_r m_r hpst hm_r
        exact head_wp_jump rfl rfl <| hJr (rr, h_r, ext_r, vs_r) m_r
          (lc_reduce_join_of_post hF hlp_pre hpst hm_r)

end LeanQbe.T.Examples.Kissat.Proofs.Learn
