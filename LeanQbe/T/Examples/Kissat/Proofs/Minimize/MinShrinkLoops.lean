/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Minimize
public import LeanQbe.T.Examples.Kissat.Proofs.Minimize.MinShrinkHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas

/-!
# Early Loop ASTs & WP Proofs for `kissat_shrink_and_minimize_impl`
(`Proofs.Minimize.MinShrinkLoops`)

Factored AST definitions and FrameCalc WP proofs for the initial marking loop, `work_stk1` push
block, fallback `kissat_minimize_literal` loop, and main level-block shrink loop.
(`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Minimize

open Std Std.Internal.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Minimize
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Loop Header, Pure `Nat`/`BitVec` & `MinShrinkScratch` Helpers -/

@[expose] public noncomputable def minShrinkLoopHdr (h : FullHdr) (conf : BitVec 64)
    (b : MinShrinkScratch) : FullHdr :=
  (minDfsHdrUpd (h.set_conflicts conf) b.mcl b.mcf b.ticks).set_res_sz b.resSz

private theorem ms_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)

private theorem ms_sub_lt_sub {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab

private theorem ms_div2_lt {a b : Nat} (h : a < 2 * b) : a / 2 < b :=
  Nat.div_lt_of_lt_mul h

private theorem ms_lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne

private theorem ms_eq_of_le_of_lt_succ {a b : Nat} (h1 : b ≤ a) (h2 : a < b + 1) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h2) h1

private theorem ms_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]
  rfl

private theorem ms_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  rw [ms_addr_u64, bv32_setWidth64_toNat]

private theorem ms_getD_eq_getElem {α : Type _} (d : α) {xs : List α} {i : Nat}
    (hi : i < xs.length) : xs[i]?.getD d = xs[i]'hi := by
  rw [List.getElem?_eq_getElem hi, Option.getD_some]

private theorem ms_get_div2_toNat {xs : List (BitVec 32)} {x : BitVec 32} {m : Nat}
    (hm : x.toNat / 2 = m) (hx : m < xs.length) :
    (xs[x.toNat / 2]?.getD 0#32).toNat = (xs[m]'hx).toNat := by
  subst hm; rw [List.getElem?_eq_getElem hx, Option.getD_some]

private theorem ms_tmp_var_eq {tmp tmp_s : List (BitVec 32)} {i : Nat} (hi : i < tmp.length)
    (heq : tmp[i]? = tmp_s[i]?) :
    (tmp[i]'hi).toNat / 2 = (tmp_s[i]?.getD 0#32).toNat / 2 := by
  rw [← ms_getD_eq_getElem 0#32 hi, heq]

private theorem loopHdr_dfs_compose (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch)
    (mcl' mcf' ticks' : BitVec 64) :
    minDfsHdrUpd (minShrinkLoopHdr h c b) mcl' mcf' ticks' =
      minShrinkLoopHdr h c { b with mcl := mcl', mcf := mcf', ticks := ticks' } := rfl

private theorem minMarkHdr_step_eq (h : FullHdr) (mrk : List (BitVec 8)) (v : Nat)
    (tag : BitVec 8) :
    (h.cur_vars.toNat ≤ v ∨ (mrk[v]?.getD 0#8 &&& tag) ≠ 0#8 → minMarkHdr h mrk v tag = h) ∧
    (¬(h.cur_vars.toNat ≤ v ∨ (mrk[v]?.getD 0#8 &&& tag) ≠ 0#8) → mrk[v]?.getD 0#8 = 0#8 →
      h.min_clr_len.toNat < h.cur_vars.toNat →
      minMarkHdr h mrk v tag = h.set_min_clr_len (h.min_clr_len + 1#64)) ∧
    (¬(h.cur_vars.toNat ≤ v ∨ (mrk[v]?.getD 0#8 &&& tag) ≠ 0#8) → mrk[v]?.getD 0#8 = 0#8 →
      ¬(h.min_clr_len.toNat < h.cur_vars.toNat) →
      minMarkHdr h mrk v tag = h.set_min_clr_full 1#64) ∧
    (¬(h.cur_vars.toNat ≤ v ∨ (mrk[v]?.getD 0#8 &&& tag) ≠ 0#8) → mrk[v]?.getD 0#8 ≠ 0#8 →
      minMarkHdr h mrk v tag = h) :=
  ⟨fun h1 => ite_eq_left h1,
   fun h1 h2 h3 => (ite_eq_right h1).trans ((ite_eq_left h2).trans (ite_eq_left h3)),
   fun h1 h2 h3 => (ite_eq_right h1).trans ((ite_eq_left h2).trans (ite_eq_right h3)),
   fun h1 h2 => (ite_eq_right h1).trans (ite_eq_right h2)⟩

private theorem loopHdr_markHdr (h : FullHdr) (c : BitVec 64) (b : MinShrinkScratch)
    (v : Nat) (tag : BitVec 8) :
    let st := minDfsHdrUpd (h.set_conflicts c) b.mcl b.mcf b.ticks
    let h' := minMarkHdr st b.mrk v tag
    minMarkHdr (minShrinkLoopHdr h c b) b.mrk v tag =
      minShrinkLoopHdr h c
        { b with
          mrk := minMarkMrk st b.mrk v tag
          mclr := minMarkMclr st b.mrk b.mclr v tag
          mcl := h'.min_clr_len
          mcf := h'.min_clr_full } := by
  intro st h'
  have hl := minMarkHdr_step_eq (minShrinkLoopHdr h c b) b.mrk v tag
  have hr := minMarkHdr_step_eq st b.mrk v tag
  by_cases h1 : h.cur_vars.toNat ≤ v ∨ (b.mrk[v]?.getD 0#8 &&& tag) ≠ 0#8
  · rw [hl.1 h1, show h' = st from hr.1 h1]; rfl
  · by_cases h2 : b.mrk[v]?.getD 0#8 = 0#8
    · by_cases h3 : b.mcl.toNat < h.cur_vars.toNat
      · rw [hl.2.1 h1 h2 h3, show h' = st.set_min_clr_len (b.mcl + 1#64) from hr.2.1 h1 h2 h3]; rfl
      · rw [hl.2.2.1 h1 h2 h3, show h' = st.set_min_clr_full 1#64 from hr.2.2.1 h1 h2 h3]; rfl
    · rw [hl.2.2.2 h1 h2, show h' = st from hr.2.2.2 h1 h2]; rfl

private theorem loopHdr_bounds {b : MinShrinkScratch} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 mclr0 lvl rsns ws2 sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hlen : b.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10) (conf : BitVec 64) :
    MinBaseBounds (minShrinkLoopHdr h conf b) b.mrk b.mclr lvl rsns ws2 b.wsort ar trl vals :=
  ⟨hbds.mv_lt, hbds.cv_le, hbds.alen_lt, hbds.trl_end_le, hlen.mcl_le,
    hlen.mrk_len.symm ▸ hbds.mrk_len, hlen.mclr_len.symm ▸ hbds.mclr_len,
    hbds.lvl_len, hbds.rsns_len, hbds.ws2_len,
    hlen.wsort_len.symm ▸ hbds.wsort_len, hbds.ar_len, hbds.trl_len, hbds.vals_len⟩

private theorem loopHdr_trailInv {F_cur} {h : FullHdr} {vals} {lvl rsns trl ar}
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar) (conf : BitVec 64) (b : MinShrinkScratch) :
    MinTrailInv F_cur (minShrinkLoopHdr h conf b) vals lvl rsns trl ar :=
  ⟨htr.arena, htr.cur_level_le, htr.trail_lits_lt, htr.trail_vars_nodup, htr.vals_neg_iff,
    htr.trail_vals_true, htr.vals_pos_on_trail, htr.vals_lvl_le, htr.vals_level0_sound,
    htr.reason_inv_below⟩

/-! ## 2. Call-Aligned Separation Views, Existential Focus & `O(1)` `FC.Head` Kit -/

private def MarkMem (hp : BitVec 64) (h : FullHdr) (conf : BitVec 64)
    (b : MinShrinkScratch) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((minShrinkLoopHdr h conf b).At hp) ⋆ array (t := i8) h.mark b.mrk ⋆
    array (t := i32) h.min_clr b.mclr ⋆ (array (t := i32) h.tmp_lits b.tmp ⋆ R)

private def AnaMem (hp : BitVec 64) (h : FullHdr) (conf : BitVec 64)
    (b : MinShrinkScratch) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((minShrinkLoopHdr h conf b).At hp) ⋆
    (array (t := i32) h.tmp_lits b.tmp ⋆ (array (t := i32) h.work_stk1 b.ws1 ⋆ R))

private def Mk2Mem (hp : BitVec 64) (h : FullHdr) (conf : BitVec 64)
    (lvl rsns ws2 ar : List (BitVec 32)) (b : MinShrinkScratch)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((minShrinkLoopHdr h conf b).At hp) ⋆ array (t := i32) h.reason rsns ⋆
    array (t := i8) h.mark b.mrk ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort b.wsort ⋆
    array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.min_clr b.mclr ⋆
    (array (t := i32) h.tmp_lits b.tmp ⋆ R)

private def ShrinkMem (hp : BitVec 64) (h : FullHdr) (conf : BitVec 64)
    (lvl rsns trl tpos ws2 ar : List (BitVec 32)) (b : MinShrinkScratch)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq ((minShrinkLoopHdr h conf b).At hp) ⋆ array (t := i32) h.tmp_lits b.tmp ⋆
    array (t := i8) h.mark b.mrk ⋆ array (t := i32) h.level lvl ⋆
    array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
    array (t := i32) h.shrink_stk b.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort b.wsort ⋆
    array (t := i32) h.min_clr b.mclr ⋆
    (array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.work_stk1 b.ws1 ⋆ R)

private theorem ms_sep_lcomm (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem ms_sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h

private theorem ms_sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : ((A ⋆ B) ⋆ C) m := (sep_assoc A B C).symm ▸ h

private theorem ms_sep_comm {A B : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) : (B ⋆ A) m := sep_comm A B ▸ h

private theorem ms_sep_rot2 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ R)) m) : (B ⋆ (A ⋆ R)) m := ms_sep_lcomm A B ▸ h

private theorem ms_sep_rot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ R))) m) : (C ⋆ (A ⋆ (B ⋆ R))) m :=
  ms_sep_rot2 (sep_mono_r (fun _ => ms_sep_rot2) h)

private theorem ms_sep_unrot3 {A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ R))) m) : (A ⋆ (B ⋆ (C ⋆ R))) m :=
  sep_mono_r (fun _ => ms_sep_rot2) (ms_sep_rot2 h)

private theorem ms_has_split {A B : Mem 64 → Prop} {m : Mem 64}
    (h : ∃ R, ((A ⋆ B) ⋆ R) m) : (∃ R, (A ⋆ R) m) ∧ (∃ R, (B ⋆ R) m) :=
  Exists.elim h fun R hR =>
    ⟨⟨B ⋆ R, ms_sep_assoc_r hR⟩, ⟨A ⋆ R, ms_sep_rot2 (ms_sep_assoc_r hR)⟩⟩

private theorem ms_sep_mark_eq (H T M L Rs Tr Tp Ss Ws Mc A W R : Mem 64 → Prop) :
    (H ⋆ T ⋆ M ⋆ L ⋆ Rs ⋆ Tr ⋆ Tp ⋆ Ss ⋆ Ws ⋆ Mc ⋆ A ⋆ W ⋆ R) =
      (H ⋆ M ⋆ Mc ⋆ (T ⋆ (L ⋆ Rs ⋆ Tr ⋆ Tp ⋆ Ss ⋆ Ws ⋆ A ⋆ W ⋆ R))) := by
  simp only [sep_assoc]
  rw [ms_sep_lcomm Ws Mc, ms_sep_lcomm Ss Mc, ms_sep_lcomm Tp Mc,
    ms_sep_lcomm Tr Mc, ms_sep_lcomm Rs Mc, ms_sep_lcomm L Mc,
    ms_sep_lcomm T M, ms_sep_lcomm T Mc]

private theorem ms_sep_shrink_eq (P Tp Ss W2 Ws Mc Ar W1 R : Mem 64 → Prop) :
    (P ⋆ Tp ⋆ Ss ⋆ W2 ⋆ Ws ⋆ Mc ⋆ Ar ⋆ W1 ⋆ R) =
      (P ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc ⋆ (Tp ⋆ W1 ⋆ R)) := by
  simp only [sep_assoc]
  rw [ms_sep_lcomm Mc Ar, ms_sep_lcomm Ws Ar, ms_sep_lcomm Tp Ss, ms_sep_lcomm Tp W2,
    ms_sep_lcomm Tp Ar, ms_sep_lcomm Tp Ws, ms_sep_lcomm Tp Mc]

private theorem ms_sep_ana_eq (H T M L Rs Tr Ss W2 Ar Ws Mc Tp W1 R : Mem 64 → Prop) :
    (H ⋆ T ⋆ M ⋆ L ⋆ Rs ⋆ Tr ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc ⋆ (Tp ⋆ W1 ⋆ R)) =
      (H ⋆ (T ⋆ (W1 ⋆ (Tp ⋆ (M ⋆ L ⋆ Rs ⋆ Tr ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc ⋆ R))))) := by
  have h1 : (H ⋆ T ⋆ M ⋆ L ⋆ Rs ⋆ Tr ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc ⋆ (Tp ⋆ W1 ⋆ R)) =
      (H ⋆ (T ⋆ ((M ⋆ L ⋆ Rs ⋆ Tr ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc) ⋆ (Tp ⋆ (W1 ⋆ R))))) := by
    simp only [sep_assoc]
  rw [h1, ms_sep_lcomm Tp W1, ms_sep_lcomm (M ⋆ L ⋆ Rs ⋆ Tr ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc) W1,
    ms_sep_lcomm (M ⋆ L ⋆ Rs ⋆ Tr ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc) Tp]

private theorem ms_sep_shrink_mk2_eq (H T M L Rs Tr Ss W2 Ar Ws Mc Tail : Mem 64 → Prop) :
    (H ⋆ T ⋆ M ⋆ L ⋆ Rs ⋆ Tr ⋆ Ss ⋆ W2 ⋆ Ar ⋆ Ws ⋆ Mc ⋆ Tail) =
      (H ⋆ Rs ⋆ M ⋆ L ⋆ Ar ⋆ Ws ⋆ W2 ⋆ Mc ⋆ (T ⋆ (Tr ⋆ (Ss ⋆ Tail)))) := by
  simp only [sep_assoc]
  rw [ms_sep_lcomm L Rs, ms_sep_lcomm M Rs,
    ms_sep_lcomm W2 Ar, ms_sep_lcomm Ss Ar, ms_sep_lcomm Tr Ar,
    ms_sep_lcomm W2 Ws, ms_sep_lcomm Ss Ws, ms_sep_lcomm Tr Ws,
    ms_sep_lcomm Ss W2, ms_sep_lcomm Tr W2,
    ms_sep_lcomm Ss Mc, ms_sep_lcomm Tr Mc,
    ms_sep_lcomm T Rs, ms_sep_lcomm T M, ms_sep_lcomm T L, ms_sep_lcomm T Ar,
    ms_sep_lcomm T Ws, ms_sep_lcomm T W2, ms_sep_lcomm T Mc]

private def AnaFrame (h : FullHdr) (lvl rsns trl tpos ws2 ar : List (BitVec 32))
    (b : MinShrinkScratch) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.trail_pos tpos ⋆
    (array (t := i8) h.mark b.mrk ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.shrink_stk b.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.wsort b.wsort ⋆
      array (t := i32) h.min_clr b.mclr ⋆ R)

private theorem markMem_pack_eq {hp conf : BitVec 64} {h : FullHdr}
    {lvl rsns trl tpos sstk0 wsort0 ar ws10 : List (BitVec 32)} {b : MinShrinkScratch}
    {R : Mem 64 → Prop} :
    (Eq ((minShrinkLoopHdr h conf b).At hp) ⋆ array (t := i32) h.tmp_lits b.tmp ⋆
      array (t := i8) h.mark b.mrk ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.shrink_stk sstk0 ⋆
      array (t := i32) h.wsort wsort0 ⋆ array (t := i32) h.min_clr b.mclr ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws10 ⋆ R) =
      MarkMem hp h conf b
        (array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
          array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
          array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.wsort wsort0 ⋆
          array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws10 ⋆ R) :=
  ms_sep_mark_eq ..

private theorem shrinkMem_pack_eq {hp conf : BitVec 64} {h : FullHdr}
    {lvl rsns trl tpos ws2 ar : List (BitVec 32)} {b : MinShrinkScratch} {R : Mem 64 → Prop} :
    (Eq ((minShrinkLoopHdr h conf b).At hp) ⋆ array (t := i32) h.tmp_lits b.tmp ⋆
      array (t := i8) h.mark b.mrk ⋆ array (t := i32) h.level lvl ⋆
      array (t := i32) h.reason rsns ⋆ array (t := i32) h.trail trl ⋆
      array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.shrink_stk b.sstk ⋆
      array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.wsort b.wsort ⋆
      array (t := i32) h.min_clr b.mclr ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 b.ws1 ⋆ R) =
      ShrinkMem hp h conf lvl rsns trl tpos ws2 ar b R :=
  ms_sep_shrink_eq ..

private theorem shrinkMem_ana_eq {hp conf : BitVec 64} {h : FullHdr}
    {lvl rsns trl tpos ws2 ar : List (BitVec 32)} {b : MinShrinkScratch} {R : Mem 64 → Prop} :
    ShrinkMem hp h conf lvl rsns trl tpos ws2 ar b R =
      AnaMem hp h conf b (AnaFrame h lvl rsns trl tpos ws2 ar b R) :=
  ms_sep_ana_eq ..

private theorem shrinkMem_mk2_eq {hp conf : BitVec 64} {h : FullHdr}
    {lvl rsns trl tpos ws2 ar : List (BitVec 32)} {b : MinShrinkScratch} {R : Mem 64 → Prop} :
    ShrinkMem hp h conf lvl rsns trl tpos ws2 ar b R =
      Mk2Mem hp h conf lvl rsns ws2 ar b
        (array (t := i32) h.trail trl ⋆ (array (t := i32) h.shrink_stk b.sstk ⋆
          (array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.work_stk1 b.ws1 ⋆ R))) :=
  ms_sep_shrink_mk2_eq ..

private theorem mark_has_tmp {hp conf : BitVec 64} {h : FullHdr} {b : MinShrinkScratch}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : MarkMem hp h conf b R m) :
    ∃ Rf, (array (t := i32) h.tmp_lits b.tmp ⋆ Rf) m :=
  ⟨_, ms_sep_assoc_r (ms_sep_comm hm)⟩

private theorem mk2_has_all {hp conf : BitVec 64} {h : FullHdr}
    {lvl rsns ws2 ar : List (BitVec 32)} {b : MinShrinkScratch} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : Mk2Mem hp h conf lvl rsns ws2 ar b R m) :
    (∃ Rf, (Eq ((minShrinkLoopHdr h conf b).At hp) ⋆ Rf) m) ∧
    (∃ Rf, (array (t := i32) h.tmp_lits b.tmp ⋆ Rf) m) ∧
    (∃ Rf, (array (t := i32) h.reason rsns ⋆ Rf) m) ∧
    (∃ Rf, (array (t := i32) h.level lvl ⋆ Rf) m) ∧
    (∃ Rf, (array (t := i32) h.work_stk2 ws2 ⋆ Rf) m) :=
  let h7 := (ms_has_split ⟨_, hm⟩).1
  let h6 := ms_has_split h7
  let h5 := (ms_has_split h6.1).1
  let h4 := (ms_has_split h5).1
  let h3 := ms_has_split h4
  let h2 := (ms_has_split h3.1).1
  let h1 := ms_has_split h2
  ⟨h1.1, ⟨_, ms_sep_assoc_r (ms_sep_comm hm)⟩, h1.2, h3.2, h6.2⟩

private theorem shrink_has_all {hp conf : BitVec 64} {h : FullHdr}
    {lvl rsns trl tpos ws2 ar : List (BitVec 32)} {b : MinShrinkScratch} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : ShrinkMem hp h conf lvl rsns trl tpos ws2 ar b R m) :
    (∃ Rf, (array (t := i32) h.tmp_lits b.tmp ⋆ Rf) m) ∧
    (∃ Rf, (array (t := i32) h.level lvl ⋆ Rf) m) ∧
    (∃ Rf, (array (t := i32) h.trail_pos tpos ⋆ Rf) m) :=
  let h10 := (ms_has_split ⟨_, hm⟩).1
  let h9 := (ms_has_split h10).1
  let h8 := (ms_has_split h9).1
  let h7 := (ms_has_split h8).1
  let h6 := (ms_has_split h7).1
  let h5 := (ms_has_split h6).1
  let h4 := (ms_has_split h5).1
  let h3 := ms_has_split h4
  let h2 := (ms_has_split h3.1).1
  ⟨(ms_has_split h2).2, h3.2, ⟨_, ms_sep_assoc_r (ms_sep_assoc_r (ms_sep_comm hm))⟩⟩

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem ms_ld_hdr {h : FullHdr} {hp : BitVec 64} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : ∃ R, (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  Exists.elim hm fun R hmR => head_wp_add rfl rfl (by
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hmR
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem ms_st_hdr {h h' : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {v0 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem ms_ld_ar_u64 {base idx : BitVec 64} {xs : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .load i32 (.var p.fst) k) m :=
  Exists.elim hm fun _ hmR => head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ms_addr_u64 base idx) hlt hmR hk

private theorem ms_st_ar_u64 {base idx : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {k : Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set idx.toNat v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.fst, ())) fun p =>
      .store (t := i32) v (.var p.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (ms_addr_u64 base idx) hlt hm hk

private theorem ms_ld_ar_u32 {base : BitVec 64} {xs : List (BitVec 32)} {idx : BitVec 32}
    {k : Val i32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : ∃ R, (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p0 =>
      .let_ (Op.mk (.mul i64) (.var p0.fst, .imm 4, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (.var base, .var p1.fst, ())) fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  Exists.elim hm fun _ hmR => head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| wp_load_array (t := i32) (by decide) (ms_addr_u32 base idx) hlt hmR hk

private theorem ms_ld_tmp_var_arr {pTmp pArr idx : BitVec 64} {tmp arr : List (BitVec 32)}
    {k : Val i32 → Expr Val Cont rs}
    (hi : idx.toNat < tmp.length) (hv : (tmp[idx.toNat]'hi).toNat / 2 < arr.length)
    (hmt : ∃ Rt, (array (t := i32) pTmp tmp ⋆ Rt) m)
    (hma : ∃ Ra, (array (t := i32) pArr arr ⋆ Ra) m)
    (hk : wp Γ Q X (k (arr[(tmp[idx.toNat]'hi).toNat / 2]'hv)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4, ())) fun o1 =>
      .let_ (Op.mk (.add i64) (.var pTmp, .var o1.fst, ())) fun a1 =>
      .load i32 (.var a1.fst) fun lit =>
      .let_ (Op.mk (.lshr i32) (.var lit, .imm 1, ())) fun v =>
      .let_ (Op.mk (.zext 32 64) (.var v.fst, ())) fun v64 =>
      .let_ (Op.mk (.mul i64) (.var v64.fst, .imm 4, ())) fun o2 =>
      .let_ (Op.mk (.add i64) (.var pArr, .var o2.fst, ())) fun a2 =>
      .load i32 (.var a2.fst) k) m :=
  ms_ld_ar_u64 hi hmt <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
    ms_ld_ar_u32 (bv32_shr1_toNat _ ▸ hv) hma (by
      have hidx : (tmp[idx.toNat]'hi >>> (1 : Nat)).toNat = (tmp[idx.toNat]'hi).toNat / 2 :=
        bv32_shr1_toNat _
      have heq : arr[(tmp[idx.toNat]'hi >>> (1 : Nat)).toNat]'(hidx ▸ hv) =
          arr[(tmp[idx.toNat]'hi).toNat / 2]'hv := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hidx]
      exact heq.symm ▸ hk)

private theorem ms_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ms_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ms_jnz_uge {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat < b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_le (of_decide_eq_false hf)))

private theorem ms_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ms_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ms_join0_st {α : Type _} {b : Tup Val [] → Expr Val Cont rs}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : α → Mem 64 → Prop)
    (hbody : ∀ st m', P st m' → wp Γ Q X (b ()) m')
    (hentry : ∀ (J : Cont []), (∀ st m', P st m' → J () m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun _ m' => ∃ st, P st m')
    (fun _ _ m' h => Exists.elim h fun st hp => hbody st m' hp)
    (fun J hJ => hentry J fun st m' hp => hJ () m' ⟨st, hp⟩)

private theorem ms_join0_pure {b : Tup Val [] → Expr Val Cont rs}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hbody : P → wp Γ Q X (b ()) m)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun _ m' => m' = m ∧ P) (fun _ _ _ h => h.1 ▸ hbody h.2)
    (fun J hJ => hentry J fun hp => hJ () m ⟨rfl, hp⟩)

private theorem ms_join1_pure {t : Ty} {b : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (P : Val t → Prop)
    (hbody : ∀ x, P x → wp Γ Q X (b (x, ())) m)
    (hentry : ∀ (J : Cont [t]), (∀ x, P x → J (x, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs m' => m' = m ∧ P xs.1) (fun _ xs _ h => h.1 ▸ hbody xs.1 h.2)
    (fun J hJ => hentry J fun x hp => hJ (x, ()) m ⟨rfl, hp⟩)

private theorem ms_while1_st {α : Type _} {t : Ty}
    {b : Tup Cont [[t]] → Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs}
    (μ : Val t → Nat) (Inv : Val t → α → Mem 64 → Prop)
    (hentry : ∀ (J : Cont [t]), (∀ x st m', Inv x st m' → J (x, ()) m') →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t]) (x : Val t) (st : α) (m' : Mem 64), Inv x st m' →
      (∀ x' st' m'', μ x' < μ x → Inv x' st' m'' → J (x', ()) m'') →
      wp Γ Q X (b (J, ()) (x, ())) m') :
    wp Γ Q X (.group (sig := [[t]]) (fun Js => .cons (b Js) .nil) entry) m :=
  wp_loop_group (fun n xs m' => ∃ st : α, μ xs.1 = n ∧ Inv xs.1 st m')
    (fun J _ xs m' ih h => Exists.elim h fun st hp => hbody J xs.1 st m' hp.2
      fun x' st' m'' hlt hi' => ih (μ x') (x', ()) m'' (hp.1 ▸ hlt) ⟨st', rfl, hi'⟩)
    (fun J hJ => hentry J fun x st m' hi => hJ (μ x) (x, ()) m' ⟨st, rfl, hi⟩)

private theorem ms_while2_pure {t1 t2 : Ty}
    {b : Tup Cont [[t1, t2]] → Tup Val [t1, t2] → Expr Val Cont rs}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs}
    (μ : Val t1 → Val t2 → Nat) (Inv : Val t1 → Val t2 → Prop)
    (hentry : ∀ (J : Cont [t1, t2]), (∀ x y, Inv x y → J (x, y, ()) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont [t1, t2]) (x : Val t1) (y : Val t2), Inv x y →
      (∀ x' y', μ x' y' < μ x y → Inv x' y' → J (x', y', ()) m) →
      wp Γ Q X (b (J, ()) (x, y, ())) m) :
    wp Γ Q X (.group (sig := [[t1, t2]]) (fun Js => .cons (b Js) .nil) entry) m :=
  wp_loop_group (fun n xs m' => m' = m ∧ μ xs.1 xs.2.1 = n ∧ Inv xs.1 xs.2.1)
    (fun J _ xs _ ih h => h.1 ▸ hbody J xs.1 xs.2.1 h.2.2
      fun x' y' hlt hi' => ih (μ x' y') (x', y', ()) m (h.2.1 ▸ hlt) ⟨rfl, rfl, hi'⟩)
    (fun J hJ => hentry J fun x y hi => hJ (μ x y) (x, y, ()) m ⟨rfl, rfl, hi⟩)

end HeadKit

/-! ## 3. Loop AST Builders -/

public noncomputable abbrev minShrinkMarkLoopExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (h pTmp tlen : V i64) (k : Expr V C rs) : Expr V C rs :=
  .group (sig := [[i64]]) (fun Ls => .cons (fun i =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var i.fst, .var tlen, ())) fun cmp =>
    .jnz (.var cmp.fst)
      (.let_ (Op.mk (.mul i64) (.var i.fst, .imm 4, ())) fun off =>
       .let_ (Op.mk (.add i64) (.var pTmp, .var off.fst, ())) fun addr =>
       .load i32 (.var addr.fst) fun ld =>
       .let_ (Op.mk (.lshr i32) (.var ld, .imm 1, ())) fun sh =>
       .let_ (Op.mk (.trunc 32 8) (.imm 2, ())) fun t2 =>
       .call "kissat_minimize_mark" (as := [i64, i32, i8]) (bs := [])
         (.var h, .var sh.fst, .var t2.fst, ()) fun _ =>
       .let_ (Op.mk (.add i64) (.var i.fst, .imm 1, ())) fun i1 =>
       .jump Ls.fst (.var i1.fst, ()))
      k) .nil) (fun Ls => .jump Ls.fst (.imm 0, ()))

public noncomputable abbrev minShrinkAnaPushExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (h pTmp cv beg : V i64) (Jout : C []) : Expr V C rs :=
  .let_ (Op.mk (.add i64) (.var h, .imm 848, ())) fun pWs1Addr =>
  .load i64 (.var pWs1Addr.fst) fun pWs1 =>
  .let_ (Op.mk (.mul i64) (.var beg, .imm 4, ())) fun boff =>
  .let_ (Op.mk (.add i64) (.var pTmp, .var boff.fst, ())) fun baddr =>
  .load i32 (.var baddr.fst) fun blit =>
  .let_ (Op.mk (.lshr i32) (.var blit, .imm 1, ())) fun uipv =>
  .group (sig := [[]]) (fun _Js => .cons (fun _ => .jump Jout ()) .nil) (fun Js =>
    .let_ (Op.mk (.zext 32 64) (.var uipv.fst, ())) fun uip64 =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var uip64.fst, .var cv, ())) fun hucv =>
    .jnz (.var hucv.fst)
      (.let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs1 =>
       .load i64 (.var prs1.fst) fun rsz1 =>
       .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var rsz1, .var cv, ())) fun hrc =>
       .jnz (.var hrc.fst)
         (.let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs2 =>
          .load i64 (.var prs2.fst) fun rsz2 =>
          .let_ (Op.mk (.mul i64) (.var rsz2, .imm 4, ())) fun roff =>
          .let_ (Op.mk (.add i64) (.var pWs1, .var roff.fst, ())) fun waddr =>
          .store (.var uipv.fst) (.var waddr.fst)
            (.let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs3 =>
             .load i64 (.var prs3.fst) fun rsz3 =>
             .let_ (Op.mk (.add i64) (.var rsz3, .imm 1, ())) fun rsz1p =>
             .let_ (Op.mk (.add i64) (.var h, .imm 1144, ())) fun prs4 =>
             .store (.var rsz1p.fst) (.var prs4.fst) (.jump Js.fst ())))
         (.jump Js.fst ()))
      (.jump Js.fst ()))

public noncomputable abbrev minShrinkMk2LoopExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (h pTmp pLvl cv beg end_b : V i64) (Jout : C []) : Expr V C rs :=
  .group (sig := [[]]) (fun _Jd => .cons (fun _ => .jump Jout ()) .nil) fun Jd =>
  .let_ (Op.mk (.add i64) (.var h, .imm 264, ())) fun pmd =>
  .load i64 (.var pmd.fst) fun md =>
  .let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var md, .imm 0, ())) fun cmd =>
  .jnz (.var cmd.fst)
    (.group (sig := [[i64]]) (fun Lm => .cons (fun mk2 =>
      .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var mk2.fst, .var end_b, ())) fun cmpm =>
      .jnz (.var cmpm.fst)
        (.let_ (Op.mk (.mul i64) (.var mk2.fst, .imm 4, ())) fun moff =>
         .let_ (Op.mk (.add i64) (.var pTmp, .var moff.fst, ())) fun maddr =>
         .load i32 (.var maddr.fst) fun mlit =>
         .let_ (Op.mk (.lshr i32) (.var mlit, .imm 1, ())) fun root_v =>
         .group (sig := [[]]) (fun _J => .cons (fun _ =>
           .let_ (Op.mk (.add i64) (.var mk2.fst, .imm 1, ())) fun mk21 =>
           .jump Lm.fst (.var mk21.fst, ())) .nil) fun Jn =>
         .let_ (Op.mk (.zext 32 64) (.var root_v.fst, ())) fun rv64_1 =>
         .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var rv64_1.fst, .var cv, ())) fun crv =>
         .jnz (.var crv.fst)
           (.let_ (Op.mk (.add i64) (.var h, .imm 88, ())) fun prsns =>
            .load i64 (.var prsns.fst) fun rsns_ptr =>
            .let_ (Op.mk (.zext 32 64) (.var root_v.fst, ())) fun rv64_2 =>
            .let_ (Op.mk (.mul i64) (.var rv64_2.fst, .imm 4, ())) fun roff =>
            .let_ (Op.mk (.add i64) (.var rsns_ptr, .var roff.fst, ())) fun raddr =>
            .load i32 (.var raddr.fst) fun rval =>
            .let_ (Op.mk (.cmp .ne i32 .bool rfl) (.var rval, .imm 4294967295, ())) fun crsn =>
            .jnz (.var crsn.fst)
              (.let_ (Op.mk (.zext 32 64) (.var root_v.fst, ())) fun rv64_3 =>
               .let_ (Op.mk (.mul i64) (.var rv64_3.fst, .imm 4, ())) fun loff =>
               .let_ (Op.mk (.add i64) (.var pLvl, .var loff.fst, ())) fun laddr =>
               .load i32 (.var laddr.fst) fun rlvl =>
               .group (sig := [[]]) (fun _J2 => .cons (fun _ => .jump Jn.fst ()) .nil) fun J2 =>
               .group (sig := [[]]) (fun _Jor => .cons (fun _ =>
                 .group (sig := [[]]) (fun _J3 => .cons (fun _ => .jump J2.fst ()) .nil) fun J3 =>
                 .call "kissat_minimize_literal" (as := [i64, i32, .bool, .bool]) (bs := [.bool])
                   (.var h, .var mlit, .imm false, .imm true, ()) fun okd =>
                 .jnz (.var okd.fst)
                   (.let_ (Op.mk (.mul i64) (.var mk2.fst, .imm 4, ())) fun soff =>
                    .let_ (Op.mk (.add i64) (.var pTmp, .var soff.fst, ())) fun saddr =>
                    .store (@Arg.imm V i32 (4294967295 : BitVec 32)) (.var saddr.fst)
                      (.jump J3.fst ()))
                   (.jump J3.fst ())) .nil) fun Jor =>
               .let_ (Op.mk (.zext 32 64) (.var rlvl, ())) fun rl64_1 =>
               .let_ (Op.mk (.add i64) (.var h, .imm 768, ())) fun pmv =>
               .load i64 (.var pmv.fst) fun mv_val =>
               .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                 (.var rl64_1.fst, .var mv_val, ())) fun cmv =>
               .jnz (.var cmv.fst)
                 (.jump Jor.fst ())
                 (.let_ (Op.mk (.zext 32 64) (.var rlvl, ())) fun rl64_2 =>
                  .let_ (Op.mk (.add i64) (.var h, .imm 160, ())) fun pcl =>
                  .load i64 (.var pcl.fst) fun cl_val =>
                  .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                    (.var rl64_2.fst, .var cl_val, ())) fun ccl =>
                  .jnz (.var ccl.fst)
                    (.jump Jor.fst ())
                    (.let_ (Op.mk (.add i64) (.var h, .imm 856, ())) fun pws2 =>
                     .load i64 (.var pws2.fst) fun ws2_ptr =>
                     .let_ (Op.mk (.zext 32 64) (.var rlvl, ())) fun rl64_3 =>
                     .let_ (Op.mk (.mul i64) (.var rl64_3.fst, .imm 4, ())) fun uoff =>
                     .let_ (Op.mk (.add i64) (.var ws2_ptr, .var uoff.fst, ())) fun uaddr =>
                     .load i32 (.var uaddr.fst) fun uval =>
                     .let_ (Op.mk (.cmp .ugt i32 .bool rfl)
                       (.var uval, .imm 1, ())) fun cu =>
                     .jnz (.var cu.fst) (.jump Jor.fst ()) (.jump J2.fst ()))))
              (.jump Jn.fst ()))
           (.jump Jn.fst ()))
        (.jump Jd.fst ())) .nil)
      (fun Lm => .jump Lm.fst (.var beg, ())))
    (.jump Jd.fst ())

public noncomputable abbrev minShrinkLoopExpr {V : Ty → Type} {C : List Ty → Type}
    {rs : List Ty}
    (h pTmp pLvl pTpos cv tlen : V i64) (k : Expr V C rs) : Expr V C rs :=
  let op64 (c : OpCode [i64, i64] [i64]) (a b : Arg V i64) := Op.mk c (a, b, ())
  .group (sig := [[i64]]) (fun Lbeg => .cons (fun beg =>
    .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var beg.fst, .var tlen, ())) fun cmpb =>
    .jnz (.var cmpb.fst)
      (.let_ (op64 (.mul i64) (.var beg.fst) (.imm 4)) fun bo1 =>
       .let_ (op64 (.add i64) (.var pTmp) (.var bo1.fst)) fun ba1 =>
       .load i32 (.var ba1.fst) fun blit1 =>
       .let_ (Op.mk (.lshr i32) (.var blit1, .imm 1, ())) fun bv1 =>
       .let_ (Op.mk (.zext 32 64) (.var bv1.fst, ())) fun bv1_64 =>
       .let_ (op64 (.mul i64) (.var bv1_64.fst) (.imm 4)) fun lo1 =>
       .let_ (op64 (.add i64) (.var pLvl) (.var lo1.fst)) fun la1 =>
       .load i32 (.var la1.fst) fun blvl =>
       .let_ (op64 (.mul i64) (.var beg.fst) (.imm 4)) fun bo2 =>
       .let_ (op64 (.add i64) (.var pTmp) (.var bo2.fst)) fun ba2 =>
       .load i32 (.var ba2.fst) fun blit2 =>
       .let_ (Op.mk (.lshr i32) (.var blit2, .imm 1, ())) fun bv2 =>
       .let_ (Op.mk (.zext 32 64) (.var bv2.fst, ())) fun bv2_64 =>
       .let_ (op64 (.mul i64) (.var bv2_64.fst) (.imm 4)) fun to1 =>
       .let_ (op64 (.add i64) (.var pTpos) (.var to1.fst)) fun ta1 =>
       .load i32 (.var ta1.fst) fun tpos0 =>
       .let_ (Op.mk (.zext 32 64) (.var tpos0, ())) fun max_tr0 =>
       .let_ (op64 (.add i64) (.var beg.fst) (.imm 1)) fun end_b0 =>
       .group (sig := [[i64, i64]]) (fun Lend => .cons (fun p30 =>
         .group (sig := [[]]) (fun _Jpost => .cons (fun _ =>
           .group (sig := [[]]) (fun _Jn => .cons (fun _ =>
             .jump Lbeg.fst (.var p30.snd.fst, ())) .nil) fun Jn =>
           .let_ (op64 (.sub i64) (.var p30.snd.fst) (.var beg.fst)) fun len_b =>
           .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var len_b.fst, .imm 2, ())) fun hge2 =>
           .jnz (.var hge2.fst)
             (.group (sig := [[]]) (fun _Jb => .cons (fun _ => .jump Jn.fst ()) .nil) fun Jb =>
              .call "kissat_shrink_block" (as := [i64, i64, i64, i32, i64])
                (bs := [.bool])
                (.var h, .var beg.fst, .var p30.snd.fst, .var blvl, .var p30.fst, ()) fun okb =>
              .jnz (.var okb.fst)
                (minShrinkAnaPushExpr h pTmp cv beg.fst Jb.fst)
                (minShrinkMk2LoopExpr h pTmp pLvl cv beg.fst p30.snd.fst Jb.fst))
             (.jump Jn.fst ())) .nil) fun Jp =>
         .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p30.snd.fst, .var tlen, ())) fun cmpe =>
         .jnz (.var cmpe.fst)
           (.let_ (op64 (.mul i64) (.var p30.snd.fst) (.imm 4)) fun eo1 =>
            .let_ (op64 (.add i64) (.var pTmp) (.var eo1.fst)) fun ea1 =>
            .load i32 (.var ea1.fst) fun elit1 =>
            .let_ (Op.mk (.lshr i32) (.var elit1, .imm 1, ())) fun ev1 =>
            .let_ (Op.mk (.zext 32 64) (.var ev1.fst, ())) fun ev1_64 =>
            .let_ (op64 (.mul i64) (.var ev1_64.fst) (.imm 4)) fun elo1 =>
            .let_ (op64 (.add i64) (.var pLvl) (.var elo1.fst)) fun ela1 =>
            .load i32 (.var ela1.fst) fun elvl =>
            .let_ (Op.mk (.cmp .eq i32 .bool rfl) (.var elvl, .var blvl, ())) fun heql =>
            .jnz (.var heql.fst)
              (.let_ (op64 (.mul i64) (.var p30.snd.fst) (.imm 4)) fun eo2 =>
               .let_ (op64 (.add i64) (.var pTmp) (.var eo2.fst)) fun ea2 =>
               .load i32 (.var ea2.fst) fun elit2 =>
               .let_ (Op.mk (.lshr i32) (.var elit2, .imm 1, ())) fun ev2 =>
               .let_ (Op.mk (.zext 32 64) (.var ev2.fst, ())) fun ev2_64 =>
               .let_ (op64 (.mul i64) (.var ev2_64.fst) (.imm 4)) fun eto1 =>
               .let_ (op64 (.add i64) (.var pTpos) (.var eto1.fst)) fun eta1 =>
               .load i32 (.var eta1.fst) fun etpos =>
               .let_ (Op.mk (.zext 32 64) (.var etpos, ())) fun tp =>
               .group (sig := [[i64]]) (fun _Jmx => .cons (fun mtr =>
                 .let_ (op64 (.add i64) (.var p30.snd.fst) (.imm 1)) fun e1 =>
                 .jump Lend.fst (.var mtr.fst, .var e1.fst, ())) .nil) fun Jm =>
               .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var tp.fst, .var p30.fst, ())) fun hgt =>
               .jnz (.var hgt.fst) (.jump Jm.fst (.var tp.fst, ()))
                 (.jump Jm.fst (.var p30.fst, ())))
              (.jump Jp.fst ()))
           (.jump Jp.fst ())) .nil)
         (fun Lend => .jump Lend.fst (.var max_tr0.fst, .var end_b0.fst, ())))
      k) .nil) (fun Lbeg => .jump Lbeg.fst (.imm 1, ()))

/-! ## 4. Initial Mark Loop, Push Helper & Fallback DFS Loop WPs -/

private def MarkLoopInv (h : FullHdr) (hp conf_bv : BitVec 64)
    (vals mrk0 : List (BitVec 8))
    (tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32))
    (orig_tlen : Nat) (R_mark : Mem 64 → Prop)
    (i_bv : BitVec 64) (bi : MinShrinkScratch) (m_i : Mem 64) : Prop :=
  (i_bv.toNat ≤ orig_tlen ∧ bi.tmp = tmp_s ∧ bi.sstk = sstk0 ∧ bi.wsort = wsort0) ∧
  (bi.ws1 = ws10 ∧ bi.ticks = h.search_ticks ∧ bi.resSz = h.res_sz ∧
    bi.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10) ∧
  (MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      bi.mcl.toNat bi.mcf vals bi.mrk bi.mclr trl lvl rsns ar
      ((tmp_s.take i_bv.toNat).map BitVec.toNat) ∧
    (∀ w < h.cur_vars.toNat, (bi.mrk[w]?.getD 0#8 &&& 8#8) = 0#8) ∧
    (∀ w, h.cur_vars.toNat ≤ w → bi.mrk[w]? = mrk0[w]?) ∧
    (∀ j < i_bv.toNat, (bi.mrk[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)) ∧
  MarkMem hp h conf_bv bi R_mark m_i

public theorem minShrink_mark_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    {conf_bv ot_bv : BitVec 64} {orig_tlen : Nat}
    {rs : List Ty} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Expr Val Cont rs}
    (hMm : Γ.Has "kissat_minimize_mark" kissatMinimizeMarkSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htmp_len : tmp_s.length = tmp0.length)
    (hot_bv : ot_bv.toNat = orig_tlen) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hlits : ∀ k < orig_tlen,
      (tmp_s[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp_s[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)
    (hno8 : ∀ w < h.cur_vars.toNat, (mrk0[w]?.getD 0#8 &&& 8#8) = 0#8)
    (hmin0 : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
      0 0#64 vals mrk0 mclr0 trl lvl rsns ar [])
    (hm : (Eq ((minShrinkLoopHdr h conf_bv
        ⟨tmp_s, mrk0, mclr0, sstk0, wsort0, ws10, 0#64, 0#64,
          h.search_ticks, h.res_sz⟩).At hp) ⋆
      array (t := i32) h.tmp_lits tmp_s ⋆ array (t := i8) h.mark mrk0 ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
      array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.wsort wsort0 ⋆
      array (t := i32) h.min_clr mclr0 ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 ws10 ⋆ R) m)
    (hk : ∀ (b1 : MinShrinkScratch) m1,
      b1.tmp = tmp_s → b1.sstk = sstk0 → b1.wsort = wsort0 → b1.ws1 = ws10 →
      b1.ticks = h.search_ticks → b1.resSz = h.res_sz →
      b1.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 →
      MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
        b1.mcl.toNat b1.mcf vals b1.mrk b1.mclr trl lvl rsns ar
        ((tmp_s.take orig_tlen).map BitVec.toNat) →
      (∀ w < h.cur_vars.toNat, (b1.mrk[w]?.getD 0#8 &&& 8#8) = 0#8) →
      (∀ w, h.cur_vars.toNat ≤ w → b1.mrk[w]? = mrk0[w]?) →
      (∀ j < orig_tlen, (b1.mrk[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#8 &&& 2#8) ≠ 0#8) →
      (Eq ((minShrinkLoopHdr h conf_bv b1).At hp) ⋆
       array (t := i32) h.tmp_lits b1.tmp ⋆ array (t := i8) h.mark b1.mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk b1.sstk ⋆ array (t := i32) h.wsort b1.wsort ⋆
       array (t := i32) h.min_clr b1.mclr ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.work_stk1 b1.ws1 ⋆ R) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (minShrinkMarkLoopExpr hp h.tmp_lits ot_bv k) m := by
  let b0 : MinShrinkScratch := ⟨tmp_s, mrk0, mclr0, sstk0, wsort0, ws10, 0#64, 0#64,
    h.search_ticks, h.res_sz⟩
  let R_mark : Mem 64 → Prop :=
    array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
    array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
    array (t := i32) h.shrink_stk sstk0 ⋆ array (t := i32) h.wsort wsort0 ⋆
    array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws10 ⋆ R
  have hm0 : MarkMem hp h conf_bv b0 R_mark m := markMem_pack_eq ▸ hm
  refine ms_while1_st (fun i_bv => orig_tlen - i_bv.toNat)
    (MarkLoopInv h hp conf_bv vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen R_mark)
    (fun _ hL => hL 0#64 b0 m ⟨⟨Nat.zero_le _, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, ⟨htmp_len, rfl, rfl, Nat.zero_le _, rfl, rfl, rfl⟩⟩,
      ⟨by dsimp only [b0]; rw [show (0#64).toNat = 0 from rfl, List.take_zero, List.map_nil]
          exact hmin0,
       hno8, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩, hm0⟩) ?_
  intro L i_bv bi m_i hinv_i hL
  have hi_le := hinv_i.1.1; have hbt := hinv_i.1.2.1; have hbs := hinv_i.1.2.2.1
  have hbw := hinv_i.1.2.2.2; have hbw1 := hinv_i.2.1.1; have hbtk := hinv_i.2.1.2.1
  have hbr := hinv_i.2.1.2.2.1; have hblen := hinv_i.2.1.2.2.2
  have hmin_i := hinv_i.2.2.1.1; have hno8_i := hinv_i.2.2.1.2.1
  have hab_i := hinv_i.2.2.1.2.2.1; have hdone_i := hinv_i.2.2.1.2.2.2
  have hm_i := hinv_i.2.2.2
  refine ms_jnz_ult (fun hlt => ?_) (fun hge => ?_)
  · have hi_lt : i_bv.toNat < orig_tlen := hot_bv ▸ hlt
    have hi_arr : i_bv.toNat < bi.tmp.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi_lt hot_le)
        (Nat.le_trans hbds.cv_le (hblen.tmp_len.symm ▸ htmp0_len))
    refine ms_ld_ar_u64 hi_arr (mark_has_tmp hm_i) <|
      head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_trunc_lit (by decide) rfl <|
      head_wp_call rfl <| hMm _ _ _ _ ⟨minShrinkLoopHdr h conf_bv bi, bi.mrk, bi.mclr,
        array (t := i32) h.tmp_lits bi.tmp ⋆ R_mark,
        Nat.lt_trans (Nat.lt_of_le_of_lt hbds.cv_le hbds.mv_lt) (by decide),
        Nat.le_trans hbds.cv_le (hblen.mrk_len.symm ▸ hbds.mrk_len),
        Nat.le_trans hbds.cv_le (hblen.mclr_len.symm ▸ hbds.mclr_len),
        hm_i, fun m_1 hm_1 => ?_⟩
    have hstep := minShrink_mark_step hbds htr hblen htmp0_len hot_le hi_lt
      (hbt.symm ▸ hlits) (hbt.symm ▸ hmin_i) hno8_i hab_i (hbt.symm ▸ hdone_i) (conf := conf_bv)
    let st := minDfsHdrUpd (h.set_conflicts conf_bv) bi.mcl bi.mcf bi.ticks
    let v := (bi.tmp[i_bv.toNat]'hi_arr >>> (1 : Nat)).toNat
    let h'_st := minMarkHdr st bi.mrk v 2#8
    let b' : MinShrinkScratch :=
      { bi with
        mrk := minMarkMrk st bi.mrk v 2#8
        mclr := minMarkMclr st bi.mrk bi.mclr v 2#8
        mcl := h'_st.min_clr_len
        mcf := h'_st.min_clr_full }
    have hm_1' : MarkMem hp h conf_bv b' R_mark m_1 := by
      rw [loopHdr_markHdr] at hm_1; exact hm_1
    have hi1 : (i_bv + 1#64).toNat = i_bv.toNat + 1 := bv64_add1_toNat_lt hlt
    exact head_wp_add rfl rfl <|
      hL (i_bv + 1#64) b' m_1 (hi1.symm ▸ ms_sub_succ_lt hi_lt)
        ⟨⟨hi1.symm ▸ Nat.succ_le_of_lt hi_lt, hbt, hbs, hbw⟩,
          ⟨hbw1, hbtk, hbr, ⟨hbt.symm ▸ htmp_len, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
            congrArg List.length hbs, congrArg List.length hbw, congrArg List.length hbw1⟩⟩,
          ⟨hi1.symm ▸ hbt ▸ hstep.2.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2.1,
            hi1.symm ▸ hbt ▸ hstep.2.2.2.2.2.2.2⟩, hm_1'⟩
  · have hi_eq : i_bv.toNat = orig_tlen := Nat.le_antisymm hi_le (hot_bv ▸ hge)
    have hm_out := markMem_pack_eq.symm ▸ hm_i
    rw [← hbs, ← hbw, ← hbw1] at hm_out
    exact hk bi m_i hbt hbs hbw hbw1 hbtk hbr hblen (hi_eq ▸ hmin_i) hno8_i hab_i (hi_eq ▸ hdone_i)
      hm_out

private theorem minShrink_ana_push_wp {Γ : Env} {h : FullHdr} {hp cv_bv beg_bv conf_bv : BitVec 64}
    {ws10 : List (BitVec 32)} {bs : MinShrinkScratch} {rs : List Ty}
    {R_ana : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {Jout : Cont []}
    (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat) (hws10_len : h.max_vars.toNat ≤ ws10.length)
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat) (hbeg_bd : beg_bv.toNat < bs.tmp.length)
    (hws1_len : bs.ws1.length = ws10.length) (hm : AnaMem hp h conf_bv bs R_ana m)
    (hJ : ∀ ws' resSz' m', ws'.length = ws10.length →
      AnaMem hp h conf_bv { bs with ws1 := ws', resSz := resSz' } R_ana m' → Jout () m') :
    wp Γ Q X (minShrinkAnaPushExpr hp h.tmp_lits cv_bv beg_bv Jout) m :=
  have hhdr : ∃ Rf, (Eq ((minShrinkLoopHdr h conf_bv bs).At hp) ⋆ Rf) m := ⟨_, hm⟩
  ms_ld_hdr (off := 848) (by decide) (FullHdr.slice_work_stk1 _) hhdr <|
  ms_ld_ar_u64 hbeg_bd ⟨_, ms_sep_rot2 hm⟩ <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
  ms_join0_st (α := List (BitVec 32) × BitVec 64)
    (fun p m' => p.1.length = ws10.length ∧
      AnaMem hp h conf_bv { bs with ws1 := p.1, resSz := p.2 } R_ana m')
    (fun p m' hp => hJ p.1 p.2 m' hp.1 hp.2)
    fun _ hJs => head_wp_zext rfl (by decide) <| ms_jnz_ult
      (fun _ => ms_ld_hdr (off := 1144) (by decide) (FullHdr.slice_res_sz _) hhdr <| ms_jnz_ult
        (fun hrc =>
          have hrs_bd : bs.resSz.toNat < bs.ws1.length :=
            Nat.lt_of_lt_of_le (hcv_bv ▸ hrc) (Nat.le_trans hcv (hws1_len.symm ▸ hws10_len))
          ms_ld_hdr (off := 1144) (by decide) (FullHdr.slice_res_sz _) hhdr <|
          ms_st_ar_u64 hrs_bd (ms_sep_rot3 hm) fun m1 hm1 =>
            have hm1' := ms_sep_unrot3 hm1
            ms_ld_hdr (off := 1144) (by decide) (FullHdr.slice_res_sz _) ⟨_, hm1'⟩ <|
            head_wp_add rfl rfl <|
            ms_st_hdr (off := 1144) (by decide) (FullHdr.slice_res_sz _)
              (FullHdr.set_res_sz_toBytes _ _) hm1' fun m2 hm2 =>
              hJs (bs.ws1.set bs.resSz.toNat (bs.tmp[beg_bv.toNat]'hbeg_bd >>> (1 : Nat)),
                bs.resSz + 1#64) m2 ⟨List.length_set.trans hws1_len, hm2⟩)
        (fun _ => hJs (bs.ws1, bs.resSz) m ⟨hws1_len, hm⟩))
      (fun _ => hJs (bs.ws1, bs.resSz) m ⟨hws1_len, hm⟩)

private def Mk2Inv (F_cur : List (List Nat)) (h : FullHdr) (hp conf_bv : BitVec 64)
    (vals mrk0 : List (BitVec 8))
    (tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl ws10 : List (BitVec 32))
    (orig_tlen : Nat) (blvl : BitVec 32) (beg end_b : Nat) (b : MinShrinkScratch)
    (R_mk2 : Mem 64 → Prop) (k : Nat) (bi : MinShrinkScratch) (m : Mem 64) : Prop :=
  bi.sstk = b.sstk ∧ bi.ws1 = b.ws1 ∧ bi.resSz = b.resSz ∧
  MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
    orig_tlen blvl beg end_b k bi ∧
  Mk2Mem hp h conf_bv lvl rsns ws2 ar bi R_mk2 m

private theorem minShrink_mk2_skip {F_cur : List (List Nat)} {h : FullHdr}
    {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen beg end_b mk2 : Nat} {blvl : BitVec 32} {bi : MinShrinkScratch}
    (hinv : MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b mk2 bi) (hmk_lt : mk2 < end_b)
    (hblk_lvl : ∀ j, beg ≤ j → j < end_b →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat) :
    MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg end_b (mk2 + 1) bi :=
  minDfs_step_false (ticks' := bi.ticks) hinv hmk_lt hblk_lvl rfl rfl
    hinv.len.mcl_le rfl (fun _ _ h => h) (fun _ _ => rfl) (fun _ _ => rfl) hinv.min_inv

private theorem minShrink_mk2_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {cv_bv beg_bv end_bv conf_bv : BitVec 64} {blvl : BitVec 32}
    {b : MinShrinkScratch}
    {rs : List Ty} {R_mk2 : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost} {Jout : Cont []}
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (hs_nosent : ∀ k < orig_tlen, tmp_s[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hblk_lvl : ∀ j, beg_bv.toNat ≤ j → j < end_bv.toNat →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hinv : MinDfsLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen blvl beg_bv.toNat end_bv.toNat beg_bv.toNat b)
    (hm : Mk2Mem hp h conf_bv lvl rsns ws2 ar b R_mk2 m)
    (hJ : ∀ (b' : MinShrinkScratch) m',
      Mk2Inv F_cur h hp conf_bv vals mrk0 tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl ws10
        orig_tlen blvl beg_bv.toNat end_bv.toNat b R_mk2 end_bv.toNat b' m' →
      Jout () m') :
    wp Γ Q X (minShrinkMk2LoopExpr hp h.tmp_lits h.level cv_bv beg_bv end_bv Jout) m := by
  let Inv := Mk2Inv F_cur h hp conf_bv vals mrk0 tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl
    ws10 orig_tlen blvl beg_bv.toNat end_bv.toNat b R_mk2
  refine ms_join0_st (Inv end_bv.toNat) hJ fun _ hJd =>
    ms_ld_hdr (off := 264) (by decide) (FullHdr.slice_min_depth _) (mk2_has_all hm).1 <| ms_jnz_ne
      (fun _ => ms_while1_st (fun mk2_bv => end_bv.toNat - mk2_bv.toNat)
        (fun mk2_bv bi m_i =>
          beg_bv.toNat ≤ mk2_bv.toNat ∧ mk2_bv.toNat ≤ end_bv.toNat ∧ Inv mk2_bv.toNat bi m_i)
        (fun _ hLm => hLm beg_bv b m ⟨le_refl _, hinv.mk_end, rfl, rfl, rfl, hinv, hm⟩)
        (fun _ mk2_bv bi m_i hi hLm =>
          have hbm := hi.1; have hme := hi.2.1; have hbs := hi.2.2.1
          have hbw1 := hi.2.2.2.1; have hbr := hi.2.2.2.2.1
          have hinv_i := hi.2.2.2.2.2.1; have hm_i := hi.2.2.2.2.2.2
          ms_jnz_ult (fun hmk_lt => ?_) (fun hmk_ge =>
            have hmeq : mk2_bv.toNat = end_bv.toNat := Nat.le_antisymm hme hmk_ge
            hJd bi m_i ⟨hbs, hbw1, hbr, hmeq ▸ hinv_i, hm_i⟩)))
      (fun _ => hJd b m ⟨rfl, rfl, rfl,
        ⟨hinv.beg_ge1, hinv.mk_end, le_refl _, hinv.end_le, hinv.len, hinv.tmp0_eq,
          fun j hj1 hj2 => hinv.tail_eq j (Nat.le_trans hinv.mk_end hj1) hj2,
          hinv.kept_lits, hinv.kept_lvls, hinv.kept_sorted, hinv.beg_bd,
          fun k hk1 hk2 _ => by
            rw [hinv.tail_eq k hk1 (Nat.lt_of_lt_of_le hk2 hinv.end_le)]
            exact hblk_lvl k hk1 hk2,
          hinv.nodup, hinv.min_inv, hinv.ent, hinv.no8, hinv.mrk_above⟩, hm⟩)
  have hmk_ot : mk2_bv.toNat < orig_tlen := Nat.lt_of_lt_of_le hmk_lt hinv_i.end_le
  have hmk_arr : mk2_bv.toNat < bi.tmp.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hmk_ot hot_le)
      (Nat.le_trans hbds.cv_le (hinv_i.len.tmp_len.symm ▸ htmp0_len))
  have hmk_ne : bi.tmp[mk2_bv.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    rw [hinv_i.tail_eq mk2_bv.toNat (le_refl _) hmk_ot]; exact hs_nosent mk2_bv.toNat hmk_ot
  have hkl := hinv_i.kept_lits mk2_bv.toNat hmk_ot hmk_ne
  have hlvl_bd := hinv_i.kept_lvls mk2_bv.toNat (Nat.le_trans hinv_i.beg_ge1 hbm) hmk_ot hmk_ne
  have hget := ms_getD_eq_getElem 0#32 hmk_arr
  rw [hget] at hkl hlvl_bd
  have hskip : Inv (mk2_bv.toNat + 1) bi m_i :=
    ⟨hbs, hbw1, hbr, minShrink_mk2_skip hinv_i hmk_lt hblk_lvl, hm_i⟩
  have hrv_lt : (bi.tmp[mk2_bv.toNat]'hmk_arr >>> (1 : Nat)).toNat < h.cur_vars.toNat := by
    rw [bv32_shr1_toNat]; exact ms_div2_lt hkl.1
  have hrv_rsn : (bi.tmp[mk2_bv.toNat]'hmk_arr >>> (1 : Nat)).toNat < rsns.length :=
    Nat.lt_of_lt_of_le hrv_lt (Nat.le_trans hbds.cv_le hbds.rsns_len)
  have hrv_lvl : (bi.tmp[mk2_bv.toNat]'hmk_arr >>> (1 : Nat)).toNat < lvl.length :=
    Nat.lt_of_lt_of_le hrv_lt (Nat.le_trans hbds.cv_le hbds.lvl_len)
  have hhas := mk2_has_all hm_i
  refine ms_ld_ar_u64 hmk_arr hhas.2.1 <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
    ms_join0_st (Inv (mk2_bv.toNat + 1))
      (fun b' m_n h' =>
        have hmk1 : (mk2_bv + 1#64).toNat = mk2_bv.toNat + 1 := bv64_add1_toNat_lt hmk_lt
        head_wp_add rfl rfl <| hLm (mk2_bv + 1#64) b' m_n (hmk1.symm ▸ ms_sub_succ_lt hmk_lt)
          ⟨hmk1.symm ▸ Nat.le_succ_of_le hbm, hmk1.symm ▸ Nat.succ_le_of_lt hmk_lt, hmk1.symm ▸ h'⟩)
      fun _ hJn => head_wp_zext rfl (by decide) <| ms_jnz_ult
        (fun _ => ms_ld_hdr (off := 88) (by decide) (FullHdr.slice_reason _) hhas.1 <|
          ms_ld_ar_u32 hrv_rsn hhas.2.2.1 <| ms_jnz_ne
            (fun _ => ms_ld_ar_u32 hrv_lvl hhas.2.2.2.1 <|
              ms_join0_st (Inv (mk2_bv.toNat + 1)) hJn fun _ hJ2 =>
              ms_join0_pure True (fun _ => ?_) fun _ hJor =>
                head_wp_zext rfl (by decide) <|
                ms_ld_hdr (off := 768) (by decide) (FullHdr.slice_max_vars _) hhas.1 <|
                ms_jnz_uge (fun _ => hJor trivial) fun hrl_mv =>
                  head_wp_zext rfl (by decide) <|
                  ms_ld_hdr (off := 160) (by decide) (FullHdr.slice_cur_level _) hhas.1 <|
                  ms_jnz_uge (fun _ => hJor trivial) fun _ =>
                    have hrl_ws2 :
                        (lvl[(bi.tmp[mk2_bv.toNat]'hmk_arr >>> (1 : Nat)).toNat]'hrv_lvl).toNat <
                          ws2.length :=
                      Nat.lt_of_lt_of_le (bv32_setWidth64_toNat _ ▸ hrl_mv) hbds.ws2_len
                    ms_ld_hdr (off := 856) (by decide) (FullHdr.slice_work_stk2 _) hhas.1 <|
                    ms_ld_ar_u32 hrl_ws2 hhas.2.2.2.2 <|
                    ms_jnz_ugt (fun _ => hJor trivial) (fun _ => hJ2 bi m_i hskip))
            (fun _ => hJn bi m_i hskip))
        (fun _ => hJn bi m_i hskip)
  refine ms_join0_st (Inv (mk2_bv.toNat + 1)) hJ2 fun _ hJ3 => head_wp_call rfl <| hDfs _ _ _ _
    ⟨F_cur, minShrinkLoopHdr h conf_bv bi, vals, bi.mrk, bi.mclr, lvl, rsns, ws2, bi.wsort, ar,
      trl, activeTmpLits bi.tmp orig_tlen, array (t := i32) h.tmp_lits bi.tmp ⋆ R_mk2,
      ⟨loopHdr_bounds hbds hinv_i.len conf_bv, loopHdr_trailInv htr conf_bv bi,
        hinv_i.min_inv, hkl.1, hkl.2.1, hlvl_bd.2, fun v hv _ => hinv_i.no8 v hv⟩,
      hlvl_bd.1, hm_i,
      fun ok_d mrk_d mclr_d wsort_d mcl_d mcf_d ticks_d m_d hpost_d hok_d hm_d => ?_⟩
  let bd : MinShrinkScratch :=
    { bi with
      mrk := mrk_d, mclr := mclr_d, wsort := wsort_d,
      mcl := mcl_d, mcf := mcf_d, ticks := ticks_d }
  have hm_d' : Mk2Mem hp h conf_bv lvl rsns ws2 ar bd R_mk2 m_d := by
    rw [loopHdr_dfs_compose] at hm_d; exact hm_d
  refine head_wp_jnz rfl (fun hok_t => ?_) (fun _ =>
    hJ3 bd m_d ⟨hbs, hbw1, hbr,
      minDfs_step_false hinv_i hmk_lt hblk_lvl hpost_d.mrk_len hpost_d.mclr_len hpost_d.mcl_le
        hpost_d.wsort_len hpost_d.bit2_mono hpost_d.bit8_pres hpost_d.mrk_hi_pres hpost_d.min_inv,
      hm_d'⟩)
  have hroot_min : ∀ keep',
      (∀ l ∈ activeTmpLits bi.tmp orig_tlen,
        l = (bi.tmp[mk2_bv.toNat]?.getD 0#32).toNat ∨ l ∈ keep') →
      MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
        mcl_d.toNat mcf_d vals mrk_d mclr_d trl lvl rsns ar keep' := fun keep' hsub =>
    (hok_d hok_t).1 keep' fun l hl => (hsub l hl).elim (fun h => Or.inl (hget ▸ h)) Or.inr
  exact ms_st_ar_u64 hmk_arr (ms_sep_assoc_r (ms_sep_comm hm_d')) fun m_s hm_s =>
    hJ3 { bd with tmp := bi.tmp.set mk2_bv.toNat 0xFFFFFFFF#32 } m_s
      ⟨hbs, hbw1, hbr, minDfs_step_true htmp0_len hbds.cv_le hot_le htr hinv_i hmk_lt
        hpost_d.mrk_len hpost_d.mclr_len hpost_d.mcl_le hpost_d.wsort_len
        hpost_d.bit2_mono hpost_d.bit8_pres hpost_d.mrk_hi_pres hroot_min,
        ms_sep_comm (ms_sep_assoc_l hm_s)⟩

/-! ## 5. Main Level-Block Grouping & Shrinking Loop WP -/

private theorem minShrink_block_step_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {cv_bv beg_bv end_b max_tr conf_bv : BitVec 64} {blvl : BitVec 32}
    {bb : MinShrinkScratch}
    {rs : List Ty} {R : Mem 64 → Prop} {m_e : Mem 64} {Q : Post rs} {X : XPost} {Lbeg : Cont [i64]}
    (hSB : Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec)
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hsstk0_len : h.max_vars.toNat ≤ sstk0.length)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length)
    (htpos0_len : h.max_vars.toNat ≤ tpos.length)
    (hws10_len : h.max_vars.toNat ≤ ws10.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htpos_inv : ∀ i < h.trail_end.toNat,
      (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i)
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat)
    (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hs0_lvl : (lvl[(tmp_s[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hs_lits : ∀ k < orig_tlen,
      (tmp_s[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp_s[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      tmp_s[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hs_lvls : ∀ k, 1 ≤ k → k < orig_tlen →
      0 < (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hs_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
      (lvl[(tmp_s[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hinv_b : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen beg_bv.toNat bb)
    (hb_ge1 : 1 ≤ beg_bv.toNat) (hbeg_lt : beg_bv.toNat < orig_tlen)
    (hbe_lt : beg_bv.toNat < end_b.toNat) (he_le : end_b.toNat ≤ orig_tlen)
    (hblvl_eq : (lvl[(tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblk_lvl : ∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat)
    (hblk_tr : ∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
      (tpos[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ max_tr.toNat)
    (hend_strict : end_b.toNat < orig_tlen →
      blvl.toNat < (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hm_e : ShrinkMem hp h conf_bv lvl rsns trl tpos ws2 ar bb R m_e)
    (hLbeg : ∀ (end_bv : BitVec 64) (bb' : MinShrinkScratch) m',
      orig_tlen - end_bv.toNat < orig_tlen - beg_bv.toNat →
      1 ≤ end_bv.toNat ∧ end_bv.toNat ≤ orig_tlen ∧
      MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
        orig_tlen end_bv.toNat bb' ∧
      ShrinkMem hp h conf_bv lvl rsns trl tpos ws2 ar bb' R m' →
      Lbeg (end_bv, ()) m') :
    wp Γ Q X
      (.group (sig := [[]]) (fun _Jn => .cons (fun _ =>
          .jump Lbeg (.var end_b, ())) .nil) fun Jn =>
        .let_ (Op.mk (.sub i64) (.var end_b, .var beg_bv, ())) fun len_b =>
        .let_ (Op.mk (.cmp .uge i64 .bool rfl) (.var len_b.fst, .imm 2, ())) fun hge2 =>
        .jnz (.var hge2.fst)
          (.group (sig := [[]]) (fun _Jb => .cons (fun _ => .jump Jn.fst ()) .nil) fun Jb =>
           .call "kissat_shrink_block" (as := [i64, i64, i64, i32, i64])
             (bs := [.bool])
             (.var hp, .var beg_bv, .var end_b, .var blvl, .var max_tr, ()) fun okb =>
           .jnz (.var okb.fst)
             (minShrinkAnaPushExpr hp h.tmp_lits cv_bv beg_bv Jb.fst)
             (minShrinkMk2LoopExpr hp h.tmp_lits h.level cv_bv beg_bv end_b Jb.fst))
          (.jump Jn.fst ())) m_e := by
  let Post (b' : MinShrinkScratch) (m' : Mem 64) : Prop :=
    MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
      orig_tlen end_b.toNat b' ∧ ShrinkMem hp h conf_bv lvl rsns trl tpos ws2 ar b' R m'
  refine ms_join0_st Post
    (fun b' m_n hp =>
      hLbeg end_b b' m_n (ms_sub_lt_sub hbe_lt he_le)
        ⟨Nat.le_trans hb_ge1 (Nat.le_of_lt hbe_lt), he_le, hp.1, hp.2⟩)
    fun _ hJn => head_wp_sub rfl rfl <| ms_jnz_uge (fun _ => ?_)
      (fun _ => hJn bb m_e ⟨minShrink_block_no_shrink hinv_b hbe_lt he_le hs0_lvl hs_lvls
        hs_sorted hblk_lvl hend_strict, hm_e⟩)
  refine ms_join0_st Post hJn fun _ hJb =>
    head_wp_call rfl <| hSB _ _ _ _
      ⟨F_cur, minShrinkLoopHdr h conf_bv bb, orig_tlen, vals, bb.mrk, bb.tmp, bb.mclr, lvl, rsns,
        bb.sstk, ws2, bb.wsort, ar, trl, tpos,
        array (t := i32) h.trail_pos tpos ⋆ array (t := i32) h.work_stk1 bb.ws1 ⋆ R,
        ⟨loopHdr_bounds hbds hinv_b.len conf_bv,
          hinv_b.len.sstk_len.symm ▸ hsstk0_len, hinv_b.len.tmp_len.symm ▸ htmp0_len, htpos0_len,
          loopHdr_trailInv htr conf_bv bb, htpos_inv, hinv_b.min_inv, hinv_b.no8,
          hb_ge1, hbe_lt, he_le, hot_le, hblvl_eq ▸ hs_lvls beg_bv.toNat hb_ge1 hbeg_lt,
          fun j hj1 hj2 =>
            have hj_ot := Nat.lt_of_lt_of_le hj2 he_le
            have heq := hinv_b.tail_eq j hj1 hj_ot
            have hls := hs_lits j hj_ot
            ⟨heq.symm ▸ hls.1, heq.symm ▸ hls.2.1, heq.symm ▸ hblk_lvl j hj1 hj2,
              heq.symm ▸ hblk_tr j hj1 hj2⟩,
          hinv_b.kept_lits⟩,
        hm_e,
        fun ok_s mrk' tmp' mclr' sstk' wsort' mcl' mcf' ticks' m_s hpost_s hm_s => ?_⟩
  let bs : MinShrinkScratch :=
    { bb with
      tmp := tmp', mrk := mrk', mclr := mclr', sstk := sstk',
      wsort := wsort', mcl := mcl', mcf := mcf', ticks := ticks' }
  have hbs_len : bs.LengthsOk h tmp0 mrk0 mclr0 sstk0 wsort0 ws10 :=
    ⟨hpost_s.tmp_len.trans hinv_b.len.tmp_len, hpost_s.mrk_len.trans hinv_b.len.mrk_len,
      hpost_s.mclr_len.trans hinv_b.len.mclr_len, hpost_s.mcl_le,
      hpost_s.sstk_len.trans hinv_b.len.sstk_len, hpost_s.wsort_len.trans hinv_b.len.wsort_len,
      hinv_b.len.ws1_len⟩
  have hm_s' : ShrinkMem hp h conf_bv lvl rsns trl tpos ws2 ar bs R m_s := by
    rw [loopHdr_dfs_compose] at hm_s; exact hm_s
  refine head_wp_jnz rfl (fun _ => ?_) (fun hok_f => ?_)
  · have hbeg_bd : beg_bv.toNat < bs.tmp.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hbeg_lt hot_le)
        (Nat.le_trans hbds.cv_le (hbs_len.tmp_len.symm ▸ htmp0_len))
    exact minShrink_ana_push_wp hbds.cv_le hws10_len hcv_bv hbeg_bd hbs_len.ws1_len
      (shrinkMem_ana_eq ▸ hm_s') fun ws' resSz' m_j hwl' hm_j =>
      hJb { bs with ws1 := ws', resSz := resSz' } m_j
        ⟨minShrink_block_step hinv_b hbe_lt he_le hs0_lvl hs_lvls hs_sorted hblk_lvl hend_strict
          { hbs_len with ws1_len := hwl' } hpost_s.min_inv hpost_s.mrk_hi_pres hpost_s.no_bit8
          hpost_s.outside_tmp_eq hpost_s.blk_lvl_ok hpost_s.nodup_pres hpost_s.entails_pres
          hpost_s.keep_ok,
        shrinkMem_ana_eq.symm ▸ hm_j⟩
  · have htmp_eq : bs.tmp = bb.tmp := hpost_s.false_tmp_eq hok_f
    have hinv_b' : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
        ws10 orig_tlen beg_bv.toNat bs :=
      ⟨hinv_b.beg_ge1, hinv_b.beg_le, hbs_len, htmp_eq.symm ▸ hinv_b.tmp0_eq,
        fun j hj1 hj2 => htmp_eq.symm ▸ hinv_b.tail_eq j hj1 hj2, hpost_s.keep_ok,
        fun k hk1 hk2 hne => htmp_eq.symm ▸ hinv_b.kept_lvls k hk1 hk2 (htmp_eq ▸ hne),
        fun i j hi hij hj hni hnj =>
          htmp_eq.symm ▸ hinv_b.kept_sorted i j hi hij hj (htmp_eq ▸ hni) (htmp_eq ▸ hnj),
        fun hlt k hk1 hk2 hne => htmp_eq.symm ▸ hinv_b.beg_bd hlt k hk1 hk2 (htmp_eq ▸ hne),
        htmp_eq.symm ▸ hinv_b.nodup, hpost_s.min_inv, htmp_eq.symm ▸ hinv_b.ent,
        hpost_s.no_bit8, fun w hw => (hpost_s.mrk_hi_pres w hw).trans (hinv_b.mrk_above w hw)⟩
    exact minShrink_mk2_loop_wp hDfs hbds htmp0_len hot_le htr
      (fun k hk => (hs_lits k hk).2.2) hblk_lvl (minDfs_init hinv_b' hbe_lt he_le hblk_lvl)
      (shrinkMem_mk2_eq ▸ hm_s') fun b' m_d hd =>
      hJb b' m_d ⟨minDfs_to_loop hd.2.2.2.1 hend_strict, by
        have hm_d := hd.2.2.2.2
        rw [← hd.1, ← hd.2.1] at hm_d
        exact shrinkMem_mk2_eq.symm ▸ hm_d⟩

public theorem minShrink_loop_wp {Γ : Env} {F_cur : List (List Nat)} {h : FullHdr}
    {hp : Val i64} {vals mrk0 : List (BitVec 8)}
    {tmp0 tmp_s mclr0 lvl rsns ws2 sstk0 wsort0 ar trl tpos ws10 : List (BitVec 32)}
    {orig_tlen : Nat} {cv_bv ot_bv conf_bv : BitVec 64}
    {b1 : MinShrinkScratch} {rs : List Ty} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hSB : Γ.Has "kissat_shrink_block" kissatShrinkBlockSpec)
    (hDfs : Γ.Has "kissat_minimize_literal" kissatMinimizeLiteralSpec)
    (hbds : MinBaseBounds h mrk0 mclr0 lvl rsns ws2 wsort0 ar trl vals)
    (hsstk0_len : h.max_vars.toNat ≤ sstk0.length)
    (htmp0_len : h.max_vars.toNat ≤ tmp0.length) (htpos0_len : h.max_vars.toNat ≤ tpos.length)
    (hws10_len : h.max_vars.toNat ≤ ws10.length)
    (htr : MinTrailInv F_cur h vals lvl rsns trl ar)
    (htpos_inv : ∀ i < h.trail_end.toNat,
      (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i)
    (hcv_bv : cv_bv.toNat = h.cur_vars.toNat) (hot_bv : ot_bv.toNat = orig_tlen)
    (hot_pos : 1 ≤ orig_tlen) (hot_le : orig_tlen ≤ h.cur_vars.toNat)
    (hs0_lvl : (lvl[(tmp_s[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hs_lits : ∀ k < orig_tlen,
      (tmp_s[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
      vals[(tmp_s[k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 ∧
      tmp_s[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hs_lvls : ∀ k, 1 ≤ k → k < orig_tlen →
      0 < (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
      (lvl[(tmp_s[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (hs_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < orig_tlen →
      (lvl[(tmp_s[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
      (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hinv1 : MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
      ws10 orig_tlen 1 b1)
    (hm : (Eq ((minShrinkLoopHdr h conf_bv b1).At hp) ⋆
      array (t := i32) h.tmp_lits b1.tmp ⋆ array (t := i8) h.mark b1.mrk ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
      array (t := i32) h.shrink_stk b1.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.wsort b1.wsort ⋆
      array (t := i32) h.min_clr b1.mclr ⋆ array (t := i32) h.arena ar ⋆
      array (t := i32) h.work_stk1 b1.ws1 ⋆ R) m)
    (hk : ∀ (bf : MinShrinkScratch) m_f,
      MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl
        ws10 orig_tlen orig_tlen bf →
      (Eq ((minShrinkLoopHdr h conf_bv bf).At hp) ⋆
       array (t := i32) h.tmp_lits bf.tmp ⋆ array (t := i8) h.mark bf.mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk bf.sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.wsort bf.wsort ⋆
       array (t := i32) h.min_clr bf.mclr ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.work_stk1 bf.ws1 ⋆ R) m_f →
      wp Γ Q X k m_f) :
    wp Γ Q X (minShrinkLoopExpr hp h.tmp_lits h.level h.trail_pos cv_bv ot_bv k) m := by
  refine ms_while1_st (fun beg_bv => orig_tlen - beg_bv.toNat)
    (fun beg_bv bb m_b =>
      1 ≤ beg_bv.toNat ∧ beg_bv.toNat ≤ orig_tlen ∧
      MinShrinkLoopInv F_cur h vals mrk0 tmp0 tmp_s mclr0 lvl rsns sstk0 wsort0 ar trl ws10
        orig_tlen beg_bv.toNat bb ∧
      ShrinkMem hp h conf_bv lvl rsns trl tpos ws2 ar bb R m_b)
    (fun _ hLbeg => hLbeg 1#64 b1 m ⟨le_refl _, hot_pos, hinv1, shrinkMem_pack_eq ▸ hm⟩) ?_
  intro Lbeg beg_bv bb m_b hb hLbeg
  have hb_ge1 := hb.1; have hb_le := hb.2.1; have hinv_b := hb.2.2.1; have hm_b := hb.2.2.2
  refine ms_jnz_ult (fun hbeg_ot => ?_) (fun hbeg_ge =>
    have hbeq : beg_bv.toNat = orig_tlen := Nat.le_antisymm hb_le (hot_bv ▸ hbeg_ge)
    hk bb m_b (hbeq ▸ hinv_b) (shrinkMem_pack_eq.symm ▸ hm_b))
  have hbeg_lt : beg_bv.toNat < orig_tlen := hot_bv ▸ hbeg_ot
  have hbeg_arr : beg_bv.toNat < bb.tmp.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hbeg_lt hot_le)
      (Nat.le_trans hbds.cv_le (hinv_b.len.tmp_len.symm ▸ htmp0_len))
  have hbeg_var : (bb.tmp[beg_bv.toNat]'hbeg_arr).toNat / 2 =
      (tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2 :=
    ms_tmp_var_eq hbeg_arr (hinv_b.tail_eq beg_bv.toNat (le_refl _) hbeg_lt)
  have hbv_cv : (bb.tmp[beg_bv.toNat]'hbeg_arr).toNat / 2 < h.cur_vars.toNat :=
    hbeg_var.symm ▸ ms_div2_lt (hs_lits beg_bv.toNat hbeg_lt).1
  have hlvl_bd : (bb.tmp[beg_bv.toNat]'hbeg_arr).toNat / 2 < lvl.length :=
    Nat.lt_of_lt_of_le hbv_cv (Nat.le_trans hbds.cv_le hbds.lvl_len)
  have htp_bd : (bb.tmp[beg_bv.toNat]'hbeg_arr).toNat / 2 < tpos.length :=
    Nat.lt_of_lt_of_le hbv_cv (Nat.le_trans hbds.cv_le htpos0_len)
  let blvl := lvl[(bb.tmp[beg_bv.toNat]'hbeg_arr).toNat / 2]'hlvl_bd
  let tpos0 := tpos[(bb.tmp[beg_bv.toNat]'hbeg_arr).toNat / 2]'htp_bd
  have hblvl_eq : (lvl[(tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      blvl.toNat := ms_get_div2_toNat hbeg_var.symm hlvl_bd
  have htpos0_eq : (tpos[(tmp_s[beg_bv.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (tpos0.setWidth 64).toNat := by
    rw [bv32_setWidth64_toNat]; exact ms_get_div2_toNat hbeg_var.symm htp_bd
  have hhas := shrink_has_all hm_b
  refine ms_ld_tmp_var_arr hbeg_arr hlvl_bd hhas.1 hhas.2.1 <|
    ms_ld_tmp_var_arr hbeg_arr htp_bd hhas.1 hhas.2.2 <|
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    ms_while2_pure (fun _ end_b => orig_tlen - end_b.toNat)
      (fun max_tr end_b =>
        beg_bv.toNat < end_b.toNat ∧ end_b.toNat ≤ orig_tlen ∧
        (∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
          (lvl[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat) ∧
        (∀ j, beg_bv.toNat ≤ j → j < end_b.toNat →
          (tpos[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ max_tr.toNat))
      (fun _ hLend =>
        have hb1 : (beg_bv + 1#64).toNat = beg_bv.toNat + 1 := bv64_add1_toNat_lt hbeg_ot
        hLend (tpos0.setWidth 64) (beg_bv + 1#64)
          ⟨hb1.symm ▸ Nat.lt_succ_self _, hb1.symm ▸ Nat.succ_le_of_lt hbeg_lt,
            fun j hj1 hj2 => ms_eq_of_le_of_lt_succ hj1 (hb1 ▸ hj2) ▸ hblvl_eq,
            fun j hj1 hj2 =>
              ms_eq_of_le_of_lt_succ hj1 (hb1 ▸ hj2) ▸ htpos0_eq.symm ▸ le_refl _⟩) ?_
  intro _ max_tr end_b he hLend
  have hbe_lt := he.1; have he_le := he.2.1; have hblk_lvl := he.2.2.1; have hblk_tr := he.2.2.2
  refine ms_join0_pure
    (end_b.toNat < orig_tlen →
      blvl.toNat < (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (fun hend_strict =>
      minShrink_block_step_wp hSB hDfs hbds hsstk0_len htmp0_len htpos0_len hws10_len htr htpos_inv
        hcv_bv hot_le hs0_lvl hs_lits hs_lvls hs_sorted hinv_b hb_ge1 hbeg_lt hbe_lt he_le hblvl_eq
        hblk_lvl hblk_tr hend_strict hm_b hLbeg)
    fun _ hJp => ms_jnz_ult (fun he_ot => ?_)
      (fun he_ge => hJp fun hlt => absurd hlt (Nat.not_lt.mpr (hot_bv ▸ he_ge)))
  have he_lt : end_b.toNat < orig_tlen := hot_bv ▸ he_ot
  have he_arr : end_b.toNat < bb.tmp.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le he_lt hot_le)
      (Nat.le_trans hbds.cv_le (hinv_b.len.tmp_len.symm ▸ htmp0_len))
  have he_var : (bb.tmp[end_b.toNat]'he_arr).toNat / 2 =
      (tmp_s[end_b.toNat]?.getD 0#32).toNat / 2 :=
    ms_tmp_var_eq he_arr (hinv_b.tail_eq end_b.toNat (Nat.le_of_lt hbe_lt) he_lt)
  have he_cv : (bb.tmp[end_b.toNat]'he_arr).toNat / 2 < h.cur_vars.toNat :=
    he_var.symm ▸ ms_div2_lt (hs_lits end_b.toNat he_lt).1
  have helvl_bd : (bb.tmp[end_b.toNat]'he_arr).toNat / 2 < lvl.length :=
    Nat.lt_of_lt_of_le he_cv (Nat.le_trans hbds.cv_le hbds.lvl_len)
  have hetp_bd : (bb.tmp[end_b.toNat]'he_arr).toNat / 2 < tpos.length :=
    Nat.lt_of_lt_of_le he_cv (Nat.le_trans hbds.cv_le htpos0_len)
  refine ms_ld_tmp_var_arr he_arr helvl_bd hhas.1 hhas.2.1 <| ms_jnz_eq (fun heq => ?_)
    (fun hne => hJp fun _ =>
      have hl_ne : (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠
          blvl.toNat := fun he =>
        hne (BitVec.eq_of_toNat_eq ((ms_get_div2_toNat he_var.symm helvl_bd).symm.trans he))
      Nat.lt_of_le_of_ne
        (hblvl_eq ▸ hs_sorted beg_bv.toNat end_b.toNat hb_ge1 (Nat.le_of_lt hbe_lt) he_lt)
        (Ne.symm hl_ne))
  have hl_eq : (lvl[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat :=
    (ms_get_div2_toNat he_var.symm helvl_bd).trans (congrArg BitVec.toNat heq)
  let tp32 := tpos[(bb.tmp[end_b.toNat]'he_arr).toNat / 2]'hetp_bd
  have htp_eq : (tpos[(tmp_s[end_b.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (tp32.setWidth 64).toNat := by
    rw [bv32_setWidth64_toNat]; exact ms_get_div2_toNat he_var.symm hetp_bd
  refine ms_ld_tmp_var_arr he_arr hetp_bd hhas.1 hhas.2.2 <| head_wp_zext rfl (by decide) <|
    ms_join1_pure
      (fun mtr => ∀ j, beg_bv.toNat ≤ j → j < end_b.toNat + 1 →
        (tpos[(tmp_s[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ mtr.toNat)
      (fun mtr htr' =>
        have he1 : (end_b + 1#64).toNat = end_b.toNat + 1 := bv64_add1_toNat_lt he_ot
        head_wp_add rfl rfl <| hLend mtr (end_b + 1#64) (he1.symm ▸ ms_sub_succ_lt he_lt)
          ⟨he1.symm ▸ Nat.lt_succ_of_lt hbe_lt, he1.symm ▸ Nat.succ_le_of_lt he_lt,
            fun j hj1 hj2 => by
              by_cases hje : j = end_b.toNat
              · exact hje ▸ hl_eq
              · exact hblk_lvl j hj1 (ms_lt_of_lt_succ_ne (he1 ▸ hj2) hje),
            he1.symm ▸ htr'⟩)
      fun _ hJm => ms_jnz_ugt
        (fun hgt => hJm (tp32.setWidth 64) fun j hj1 hj2 => by
          by_cases hje : j = end_b.toNat
          · exact hje ▸ htp_eq.symm ▸ le_refl _
          · exact Nat.le_trans (hblk_tr j hj1 (ms_lt_of_lt_succ_ne hj2 hje)) (Nat.le_of_lt hgt))
        (fun hle => hJm max_tr fun j hj1 hj2 => by
          by_cases hje : j = end_b.toNat
          · exact hje ▸ htp_eq.symm ▸ hle
          · exact hblk_tr j hj1 (ms_lt_of_lt_succ_ne hj2 hje))

end LeanQbe.T.Examples.Kissat.Proofs.Minimize
