/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_less
public import LeanQbe.T.Examples.Kissat.Spec.Transitive.kissat_transitive_sort_candidates
public import LeanQbe.T.Examples.Kissat.Src.Transitive
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Transitive.SortHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_transitive_sort_candidates`
(`Proofs.Transitive.kissat_transitive_sort_candidates`)

Verifies `Src.Transitive.kissat_transitive_sort_candidates_body` against
`Spec.Transitive.transitiveSortCandidatesSpec` (median-of-3 quicksort with explicit `work_stk2`
stack + guarded insertion sort keyed by `kissat_transitive_less`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Src.Transitive
open LeanQbe.T.Examples.Kissat.Proofs.Lib.BvIndex
open LeanQbe.T.Examples.Kissat.Proofs.Lib.RadixSortLemmas

private abbrev SortMem5 (hp : BitVec 64) (h : FullHdr) (ws1 ws2 fl : List (BitVec 32))
    (sc : List (BitVec 64)) (qs : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
    array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆ array (t := i32) h.q_stamp qs ⋆ R

section MemFocus
variable {hp : BitVec 64} {h : FullHdr} {ws1 ws2 fl qs : List (BitVec 32)}
  {sc : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}

private theorem sm_ws1 (hm : SortMem5 hp h ws1 ws2 fl sc qs R m) :
    (array (t := i32) h.work_stk1 ws1 ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆ array (t := i32) h.q_stamp qs ⋆ R)) m := by
  dsimp only [SortMem5] at hm; framecalc using hm

private theorem sm_of_ws1 (hm : (array (t := i32) h.work_stk1 ws1 ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
    array (t := i32) h.q_stamp qs ⋆ R)) m) : SortMem5 hp h ws1 ws2 fl sc qs R m := by
  dsimp only [SortMem5]; framecalc using hm

private theorem sm_ws2 (hm : SortMem5 hp h ws1 ws2 fl sc qs R m) :
    (array (t := i32) h.work_stk2 ws2 ⋆ (Eq (h.At hp) ⋆ array (t := i32) h.work_stk1 ws1 ⋆
      array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆ array (t := i32) h.q_stamp qs ⋆ R)) m := by
  dsimp only [SortMem5] at hm; framecalc using hm

private theorem sm_of_ws2 (hm : (array (t := i32) h.work_stk2 ws2 ⋆ (Eq (h.At hp) ⋆
    array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
    array (t := i32) h.q_stamp qs ⋆ R)) m) : SortMem5 hp h ws1 ws2 fl sc qs R m := by
  dsimp only [SortMem5]; framecalc using hm

private theorem sm_less (hm : SortMem5 hp h ws1 ws2 fl sc qs R m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.flags fl ⋆ array64 h.score sc ⋆
      array (t := i32) h.q_stamp qs ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆ R)) m := by
  dsimp only [SortMem5] at hm; framecalc using hm

end MemFocus

private theorem qs_less_jnz {Γ : Env} {Q : Post []} {X : XPost}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {hp : BitVec 64} {h : FullHdr} {ws cur2 fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {a b : BitVec 32} {e₁ e₂ : Expr Val Cont []}
    (hok : TransLessOk fl sc qs a b) (hm : SortMem5 hp h ws cur2 fl sc qs R m)
    (ht : transLessBool h fl sc qs a b = true → wp Γ Q X e₁ m)
    (hf : transLessBool h fl sc qs a b = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [.bool])
      "kissat_transitive_less" (.var hp, .var a, .var b, ()) fun res =>
      .jnz (.var res.1) e₁ e₂) m := by
  refine wp_call_of_spec _ _ (hLess _ m _ X ?_)
  dsimp only [transitiveLessSpec, vals, Arg.val]
  refine ⟨h, fl, sc, qs, array (t := i32) h.work_stk1 ws ⋆ array (t := i32) h.work_stk2 cur2 ⋆ R,
    hok, sm_less hm, fun res hres => ?_⟩
  subst hres
  cases hb : transLessBool h fl sc qs a b
  · exact wp_jnz_bool false rfl (fun h => Bool.noConfusion h) (fun _ => hf hb)
  · exact wp_jnz_bool true rfl (fun _ => ht hb) (fun h => Bool.noConfusion h)

private theorem qs_while_true {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {e₁ e₂ : Expr Val Cont []} (h : wp Γ Q X e₁ m) : wp Γ Q X (.jnz (.imm true) e₁ e₂) m :=
  wp_jnz_bool true rfl (fun _ => h) (fun h0 => Bool.noConfusion h0)

private theorem qs_add_imm {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a : BitVec 64} (b : BitVec 64) {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .imm b, ())) k) m := by
  rw [wp_let_add_eq, ite_eq_right (by decide)]; exact hk

private theorem qs_sub_imm {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {a : BitVec 64} (b : BitVec 64) {k : Tup Val [i64] → Expr Val Cont []}
    (hk : wp Γ Q X (k (a - b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (.var a, .imm b, ())) k) m := by
  rw [wp_let_sub_eq, ite_eq_right (by decide)]; exact hk

private theorem qs_swap_r1_right {Γ : Env} {Q : Post []} {X : XPost}
    {base i r : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 32 → Expr Val Cont []} (hm : (array (t := i32) base xs ⋆ R) m)
    (hi : i.toNat < xs.length) (hr1 : (r - 1#64).toNat < xs.length)
    (hk : ∀ m', (array (t := i32) base ((xs.set i.toNat (xs[(r - 1#64).toNat]'hr1)).set
      (r - 1#64).toNat (xs[i.toNat]'hi)) ⋆ R) m' → wp Γ Q X (k (xs[i.toNat]'hi)) m') :
    wp Γ Q X
      (.let_ (Op.mk (.mul i64) (.var i, .imm 4, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 => .load i32 (.var p2.1) fun t =>
       .let_ (Op.mk (.mul i64) (.var i, .imm 4, ())) fun p3 =>
       .let_ (Op.mk (.add i64) (.var base, .var p3.1, ())) fun p4 =>
       .let_ (Op.mk (.sub i64) (.var r, .imm 1, ())) fun p5 =>
       .let_ (Op.mk (.mul i64) (.var p5.1, .imm 4, ())) fun p6 =>
       .let_ (Op.mk (.add i64) (.var base, .var p6.1, ())) fun p7 => .load i32 (.var p7.1) fun vj =>
       .store (t := i32) (.var vj) (.var p4.1)
         (.let_ (Op.mk (.sub i64) (.var r, .imm 1, ())) fun p8 =>
          .let_ (Op.mk (.mul i64) (.var p8.1, .imm 4, ())) fun p9 =>
          .let_ (Op.mk (.add i64) (.var base, .var p9.1, ())) fun p10 =>
          .store (t := i32) (.var t) (.var p10.1) (k t))) m :=
  bv_load_u32 hm hi <| rdx_addr_u32 <| qs_sub_imm 1#64 <|
    bv_load_u32 hm hr1 <| rdx_store_at_u32 hm hi fun m1 hm1 =>
      qs_sub_imm 1#64 <| rdx_store_u32_arg (m := m1) hm1 (by rw [List.length_set]; exact hr1) hk

private theorem qs_swap_r1_left {Γ : Env} {Q : Post []} {X : XPost}
    {base r : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 32 → Expr Val Cont []} (hm : (array (t := i32) base xs ⋆ R) m)
    (hr1 : (r - 1#64).toNat < xs.length) (hr : r.toNat < xs.length)
    (hk : ∀ m', (array (t := i32) base ((xs.set (r - 1#64).toNat (xs[r.toNat]'hr)).set
      r.toNat (xs[(r - 1#64).toNat]'hr1)) ⋆ R) m' → wp Γ Q X (k (xs[(r - 1#64).toNat]'hr1)) m') :
    wp Γ Q X
      (.let_ (Op.mk (.sub i64) (.var r, .imm 1, ())) fun p0 =>
       .let_ (Op.mk (.mul i64) (.var p0.1, .imm 4, ())) fun p1 =>
       .let_ (Op.mk (.add i64) (.var base, .var p1.1, ())) fun p2 => .load i32 (.var p2.1) fun t =>
       .let_ (Op.mk (.sub i64) (.var r, .imm 1, ())) fun p3 =>
       .let_ (Op.mk (.mul i64) (.var p3.1, .imm 4, ())) fun p4 =>
       .let_ (Op.mk (.add i64) (.var base, .var p4.1, ())) fun p5 =>
       .let_ (Op.mk (.mul i64) (.var r, .imm 4, ())) fun p6 =>
       .let_ (Op.mk (.add i64) (.var base, .var p6.1, ())) fun p7 => .load i32 (.var p7.1) fun vj =>
       .store (t := i32) (.var vj) (.var p5.1)
         (.let_ (Op.mk (.mul i64) (.var r, .imm 4, ())) fun p8 =>
          .let_ (Op.mk (.add i64) (.var base, .var p8.1, ())) fun p9 =>
          .store (t := i32) (.var t) (.var p9.1) (k t))) m :=
  qs_sub_imm 1#64 <| bv_load_u32 hm hr1 <| qs_sub_imm 1#64 <|
    rdx_addr_u32 <| bv_load_u32 hm hr <| rdx_store_at_u32 hm hr1 fun m1 hm1 =>
      rdx_store_u32_arg (m := m1) hm1 (by rw [List.length_set]; exact hr) hk

private theorem transLe_min_step {h : FullHdr} {fl : List (BitVec 32)} {sc : List (BitVec 64)}
    {qs ws : List (BitVec 32)} {n ii : Nat}
    (hii_pos : 0 < ii) (hii_lt : ii < n) (hlen : n ≤ ws.length)
    (hinv : ∀ j, ii ≤ j → j < n →
      transLessBool h fl sc qs (ws[j]?.getD 0#32) (ws[ii]?.getD 0#32) = false)
    (hlt : transLessBool h fl sc qs (ws[ii]?.getD 0#32) (ws[ii - 1]?.getD 0#32) = true) :
    let ws' := (ws.set (ii - 1) (ws[ii]?.getD 0#32)).set ii (ws[ii - 1]?.getD 0#32)
    ∀ j, ii - 1 ≤ j → j < n →
      transLessBool h fl sc qs (ws'[j]?.getD 0#32) (ws'[ii - 1]?.getD 0#32) = false := by
  intro ws' j hj1 hj2
  have h1 : ii - 1 < ws.length := by pruned_omega
  have h2 : ii < (ws.set (ii - 1) (ws[ii]?.getD 0#32)).length := by
    rw [List.length_set]; pruned_omega
  have heq_min : ws'[ii - 1]?.getD 0#32 = ws[ii]?.getD 0#32 := by
    dsimp only [ws']
    rw [List.getElem?_set_ne (by pruned_omega), List.getElem?_set_self h1, Option.getD_some]
  rw [heq_min]
  by_cases hj_lo : j = ii - 1
  · subst j; rw [heq_min]; exact transLessBool_irrefl h fl sc qs _
  · by_cases hj_ii : j = ii
    · subst j
      have heq_ii : ws'[ii]?.getD 0#32 = ws[ii - 1]?.getD 0#32 := by
        dsimp only [ws']; rw [List.getElem?_set_self h2, Option.getD_some]
      rw [heq_ii]; exact transLessBool_le_of_lt hlt
    · have heq_j : ws'[j]?.getD 0#32 = ws[j]?.getD 0#32 := by
        dsimp only [ws']
        rw [List.getElem?_set_ne (by pruned_omega), List.getElem?_set_ne (by pruned_omega)]
      rw [heq_j]; exact hinv j (by pruned_omega) hj2

private theorem transLe_min_keep {h : FullHdr} {fl : List (BitVec 32)} {sc : List (BitVec 64)}
    {qs ws : List (BitVec 32)} {n ii : Nat}
    (hinv : ∀ j, ii ≤ j → j < n →
      transLessBool h fl sc qs (ws[j]?.getD 0#32) (ws[ii]?.getD 0#32) = false)
    (hnlt : transLessBool h fl sc qs (ws[ii]?.getD 0#32) (ws[ii - 1]?.getD 0#32) = false) :
    ∀ j, ii - 1 ≤ j → j < n →
      transLessBool h fl sc qs (ws[j]?.getD 0#32) (ws[ii - 1]?.getD 0#32) = false := by
  intro j hj1 hj2
  by_cases hj_lo : j = ii - 1
  · subst j; exact transLessBool_irrefl h fl sc qs _
  · exact transLessBool_trans_le hnlt (hinv j (by pruned_omega) hj2)

private c0_subexpr! qsInsPhaseSub from kissat_transitive_sort_candidates_body at
  [to_jnz, jnzF, to_group, body 0]
private c0_subexpr! qsLoopInner from kissat_transitive_sort_candidates_body at
  [to_jnz, jnzF, to_group, entry, to_jnz, jnzT, entry, body 0, to_jnz, jnzT, to_group]
private c0_subexpr! qsPartSub from qsLoopInner at [body 0, body 0, body 0, to_group, entry]
private c0_subexpr! qsPartPostSub from qsLoopInner at [body 0, body 0, body 0, to_group, body 0]

/-! ## Hoare Partition Loop (`qs_part_loop_wp`) -/

private theorem qs_part_loop_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {hp : BitVec 64} {h : FullHdr} {ws1 ws2 ws3' ws2L fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {R : Mem 64 → Prop} {n l r ip0 jp0 : BitVec 64}
    {t0 pivot : BitVec 32} {m3 : Mem 64} {B : Cont [i32, i64, i64]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlen3' : ws3'.length = ws1.length) (hsub3' : TransCandsSubset ws1 ws3' n.toNat)
    (hpiv_fl : pivot.toNat < fl.length) (hpiv_sc : pivot.toNat < sc.length)
    (hpiv_qs : pivot.toNat < qs.length)
    (hrn : r.toNat < n.toNat) (hl_ip0 : l.toNat ≤ ip0.toNat) (hip0_jp0 : ip0.toNat < jp0.toNat)
    (hl1_jp0 : l.toNat + 1 < jp0.toNat) (hjp0_r1 : jp0.toNat ≤ r.toNat - 1)
    (hk0 : ∃ k, ip0.toNat < k ∧ k ≤ r.toNat - 1 ∧
      transLessBool h fl sc qs (ws3'[k]?.getD 0#32) pivot = false)
    (hm3 : SortMem5 hp h ws3' ws2L fl sc qs R m3)
    (hBrk : ∀ wsB tB ipB jpB mB, l.toNat + 1 ≤ ipB.toNat → ipB.toNat ≤ r.toNat - 1 →
      wsB.length = ws1.length → TransCandsSubset ws1 wsB n.toNat →
      SortMem5 hp h wsB ws2L fl sc qs R mB → B (tB, ipB, jpB, PUnit.unit) mB) :
    wp Γ Q X (qsPartSub hp h.work_stk1 t0 (l + 1#64) ip0 jp0 pivot (B, ())) m3 := by
  have hn_le := hok.n_le; have hws1_lt := hok.ws1_lt
  have hl1_eq : (l + 1#64).toNat = l.toNat + 1 := by bv_arith
  dsimp only [qsPartSub]
  refine wp_while_state (ts := [i32, i64, i64])
    (α := List (BitVec 32) × BitVec 32 × BitVec 64 × BitVec 64)
    (fun (_, t, ip, jp) => (t, ip, jp, PUnit.unit)) (fun (_, _, ip, jp) => jp.toNat - ip.toNat)
    (fun (wsP, _, ip, jp) mP =>
      l.toNat ≤ ip.toNat ∧ ip.toNat < jp.toNat ∧ l.toNat + 1 < jp.toNat ∧ jp.toNat ≤ r.toNat - 1 ∧
      (∃ k, ip.toNat < k ∧ k ≤ r.toNat - 1 ∧
        transLessBool h fl sc qs (wsP[k]?.getD 0#32) pivot = false) ∧
      wsP.length = ws1.length ∧ TransCandsSubset ws1 wsP n.toNat ∧
      SortMem5 hp h wsP ws2L fl sc qs R mP)
    (fun _ hIn => by
      rw [wp_jump]
      exact hIn (ws3', t0, ip0, jp0) m3
        ⟨hl_ip0, hip0_jp0, hl1_jp0, hjp0_r1, hk0, hlen3', hsub3', hm3⟩)
    fun _ ⟨wsP, tP, ip, jp⟩ mP ⟨hl_ip, hip_jp, hl1_jp, hjp_r1, hk_piv, hlenP, hsubP, hmP⟩ hIn => ?_
  rw [Blocks.get_here]; dsimp only
  refine qs_while_true ?_
  -- Left scan (`++ip` while `wsP[ip] < pivot`)
  refine wp_join_group (ts := [i64]) (fun (ip', _) m' =>
    m' = mP ∧ ip.toNat < ip'.toNat ∧ l.toNat + 1 ≤ ip'.toNat ∧ ip'.toNat ≤ r.toNat - 1 ∧
    transLessBool h fl sc qs (wsP[ip'.toNat]?.getD 0#32) pivot = false) ?_
    (fun _ hBi => by
      refine wp_while_state1 (t := i64) (α := BitVec 64) (fun x => x)
        (fun ipi => r.toNat - 1 - ipi.toNat)
        (fun ipi m' => m' = mP ∧ ip.toNat ≤ ipi.toNat ∧ l.toNat ≤ ipi.toNat ∧
          (∃ k, ipi.toNat < k ∧ k ≤ r.toNat - 1 ∧
            transLessBool h fl sc qs (wsP[k]?.getD 0#32) pivot = false))
        (fun _ hI => by rw [wp_jump]; exact hI ip mP ⟨rfl, Nat.le_refl _, hl_ip, hk_piv⟩)
        fun _ ipi m' ⟨hm'_eq, hip_le, hl_ipi, k, hipi_k, hk_r1, hkpiv⟩ hI => ?_
      rw [hm'_eq, Blocks.get_here]; dsimp only; refine qs_while_true ?_
      have hip1_eq : (ipi + 1#64).toNat = ipi.toNat + 1 := by bv_arith
      have hip1_len : (ipi + 1#64).toNat < wsP.length := by rw [hip1_eq, hlenP]; pruned_omega
      have hip1_n : (ipi + 1#64).toNat < n.toNat := by rw [hip1_eq]; pruned_omega
      refine qs_add_imm 1#64 <| bv_load_u32 (sm_ws1 hmP) hip1_len ?_
      refine qs_less_jnz hLess
        { a_lt_fl := cand_lt_len hsubP hok.cands_lt_fl hip1_n hip1_len, b_lt_fl := hpiv_fl,
          a_lt_sc := cand_lt_len hsubP hok.cands_lt_sc hip1_n hip1_len, b_lt_sc := hpiv_sc,
          a_lt_qs := cand_lt_len hsubP hok.cands_lt_qs hip1_n hip1_len, b_lt_qs := hpiv_qs,
          fl_lt := hok.fl_lt, sc_lt := hok.sc_lt, qs_lt := hok.qs_lt } hmP
        (fun hlt => ?_) (fun hnlt => ?_)
      · rw [wp_jump]
        have hlt_o : transLessBool h fl sc qs (wsP[(ipi + 1#64).toNat]?.getD 0#32) pivot = true :=
          by rwa [List.getElem?_eq_getElem hip1_len, Option.getD_some]
        have hne_k : (ipi + 1#64).toNat ≠ k := fun heq =>
          Bool.noConfusion ((heq ▸ hlt_o).symm.trans hkpiv)
        exact hI (ipi + 1#64) mP (by rw [hip1_eq]; pruned_omega)
          ⟨rfl, by rw [hip1_eq]; pruned_omega, by rw [hip1_eq]; pruned_omega,
           k, Nat.lt_of_le_of_ne (hip1_eq ▸ hipi_k) hne_k, hk_r1, hkpiv⟩
      · rw [wp_jump]
        exact hBi (ipi + 1#64, PUnit.unit) mP
          ⟨rfl, by rw [hip1_eq]; pruned_omega, by rw [hip1_eq]; pruned_omega,
           by rw [hip1_eq]; pruned_omega,
           by rwa [List.getElem?_eq_getElem hip1_len, Option.getD_some]⟩)
  rintro _ ⟨ip', ⟨⟩⟩ m' ⟨hm'_eq, hip_lt, hl1_ip', hip'_r1, hnpiv⟩; rw [hm'_eq]
  rw [Blocks.get_here]; dsimp only
  -- Right scan (`--jp` while `pivot < wsP[jp]` and `jp != l + 1`)
  refine wp_join_group (ts := [i64]) (fun (jp', _) m'' =>
    m'' = mP ∧ l.toNat + 1 ≤ jp'.toNat ∧ jp'.toNat < jp.toNat) ?_
    (fun Jb hBj => by
      refine wp_while_state1 (t := i64) (α := BitVec 64) (fun x => x)
        (fun jpj => jpj.toNat - (l.toNat + 1))
        (fun jpj m' => m' = mP ∧ l.toNat + 1 < jpj.toNat ∧ jpj.toNat ≤ jp.toNat)
        (fun _ hJ => by rw [wp_jump]; exact hJ jp mP ⟨rfl, hl1_jp, Nat.le_refl _⟩)
        fun _ jpj m' ⟨hm'_eq, hl1_jpj, hjpj_le⟩ hJ => ?_
      rw [hm'_eq, Blocks.get_here]; dsimp only; refine qs_while_true ?_
      have hjp1_eq : (jpj - 1#64).toNat = jpj.toNat - 1 := by bv_arith
      have hjp1_len : (jpj - 1#64).toNat < wsP.length := by rw [hjp1_eq, hlenP]; pruned_omega
      have hjp1_n : (jpj - 1#64).toNat < n.toNat := by rw [hjp1_eq]; pruned_omega
      have hbrk : wp (rs := []) Γ Q X (.jump Jb (.var (jpj - 1#64), ())) mP := by
        rw [wp_jump]
        exact hBj (jpj - 1#64, PUnit.unit) mP
          ⟨rfl, by rw [hjp1_eq]; pruned_omega, by rw [hjp1_eq]; pruned_omega⟩
      refine qs_sub_imm 1#64 <| bv_load_u32 (sm_ws1 hmP) hjp1_len ?_
      refine qs_less_jnz hLess
        { a_lt_fl := hpiv_fl, b_lt_fl := cand_lt_len hsubP hok.cands_lt_fl hjp1_n hjp1_len,
          a_lt_sc := hpiv_sc, b_lt_sc := cand_lt_len hsubP hok.cands_lt_sc hjp1_n hjp1_len,
          a_lt_qs := hpiv_qs, b_lt_qs := cand_lt_len hsubP hok.cands_lt_qs hjp1_n hjp1_len,
          fl_lt := hok.fl_lt, sc_lt := hok.sc_lt, qs_lt := hok.qs_lt } hmP
        (fun _ => rdx_jnz_eq (fun _ => hbrk) fun hne => by
          dsimp only [Arg.val] at hne; rw [wp_jump]
          have hne_nat : (jpj - 1#64).toNat ≠ (l + 1#64).toNat :=
            fun heq => hne (BitVec.eq_of_toNat_eq heq)
          exact hJ (jpj - 1#64) mP (by rw [hjp1_eq]; pruned_omega)
            ⟨rfl, by rw [hjp1_eq, hl1_eq] at hne_nat; rw [hjp1_eq]; pruned_omega,
             by rw [hjp1_eq]; pruned_omega⟩)
        (fun _ => hbrk))
  rintro _ ⟨jp', ⟨⟩⟩ m'' ⟨hm''_eq, hl1_jp', hjp'_lt⟩; rw [hm''_eq]
  rw [Blocks.get_here]; dsimp only
  refine rdx_jnz_uge
    (fun _ => by rw [wp_jump]; exact hBrk wsP tP ip' jp' mP hl1_ip' hip'_r1 hlenP hsubP hmP)
    fun hip'_jp' => ?_
  dsimp only [Arg.val] at hip'_jp'
  have hip'_len : ip'.toNat < wsP.length := by rw [hlenP]; pruned_omega
  have hjp'_len : jp'.toNat < wsP.length := by rw [hlenP]; pruned_omega
  refine rdx_swap_u32 (sm_ws1 hmP) hip'_len hjp'_len fun mP' hmP' => ?_
  rw [wp_jump]
  let wsP' := (wsP.set ip'.toNat (wsP[jp'.toNat]'hjp'_len)).set jp'.toNat (wsP[ip'.toNat]'hip'_len)
  refine hIn (wsP', wsP[ip'.toNat]'hip'_len, ip', jp') mP' (by dsimp only; pruned_omega)
    ⟨by pruned_omega, hip'_jp', by pruned_omega, by pruned_omega,
     ⟨jp'.toNat, hip'_jp', by pruned_omega, ?_⟩,
     by simp [wsP', hlenP],
     transCandsSubset_swap hsubP (by pruned_omega) (by pruned_omega) hip'_len hjp'_len,
     sm_of_ws1 hmP'⟩
  dsimp only [wsP']
  rw [List.getElem?_set_self (by rw [List.length_set]; exact hjp'_len), Option.getD_some,
    ← Option.getD_some (a := wsP[ip'.toNat]'hip'_len) (b := 0#32),
    ← List.getElem?_eq_getElem hip'_len]
  exact hnpiv

/-! ## Final Guarded Insertion-Sort Phase (`qs_ins_phase_wp`) -/

private theorem qs_ins_phase_wp {Γ : Env}
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec)
    {hp n : Val i64} {h : FullHdr} {ws1 ws2 wsA ws2A fl : List (BitVec 32)}
    {sc : List (BitVec 64)} {qs : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post []} {X : XPost}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hQ : ∀ (ws1' ws2' : List (BitVec 32)) (m' : Mem 64),
      ws1'.length = ws1.length → ws2'.length = ws2.length →
      TransCandsSubset ws1 ws1' n.toNat → SortMem5 hp h ws1' ws2' fl sc qs R m' → Q () m')
    (hn_gt1 : 1 < n.toNat) (hlenA : wsA.length = ws1.length) (hlen2A : ws2A.length = ws2.length)
    (hsubA : TransCandsSubset ws1 wsA n.toNat) (hmA : SortMem5 hp h wsA ws2A fl sc qs R m1) :
    wp Γ Q X (qsInsPhaseSub hp n h.work_stk1) m1 := by
  have hn_le := hok.n_le; have hws1_lt := hok.ws1_lt
  dsimp only [qsInsPhaseSub]
  have hnm1 : (n - 1#64).toNat = n.toNat - 1 := by bv_arith
  refine qs_sub_imm 1#64 ?_
  -- Loop 1: right-to-left sentinel minimum scan
  refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (·.1) (·.1.toNat)
    (fun (ii, wsB) mB => ii.toNat < n.toNat ∧ wsB.length = ws1.length ∧
      TransCandsSubset ws1 wsB n.toNat ∧
      (∀ j, ii.toNat ≤ j → j < n.toNat →
        transLessBool h fl sc qs (wsB[j]?.getD 0#32) (wsB[ii.toNat]?.getD 0#32) = false) ∧
      SortMem5 hp h wsB ws2A fl sc qs R mB)
    (fun _ hJ2 => by
      rw [wp_jump]
      refine hJ2 (n - 1#64, wsA) m1 ⟨by rw [hnm1]; pruned_omega, hlenA, hsubA,
        fun j hj1 hj2 => ?_, hmA⟩
      have hjeq : j = (n - 1#64).toNat := by rw [hnm1] at hj1 ⊢; pruned_omega
      subst hjeq; exact transLessBool_irrefl h fl sc qs _)
    fun _ ⟨ii, wsB⟩ mB ⟨hii_lt, hlenB, hsubB, hminB, hmB⟩ ih2 => ?_
  rw [Blocks.get_here]; dsimp only
  refine rdx_jnz_ugt (fun hii_pos => ?_) (fun hii_le0 => ?_)
  · dsimp only [Arg.val] at hii_pos; change 0 < ii.toNat at hii_pos
    have hii1 : (ii - 1#64).toNat = ii.toNat - 1 := by bv_arith
    have hii_len : ii.toNat < wsB.length := by rw [hlenB]; pruned_omega
    have hii1_len : (ii - 1#64).toNat < wsB.length := by rw [hii1, hlenB]; pruned_omega
    refine wp_join_group (ts := []) (fun _ mB1 =>
      ∃ wsB1, wsB1.length = ws1.length ∧ TransCandsSubset ws1 wsB1 n.toNat ∧
        (∀ j, ii.toNat - 1 ≤ j → j < n.toNat →
          transLessBool h fl sc qs (wsB1[j]?.getD 0#32)
            (wsB1[ii.toNat - 1]?.getD 0#32) = false) ∧
        SortMem5 hp h wsB1 ws2A fl sc qs R mB1)
      (fun _ ⟨⟩ mB1 ⟨wsB1, hlenB1, hsubB1, hminB1, hmB1⟩ => by
        rw [Blocks.get_here]; refine qs_sub_imm 1#64 ?_; rw [wp_jump]
        exact ih2 (ii - 1#64, wsB1) mB1 (by dsimp only; rw [hii1]; pruned_omega)
          ⟨by rw [hii1]; pruned_omega, hlenB1, hsubB1,
           fun j hj1 hj2 => by rw [hii1]; exact hminB1 j (hii1 ▸ hj1) hj2, hmB1⟩)
      fun _ hJoin2 => ?_
    refine bv_load_u32 (sm_ws1 hmB) hii_len <| qs_sub_imm 1#64 <|
      bv_load_u32 (sm_ws1 hmB) hii1_len ?_
    refine qs_less_jnz hLess
      (transSortOk_transLessOk hok hsubB hii_lt (by rw [hii1]; pruned_omega) hii_len hii1_len) hmB
      (fun hlt => ?_) (fun hnlt => ?_)
    · refine qs_swap_r1_left (sm_ws1 hmB) hii1_len hii_len fun mB1 hmB1 => ?_
      rw [wp_jump]
      have hlt_b : transLessBool h fl sc qs (wsB[ii.toNat]?.getD 0#32)
          (wsB[ii.toNat - 1]?.getD 0#32) = true := by
        rw [List.getElem?_eq_getElem hii_len, List.getElem?_eq_getElem (hii1 ▸ hii1_len),
          Option.getD_some, Option.getD_some]
        simpa only [hii1] using hlt
      let wsB1 := (wsB.set (ii - 1#64).toNat (wsB[ii.toNat]'hii_len)).set
        ii.toNat (wsB[(ii - 1#64).toNat]'hii1_len)
      have hwsB1_eq : wsB1 = (wsB.set (ii.toNat - 1) (wsB[ii.toNat]?.getD 0#32)).set
          ii.toNat (wsB[ii.toNat - 1]?.getD 0#32) := by
        dsimp only [wsB1]
        rw [List.getElem?_eq_getElem hii_len, List.getElem?_eq_getElem (hii1 ▸ hii1_len),
          Option.getD_some, Option.getD_some]
        congr 2 <;> simp only [hii1]
      exact hJoin2 () mB1 ⟨wsB1, by simp [wsB1, hlenB],
        transCandsSubset_swap hsubB (by rw [hii1]; pruned_omega) hii_lt hii1_len hii_len,
        hwsB1_eq ▸ transLe_min_step hii_pos hii_lt (hlenB ▸ hn_le) hminB hlt_b,
        sm_of_ws1 hmB1⟩
    · rw [wp_jump]
      have hnlt_b : transLessBool h fl sc qs (wsB[ii.toNat]?.getD 0#32)
          (wsB[ii.toNat - 1]?.getD 0#32) = false := by
        rw [List.getElem?_eq_getElem hii_len, List.getElem?_eq_getElem (hii1 ▸ hii1_len),
          Option.getD_some, Option.getD_some]
        simpa only [hii1] using hnlt
      exact hJoin2 () mB ⟨wsB, hlenB, hsubB, transLe_min_keep hminB hnlt_b, hmB⟩
  · have hii0 : ii.toNat = 0 := Nat.eq_zero_of_le_zero hii_le0; rw [hii0] at hminB
    -- Loop 2: guarded insertion sort (`k = 2 ..< n`)
    refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (·.1)
      (fun st => n.toNat - st.1.toNat)
      (fun (k, wsC) mC => 2 ≤ k.toNat ∧ k.toNat ≤ max 2 n.toNat ∧ wsC.length = ws1.length ∧
        TransCandsSubset ws1 wsC n.toNat ∧
        (∀ j < n.toNat, transLessBool h fl sc qs (wsC[j]?.getD 0#32) (wsC[0]?.getD 0#32) = false) ∧
        SortMem5 hp h wsC ws2A fl sc qs R mC)
      (fun _ hJ3 => by
        rw [wp_jump]
        exact hJ3 (2#64, wsB) mB ⟨by decide, by change 2 ≤ max 2 n.toNat; omega,
          hlenB, hsubB, fun j hj => hminB j (Nat.zero_le _) hj, hmB⟩)
      fun _ ⟨k, wsC⟩ mC ⟨hk_ge, hk_le, hlenC, hsubC, hminC, hmC⟩ ih3 => ?_
    rw [Blocks.get_here]; dsimp only
    refine bv_jnz_ult (fun hk_lt => ?_)
      (fun _ => by rw [wp_ret]; exact hQ wsC ws2A mC hlenC hlen2A hsubC hmC)
    have hk_len : k.toNat < wsC.length := by rw [hlenC]; pruned_omega
    let pv := wsC[k.toNat]'hk_len
    have hpv_orig := transCandsSubset_elem hsubC hk_lt hk_len
    have hpv_min : transLessBool h fl sc qs pv (wsC[0]?.getD 0#32) = false := by
      have h0 := hminC k.toNat hk_lt
      rwa [List.getElem?_eq_getElem hk_len, Option.getD_some] at h0
    refine bv_load_u32 (sm_ws1 hmC) hk_len ?_
    refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32)) (·.1) (·.1.toNat)
      (fun (jj, wsJ) mJ => 1 ≤ jj.toNat ∧ jj.toNat ≤ k.toNat ∧ wsJ.length = ws1.length ∧
        TransCandsSubset ws1 wsJ n.toNat ∧
        (∀ j < n.toNat, transLessBool h fl sc qs (wsJ[j]?.getD 0#32) (wsJ[0]?.getD 0#32) = false) ∧
        transLessBool h fl sc qs pv (wsJ[0]?.getD 0#32) = false ∧
        SortMem5 hp h wsJ ws2A fl sc qs R mJ)
      (fun _ hJj => by
        rw [wp_jump]
        exact hJj (k, wsC) mC ⟨by pruned_omega, Nat.le_refl _, hlenC, hsubC, hminC, hpv_min, hmC⟩)
      fun _ ⟨jj, wsJ⟩ mJ ⟨hjj_ge1, hjj_lek, hlenJ, hsubJ, hminJ, hpv_minJ, hmJ⟩ ihj => ?_
    rw [Blocks.get_here]; dsimp only
    have hjj1 : (jj - 1#64).toNat = jj.toNat - 1 := by bv_arith
    have hjj_len : jj.toNat < wsJ.length := by rw [hlenJ]; pruned_omega
    have hjj1_len : (jj - 1#64).toNat < wsJ.length := by rw [hjj1, hlenJ]; pruned_omega
    have hjj1_n : (jj - 1#64).toNat < n.toNat := by rw [hjj1]; pruned_omega
    refine qs_sub_imm 1#64 <| bv_load_u32 (sm_ws1 hmJ) hjj1_len ?_
    refine qs_less_jnz hLess
      { a_lt_fl := cand_lt_len hsubC hok.cands_lt_fl hk_lt hk_len,
        b_lt_fl := cand_lt_len hsubJ hok.cands_lt_fl hjj1_n hjj1_len,
        a_lt_sc := cand_lt_len hsubC hok.cands_lt_sc hk_lt hk_len,
        b_lt_sc := cand_lt_len hsubJ hok.cands_lt_sc hjj1_n hjj1_len,
        a_lt_qs := cand_lt_len hsubC hok.cands_lt_qs hk_lt hk_len,
        b_lt_qs := cand_lt_len hsubJ hok.cands_lt_qs hjj1_n hjj1_len,
        fl_lt := hok.fl_lt, sc_lt := hok.sc_lt, qs_lt := hok.qs_lt } hmJ
      (fun hlt => ?_) (fun _ => ?_)
    · have hjj_ge2 : 2 ≤ jj.toNat := Classical.byContradiction fun hnot => by
        have h0 : (jj - 1#64).toNat = 0 := by rw [hjj1]; pruned_omega
        have hlt0 : transLessBool h fl sc qs pv (wsJ[0]?.getD 0#32) = true := by
          rw [← h0, List.getElem?_eq_getElem hjj1_len, Option.getD_some]; exact hlt
        exact Bool.noConfusion (hlt0.symm.trans hpv_minJ)
      refine rdx_addr_u32 <| qs_sub_imm 1#64 <| bv_load_u32 (sm_ws1 hmJ) hjj1_len <|
        rdx_store_at_u32 (sm_ws1 hmJ) hjj_len fun mJ' hmJ' => ?_
      dsimp only [Arg.val] at hmJ'; refine qs_sub_imm 1#64 ?_; rw [wp_jump]
      let wsJ' := wsJ.set jj.toNat (wsJ[(jj - 1#64).toNat]'hjj1_len)
      have h0_eq : wsJ'[0]?.getD 0#32 = wsJ[0]?.getD 0#32 := by
        dsimp only [wsJ']; rw [List.getElem?_set_ne (by pruned_omega)]
      exact ihj (jj - 1#64, wsJ') mJ' (by dsimp only; rw [hjj1]; pruned_omega)
        ⟨by rw [hjj1]; pruned_omega, by rw [hjj1]; pruned_omega, by simp [wsJ', hlenJ],
         transCandsSubset_set hsubJ hjj_len (transCandsSubset_elem hsubJ hjj1_n hjj1_len),
         fun j hj => by
           rw [h0_eq]
           by_cases hjeq : j = jj.toNat
           · subst hjeq; dsimp only [wsJ']
             rw [List.getElem?_set_self hjj_len, Option.getD_some,
               ← Option.getD_some (a := wsJ[(jj - 1#64).toNat]'hjj1_len) (b := 0#32),
               ← List.getElem?_eq_getElem hjj1_len]
             exact hminJ _ hjj1_n
           · dsimp only [wsJ']; rw [List.getElem?_set_ne (Ne.symm hjeq)]; exact hminJ j hj,
         by rw [h0_eq]; exact hpv_minJ, sm_of_ws1 hmJ'⟩
    · have hk1 : (k + 1#64).toNat = k.toNat + 1 := by bv_arith
      refine bv_store_u32 (sm_ws1 hmJ) hjj_len fun mJ' hmJ' => ?_
      refine qs_add_imm 1#64 ?_; rw [wp_jump]
      let wsJ' := wsJ.set jj.toNat pv
      have h0_eq : wsJ'[0]?.getD 0#32 = wsJ[0]?.getD 0#32 := by
        dsimp only [wsJ']; rw [List.getElem?_set_ne (by pruned_omega)]
      exact ih3 (k + 1#64, wsJ') mJ' (by dsimp only; rw [hk1]; pruned_omega)
        ⟨by rw [hk1]; pruned_omega, by rw [hk1]; omega, by simp [wsJ', hlenJ],
         transCandsSubset_set hsubJ hjj_len hpv_orig,
         fun j hj => by
           rw [h0_eq]
           by_cases hjeq : j = jj.toNat
           · subst hjeq; dsimp only [wsJ']
             rw [List.getElem?_set_self hjj_len, Option.getD_some]; exact hpv_minJ
           · dsimp only [wsJ']; rw [List.getElem?_set_ne (Ne.symm hjeq)]; exact hminJ j hj,
         sm_of_ws1 hmJ'⟩

/-! ## Partition Post-Processing & Explicit Quicksort Stack Dispatch (`qs_part_post_wp`) -/

private theorem qs_part_post_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp n sp l r ipB : BitVec 64} {h : FullHdr}
    {ws1 ws2 wsB ws2L fl : List (BitVec 32)} {sc : List (BitVec 64)} {qs : List (BitVec 32)}
    {R : Mem 64 → Prop} {mB : Mem 64} {B L : Cont [i64, i64, i64]}
    (hok : TransSortOk ws1 ws2 fl sc qs n)
    (hlr : l.toNat + 10 < r.toNat) (hrn : r.toNat < n.toNat)
    (hl1_ipB : l.toNat + 1 ≤ ipB.toNat) (hipB_r1 : ipB.toNat ≤ r.toNat - 1)
    (hlenB : wsB.length = ws1.length) (hlen2L : ws2L.length = ws2.length)
    (hsubB : TransCandsSubset ws1 wsB n.toNat)
    (hstkL : QsStackInv n.toNat sp.toNat l.toNat r.toNat ws2L)
    (hmB : SortMem5 hp h wsB ws2L fl sc qs R mB)
    (hB : ∀ wsA ws2A spA lA rA mA, wsA.length = ws1.length → ws2A.length = ws2.length →
      TransCandsSubset ws1 wsA n.toNat → SortMem5 hp h wsA ws2A fl sc qs R mA →
      B (spA, lA, rA, ()) mA)
    (hL : ∀ spN lN rN wsS ws2N mN, wsS.length = ws1.length → ws2N.length = ws2.length →
      TransCandsSubset ws1 wsS n.toNat →
      QsStackInv n.toNat spN.toNat lN.toNat rN.toNat ws2N →
      qsStackSpan ws2N (spN.toNat / 2) + (rN.toNat - lN.toNat + 1) <
        qsStackSpan ws2L (sp.toNat / 2) + (r.toNat - l.toNat + 1) →
      SortMem5 hp h wsS ws2N fl sc qs R mN → L (spN, lN, rN, ()) mN) :
    wp Γ Q X (qsPartPostSub h.work_stk1 h.work_stk2 (B, ()) (L, ()) sp l r ipB) mB := by
  have hn_le := hok.n_le; have hws1_lt := hok.ws1_lt
  have hn_le2 := hok.n_le_ws2; have hn_u32 := hok.n_lt_u32
  have hsp_le := qsStackInv_sp_le hstkL
  have hr1_eq : (r - 1#64).toNat = r.toNat - 1 := by bv_arith
  have hip1_eq : (ipB + 1#64).toNat = ipB.toNat + 1 := by bv_arith
  have hipm1_eq : (ipB - 1#64).toNat = ipB.toNat - 1 := by bv_arith
  have hipB_len : ipB.toNat < wsB.length := by rw [hlenB]; pruned_omega
  have hr1_len : (r - 1#64).toNat < wsB.length := by rw [hr1_eq, hlenB]; pruned_omega
  let wsS := (wsB.set ipB.toNat (wsB[(r - 1#64).toNat]'hr1_len)).set
    (r - 1#64).toNat (wsB[ipB.toNat]'hipB_len)
  have hsubS : TransCandsSubset ws1 wsS n.toNat :=
    transCandsSubset_swap hsubB (by pruned_omega) (by rw [hr1_eq]; pruned_omega) hipB_len hr1_len
  have hlenS : wsS.length = ws1.length := by simp [wsS, hlenB]
  dsimp only [qsPartPostSub]
  refine qs_swap_r1_right (sm_ws1 hmB) hipB_len hr1_len fun mS hmS0 => ?_
  have hmS := sm_of_ws1 hmS0
  refine wp_join_group (ts := [i64, i64, i64, i64])
    (fun (l', r', ll, rr, _) mS' =>
      mS' = mS ∧ l'.toNat ≤ r'.toNat ∧ r'.toNat < n.toNat ∧
      ll.toNat ≤ rr.toNat ∧ rr.toNat < n.toNat ∧
      (rr.toNat - ll.toNat + 1) + (r'.toNat - l'.toNat + 1) ≤ r.toNat - l.toNat ∧
      (10 < r'.toNat - l'.toNat → ll.toNat + 10 < rr.toNat) ∧
      (10 < rr.toNat - ll.toNat →
        ll.toNat + 10 < rr.toNat ∧ rr.toNat - ll.toNat + 1 < r.toNat - l.toNat + 1))
    (fun _ ⟨l', r', ll, rr, ⟨⟩⟩ mS' ⟨hmS_eq, hl'r', hr'n, hllrr, hrrn, hsplit, hgt_s, hgt_b⟩ => ?_)
    fun _ hJoinS => ?_
  · rw [hmS_eq, Blocks.get_here]; dsimp only
    let JoinPost : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (spN, lN, rN, _) mN =>
      ∃ ws2N, ws2N.length = ws2.length ∧ QsStackInv n.toNat spN.toNat lN.toNat rN.toNat ws2N ∧
        qsStackSpan ws2N (spN.toNat / 2) + (rN.toNat - lN.toNat + 1) <
          qsStackSpan ws2L (sp.toNat / 2) + (r.toNat - l.toNat + 1) ∧
        SortMem5 hp h wsS ws2N fl sc qs R mN
    refine wp_join_group (ts := [i64, i64, i64]) JoinPost
      (fun _ ⟨spN, lN, rN, ⟨⟩⟩ mN ⟨ws2N, hlen2N, hstkN, hdecN, hmN⟩ => by
        rw [Blocks.get_here, wp_jump]
        exact hL spN lN rN wsS ws2N mN hlenS hlen2N hsubS hstkN hdecN hmN)
      fun _ hJout => ?_
    have hrl_sub : (r' - l').toNat = r'.toNat - l'.toNat := bv64_sub_toNat hl'r'
    refine bv_sub_u64 <| rdx_jnz_ugt (fun hrl' => ?_) (fun _ => ?_)
    · dsimp only [Arg.val] at hrl'; change 10 < (r' - l').toNat at hrl'; rw [hrl_sub] at hrl'
      have hsp1_eq : (sp + 1#64).toNat = sp.toNat + 1 := by bv_arith
      have hsp2_eq : (sp + 2#64).toNat = sp.toNat + 2 := bv64_add_off_toNat 2 (by pruned_omega)
      have hsp_len : sp.toNat < ws2L.length := by rw [hlen2L]; pruned_omega
      have hsp1_len : (sp + 1#64).toNat < (ws2L.set sp.toNat (ll.setWidth 32)).length := by
        rw [List.length_set, hsp1_eq, hlen2L]; pruned_omega
      have hll32 : ll.toNat < 2 ^ 32 := by pruned_omega
      have hrr32 : rr.toNat < 2 ^ 32 := by pruned_omega
      obtain ⟨hstk', hdec⟩ := qsStackInv_push hstkL (hgt_s hrl') hrrn
        (by pruned_omega) hr'n hsplit hll32 hrr32 hsp_len (by rw [hlen2L]; pruned_omega)
      refine rdx_addr_u32 <| rdx_trunc_64_32 ?_; dsimp only [Arg.val]
      refine rdx_store_at_u32 (sm_ws2 hmS) hsp_len fun m1 hm1 => ?_
      refine qs_add_imm 1#64 <| rdx_addr_u32 <| rdx_trunc_64_32 ?_; dsimp only [Arg.val]
      refine rdx_store_at_u32 hm1 hsp1_len fun m2 hm2 => ?_
      refine qs_add_imm 2#64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      refine hJout (sp + 2#64, l', r', ()) m2 ⟨_, by simp [hlen2L], ?_, ?_, sm_of_ws2 hm2⟩
      · rw [hsp1_eq, hsp2_eq, bv64_trunc32_eq_ofNat hll32, bv64_trunc32_eq_ofNat hrr32]
        exact hstk'
      · rw [hsp1_eq, hsp2_eq, bv64_trunc32_eq_ofNat hll32, bv64_trunc32_eq_ofNat hrr32]
        exact hdec
    · refine wp_join_group (ts := [i64, i64, i64]) JoinPost
        (fun _ ⟨spN, lN, rN, ⟨⟩⟩ mN hN => by
          rw [Blocks.get_here, wp_jump]; exact hJout (spN, lN, rN, ()) mN hN)
        fun _ hJin => ?_
      have hrrl_sub : (rr - ll).toNat = rr.toNat - ll.toNat := bv64_sub_toNat hllrr
      refine bv_sub_u64 <| rdx_jnz_ugt (fun hrrl => ?_) (fun _ => ?_)
      · dsimp only [Arg.val] at hrrl; change 10 < (rr - ll).toNat at hrrl; rw [hrrl_sub] at hrrl
        have hgb := hgt_b hrrl; rw [wp_jump]
        exact hJin (sp, ll, rr, ()) mS ⟨ws2L, hlen2L,
          ⟨hstkL.1, hgb.1, hrrn, hstkL.2.2.2.1, by have := hstkL.2.2.2.2; pruned_omega⟩,
          by pruned_omega, hmS⟩
      · refine bv_jnz_ugt0 (fun hsp_pos => ?_)
          (by rw [wp_jump]; exact hB wsS ws2L sp l' r' mS hlenS hlen2L hsubS hmS)
        have hsp_even := hstkL.1
        have hsp2_eq : (sp - 2#64).toNat = sp.toNat - 2 :=
          bv64_sub_off_toNat 2 (by decide) (by omega)
        have hsp1_eq : (sp - 2#64 + 1#64).toNat = sp.toNat - 1 := by
          rw [bv64_add_off_toNat 1 (by rw [hsp2_eq]; pruned_omega), hsp2_eq]; pruned_omega
        have hsp2_len : (sp - 2#64).toNat < ws2L.length := by rw [hsp2_eq, hlen2L]; pruned_omega
        have hsp1_len : (sp - 2#64 + 1#64).toNat < ws2L.length := by
          rw [hsp1_eq, hlen2L]; pruned_omega
        obtain ⟨hstk', hdec⟩ := qsStackInv_pop hstkL hsp_pos
        refine qs_sub_imm 2#64 <| bv_load_u32 (sm_ws2 hmS) hsp2_len <| rdx_zext_32_64 <|
          qs_add_imm 1#64 <| bv_load_u32 (sm_ws2 hmS) hsp1_len <| rdx_zext_32_64 ?_
        rw [wp_jump]; dsimp only [vals, Arg.val]
        have hl_eq : ((ws2L[(sp - 2#64).toNat]'hsp2_len).setWidth 64).toNat =
            (ws2L[sp.toNat - 2]?.getD 0#32).toNat := by
          rw [bv32_zext64_toNat, List.getElem?_eq_getElem (hsp2_eq ▸ hsp2_len), Option.getD_some]
          exact congrArg BitVec.toNat (by simp only [hsp2_eq])
        have hr_eq : ((ws2L[(sp - 2#64 + 1#64).toNat]'hsp1_len).setWidth 64).toNat =
            (ws2L[sp.toNat - 2 + 1]?.getD 0#32).toNat := by
          have hs1 : sp.toNat - 2 + 1 = sp.toNat - 1 := by pruned_omega
          rw [hs1, bv32_zext64_toNat, List.getElem?_eq_getElem (hsp1_eq ▸ hsp1_len),
            Option.getD_some]
          exact congrArg BitVec.toNat (by simp only [hsp1_eq])
        refine hJin _ mS ⟨ws2L, hlen2L, ?_, ?_, hmS⟩
        · rw [hl_eq, hr_eq, hsp2_eq]; exact hstk'
        · rw [hl_eq, hr_eq, hsp2_eq]; exact hdec
  · have hsub_l : (ipB - l).toNat = ipB.toNat - l.toNat := bv64_sub_toNat (by pruned_omega)
    have hsub_r : (r - ipB).toNat = r.toNat - ipB.toNat := bv64_sub_toNat (by pruned_omega)
    refine bv_sub_u64 <| bv_sub_u64 <| bv_jnz_ult (fun hlt_b => ?_) (fun hge_b => ?_)
    · rw [hsub_l, hsub_r] at hlt_b
      refine qs_add_imm 1#64 <| qs_sub_imm 1#64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJoinS (l, ipB - 1#64, ipB + 1#64, r, ()) mS
        ⟨rfl, by rw [hipm1_eq]; pruned_omega, by rw [hipm1_eq]; pruned_omega,
         by rw [hip1_eq]; pruned_omega, hrn, by rw [hipm1_eq, hip1_eq]; pruned_omega,
         fun _ => by rw [hip1_eq]; pruned_omega,
         fun _ => ⟨by rw [hip1_eq]; pruned_omega, by rw [hip1_eq]; pruned_omega⟩⟩
    · rw [hsub_l, hsub_r] at hge_b
      refine qs_sub_imm 1#64 <| qs_add_imm 1#64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
      exact hJoinS (ipB + 1#64, r, l, ipB - 1#64, ()) mS
        ⟨rfl, by rw [hip1_eq]; pruned_omega, hrn,
         by rw [hipm1_eq]; pruned_omega, by rw [hipm1_eq]; pruned_omega,
         by rw [hipm1_eq, hip1_eq]; pruned_omega,
         fun _ => by rw [hipm1_eq]; pruned_omega,
         fun _ => ⟨by rw [hipm1_eq]; pruned_omega, by rw [hipm1_eq]; pruned_omega⟩⟩

/-! ## Top-Level WP Proof (`kissat_transitive_sort_candidates_wp`) -/

/-- FrameCalc WP soundness proof for `kissat_transitive_sort_candidates` against
`Spec.Transitive.transitiveSortCandidatesSpec`. -/
public theorem kissat_transitive_sort_candidates_wp (Γ : Env)
    (hLess : Γ.Has "kissat_transitive_less" transitiveLessSpec) :
    ∀ xs m Q X, transitiveSortCandidatesSpec xs m Q X →
      Func.wp Γ kissat_transitive_sort_candidates_body xs m Q X := by
  rintro ⟨hp, n, ⟨⟩⟩ m0 Q X ⟨h, ws1, ws2, fl, sc, qs, R, hok, hm0, hQ⟩
  have hn_le := hok.n_le; have hws1_lt := hok.ws1_lt
  unfold Func.wp kissat_transitive_sort_candidates_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hQ ws1 ws2 m0 rfl rfl (TransCandsSubset.refl ws1 n.toNat) hm0
    · ftactic =>
        have hn_gt1 : 1 < n.toNat := by bv_arith
        have hnm1 : (n - 1#64).toNat = n.toNat - 1 := by bv_arith
        refine wp_join_group (ts := [i64, i64, i64]) (fun _ m1 =>
          ∃ wsA ws2A, wsA.length = ws1.length ∧ ws2A.length = ws2.length ∧
            TransCandsSubset ws1 wsA n.toNat ∧ SortMem5 hp h wsA ws2A fl sc qs R m1)
          (fun _ ⟨_, _, _, ⟨⟩⟩ m1 ⟨wsA, ws2A, hlenA, hlen2A, hsubA, hmA⟩ => by
            rw [Blocks.get_here]
            exact qs_ins_phase_wp hLess hok hQ hn_gt1 hlenA hlen2A hsubA hmA)
          fun _ hAfterQs => ?_
        refine qs_sub_imm 0#64 <| rdx_jnz_ugt (fun hn1_gt10 => ?_)
          (fun _ => by
            rw [wp_jump]
            exact hAfterQs _ m0 ⟨ws1, ws2, rfl, rfl, TransCandsSubset.refl ws1 n.toNat, hm0⟩)
        dsimp only [Arg.val] at hn1_gt10; change 10 < (n - 1 - 0#64).toNat at hn1_gt10
        rw [BitVec.sub_zero, bv_OfNat_eq 64 1, hnm1] at hn1_gt10
        let QsBrk :
            (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64) →
            Mem 64 → Prop := fun (wsA, ws2A, _, _, _) mA =>
          wsA.length = ws1.length ∧ ws2A.length = ws2.length ∧
          TransCandsSubset ws1 wsA n.toNat ∧ SortMem5 hp h wsA ws2A fl sc qs R mA
        let QsInv :
            (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32)) →
            Mem 64 → Prop := fun (sp, l, r, wsL, ws2L) mL =>
          wsL.length = ws1.length ∧ ws2L.length = ws2.length ∧
          TransCandsSubset ws1 wsL n.toNat ∧ QsStackInv n.toNat sp.toNat l.toNat r.toNat ws2L ∧
          SortMem5 hp h wsL ws2L fl sc qs R mL
        refine wp_while_break_state (brkTs := [i64, i64, i64]) (lpTs := [i64, i64, i64])
          (fun (_, _, sp, l, r) => (sp, l, r, ())) QsBrk
          (fun (sp, l, r, _, _) => (sp, l, r, ()))
          (fun (sp, l, r, _, ws2L) => qsStackSpan ws2L (sp.toNat / 2) + (r.toNat - l.toNat + 1))
          QsInv
          (fun _ ⟨wsA, ws2A, sp, l, r⟩ mA hA => by
            rw [Blocks.get_here, wp_jump]; exact hAfterQs (sp, l, r, ()) mA ⟨wsA, ws2A, hA⟩)
          ?_ ?_
        · rintro B L ⟨sp, l, r, wsL, ws2L⟩ mL hB hL ⟨hlenL, hlen2L, hsubL, hstkL, hmL⟩
          rw [Blocks.get_here]; dsimp only
          refine qs_while_true ?_
          have hlr : l.toNat + 10 < r.toNat := hstkL.2.1
          have hrn : r.toNat < n.toNat := hstkL.2.2.1
          have hr1_eq : (r - 1#64).toNat = r.toNat - 1 := by bv_arith
          have hr1_n : (r - 1#64).toNat < n.toNat := by rw [hr1_eq]; pruned_omega
          have hl_n : l.toNat < n.toNat := by pruned_omega
          have hsub_eq : (r - l).toNat = r.toNat - l.toNat := bv64_sub_toNat (by pruned_omega)
          have hdiv_eq : ((r - l) / 2#64).toNat = (r.toNat - l.toNat) / 2 := by
            rw [BitVec.toNat_udiv, hsub_eq]; rfl
          have hm_eq : (l + (r - l) / 2#64).toNat = l.toNat + (r.toNat - l.toNat) / 2 :=
            bv64_add_toNat (a := l) (b := (r - l) / 2#64) (by rw [hdiv_eq]; pruned_omega) ▸
              congrArg (l.toNat + ·) hdiv_eq
          have hm_len : (l + (r - l) / 2#64).toNat < wsL.length := by
            rw [hm_eq, hlenL]; pruned_omega
          have hr1_len : (r - 1#64).toNat < wsL.length := by rw [hr1_eq, hlenL]; pruned_omega
          refine bv_sub_u64 ?_; rw [wp_let_udiv_eq]; dsimp only [Arg.val]
          refine ⟨by decide, ?_⟩; rw [bv_OfNat_eq 64 2]
          refine bv_add_u64 <| qs_swap_r1_right (sm_ws1 hmL) hm_len hr1_len fun mM0 hmM0 => ?_
          let wsM := (wsL.set (l + (r - l) / 2#64).toNat (wsL[(r - 1#64).toNat]'hr1_len)).set
            (r - 1#64).toNat (wsL[(l + (r - l) / 2#64).toNat]'hm_len)
          have hmM : SortMem5 hp h wsM ws2L fl sc qs R mM0 := sm_of_ws1 hmM0
          have hlenM : wsM.length = ws1.length := by simp [wsM, hlenL]
          have hsubM : TransCandsSubset ws1 wsM n.toNat :=
            transCandsSubset_swap hsubL (by rw [hm_eq]; pruned_omega) hr1_n hm_len hr1_len
          let MedPost (ws' : List (BitVec 32)) (m' : Mem 64) : Prop :=
            ws'.length = ws1.length ∧ TransCandsSubset ws1 ws' n.toNat ∧
            SortMem5 hp h ws' ws2L fl sc qs R m'
          -- Median-of-3 step 1: `if (ws[r-1] < ws[l]) swap(l, r-1)`
          refine wp_join_group (ts := [i32]) (fun _ m1 => ∃ ws1', MedPost ws1' m1) ?_
            (fun _ hJ1 => by
              have hl_l : l.toNat < wsM.length := by rw [hlenM]; pruned_omega
              have hr1_l : (r - 1#64).toNat < wsM.length := by rw [hr1_eq, hlenM]; pruned_omega
              refine qs_sub_imm 1#64 <| bv_load_u32 (sm_ws1 hmM) hr1_l <|
                bv_load_u32 (sm_ws1 hmM) hl_l ?_
              exact qs_less_jnz hLess (transSortOk_transLessOk hok hsubM hr1_n hl_n hr1_l hl_l) hmM
                (fun _ => qs_swap_r1_right (sm_ws1 hmM) hl_l hr1_l fun m' hm' => by
                  rw [wp_jump]
                  exact hJ1 _ m' ⟨_, by simp [hlenM],
                    transCandsSubset_swap hsubM hl_n hr1_n hl_l hr1_l, sm_of_ws1 hm'⟩)
                (fun _ => by rw [wp_jump]; exact hJ1 _ mM0 ⟨wsM, hlenM, hsubM, hmM⟩))
          rintro _ ⟨t1, ⟨⟩⟩ m1 ⟨ws1', hlen1', hsub1', hm1'⟩; rw [Blocks.get_here]; dsimp only
          -- Median-of-3 step 2: `if (ws[r] < ws[l]) swap(l, r)`
          refine wp_join_group (ts := [i32]) (fun _ m2 => ∃ ws2', MedPost ws2' m2) ?_
            (fun _ hJ2 => by
              have hl_l : l.toNat < ws1'.length := by rw [hlen1']; pruned_omega
              have hr_l : r.toNat < ws1'.length := by rw [hlen1']; pruned_omega
              refine bv_load_u32 (sm_ws1 hm1') hr_l <| bv_load_u32 (sm_ws1 hm1') hl_l ?_
              exact qs_less_jnz hLess (transSortOk_transLessOk hok hsub1' hrn hl_n hr_l hl_l) hm1'
                (fun _ => rdx_swap_u32 (sm_ws1 hm1') hl_l hr_l fun m' hm' => by
                  rw [wp_jump]
                  exact hJ2 _ m' ⟨_, by simp [hlen1'],
                    transCandsSubset_swap hsub1' hl_n hrn hl_l hr_l, sm_of_ws1 hm'⟩)
                (fun _ => by rw [wp_jump]; exact hJ2 _ m1 ⟨_, hlen1', hsub1', hm1'⟩))
          rintro _ ⟨t2, ⟨⟩⟩ m2 ⟨ws2', hlen2', hsub2', hm2'⟩; rw [Blocks.get_here]; dsimp only
          -- Median-of-3 step 3: `if (ws[r] < ws[r-1]) swap(r-1, r)`
          refine wp_join_group (ts := [i32]) (fun _ m3 => ∃ ws3', MedPost ws3' m3) ?_
            (fun _ hJ3 => by
              have hr_l : r.toNat < ws2'.length := by rw [hlen2']; pruned_omega
              have hr1_l : (r - 1#64).toNat < ws2'.length := by rw [hr1_eq, hlen2']; pruned_omega
              refine bv_load_u32 (sm_ws1 hm2') hr_l <| qs_sub_imm 1#64 <|
                bv_load_u32 (sm_ws1 hm2') hr1_l ?_
              exact qs_less_jnz hLess (transSortOk_transLessOk hok hsub2' hrn hr1_n hr_l hr1_l) hm2'
                (fun _ => qs_swap_r1_left (sm_ws1 hm2') hr1_l hr_l fun m' hm' => by
                  rw [wp_jump]
                  exact hJ3 _ m' ⟨_, by simp [hlen2'],
                    transCandsSubset_swap hsub2' hr1_n hrn hr1_l hr_l, sm_of_ws1 hm'⟩)
                (fun _ => by rw [wp_jump]; exact hJ3 _ m2 ⟨_, hlen2', hsub2', hm2'⟩))
          rintro _ ⟨t3, ⟨⟩⟩ m3 ⟨ws3', hlen3', hsub3', hm3'⟩; rw [Blocks.get_here]; dsimp only
          have hr1_len3 : (r - 1#64).toNat < ws3'.length := by rw [hr1_eq, hlen3']; pruned_omega
          have hip0_eq : (l + 1#64 - 1#64).toNat = l.toNat := by
            have hl1 : (l + 1#64).toNat = l.toNat + 1 := by bv_arith
            rw [bv64_sub_off_toNat 1 (by decide) (by rw [hl1]; pruned_omega), hl1]; pruned_omega
          refine qs_add_imm 1#64 <| qs_sub_imm 1#64 <| qs_sub_imm 1#64 <|
            bv_load_u32 (sm_ws1 hm3') hr1_len3 ?_
          refine wp_join_group (ts := [i32, i64, i64])
            (fun (_, ipB, _) mB => ∃ wsB, l.toNat + 1 ≤ ipB.toNat ∧ ipB.toNat ≤ r.toNat - 1 ∧
              wsB.length = ws1.length ∧ TransCandsSubset ws1 wsB n.toNat ∧
              SortMem5 hp h wsB ws2L fl sc qs R mB)
            (fun _ ⟨_, ipB, _, ⟨⟩⟩ mB ⟨wsB, hl1_ipB, hipB_r1, hlenB, hsubB, hmB⟩ => by
              rw [Blocks.get_here]
              exact qs_part_post_wp hok hlr hrn hl1_ipB hipB_r1 hlenB hlen2L hsubB hstkL hmB
                (fun wsA ws2A spA lA rA mA h1 h2 h3 h4 =>
                  hB (wsA, ws2A, spA, lA, rA) mA ⟨h1, h2, h3, h4⟩)
                (fun spN lN rN wsS ws2N mN h1 h2 h3 h4 h5 h6 =>
                  hL (spN, lN, rN, wsS, ws2N) mN h5 ⟨h1, h2, h3, h4, h6⟩))
            fun _ hBp => ?_
          exact qs_part_loop_wp hLess hok hlen3' hsub3'
            (cand_lt_len hsub3' hok.cands_lt_fl hr1_n hr1_len3)
            (cand_lt_len hsub3' hok.cands_lt_sc hr1_n hr1_len3)
            (cand_lt_len hsub3' hok.cands_lt_qs hr1_n hr1_len3) hrn
            (by rw [hip0_eq]; exact Nat.le_refl _)
            (by rw [hip0_eq, hr1_eq]; pruned_omega)
            (by rw [hr1_eq]; pruned_omega)
            (by rw [hr1_eq]; exact Nat.le_refl _)
            ⟨(r - 1#64).toNat, by rw [hip0_eq, hr1_eq]; pruned_omega,
             by rw [hr1_eq]; exact Nat.le_refl _,
             by rw [List.getElem?_eq_getElem hr1_len3, Option.getD_some]
                exact transLessBool_irrefl h fl sc qs _⟩
            hm3' fun wsB tB ipB jpB mB h1 h2 h3 h4 h5 =>
              hBp (tB, ipB, jpB, PUnit.unit) mB ⟨wsB, h1, h2, h3, h4, h5⟩
        · intro B L hB hL; rw [wp_jump]; dsimp only [vals, Arg.val]
          rw [bv_OfNat_eq 64 0, bv_OfNat_eq 64 1]
          exact hL (0#64, 0#64, n - 1#64, ws1, ws2) m0
            ⟨rfl, rfl, TransCandsSubset.refl ws1 n.toNat,
             ⟨rfl, by rw [bv64_zero_toNat, hnm1]; pruned_omega,
              by rw [hnm1]; pruned_omega,
              fun _ hk => by rw [bv64_zero_toNat] at hk; exact absurd hk (Nat.not_lt_zero _),
              by change qsStackSpan ws2 0 + ((n - 1#64).toNat - 0 + 1) ≤ n.toNat
                 rw [hnm1]; simp only [qsStackSpan]; pruned_omega⟩, hm0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
