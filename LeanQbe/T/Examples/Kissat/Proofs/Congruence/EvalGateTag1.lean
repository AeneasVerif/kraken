/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_unit_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_equiv_fold
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_sort_u32
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.MatchHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateAst
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Congruence Gate Re-Evaluation XOR-Gate WP (`EvalGateTag1`)

Proves `ev_tag1_wp` for `evTag1Expr` (XOR gate simplification, parity folding,
deduplication, self-cancellation, unit/equivalence folding, and hash-gate preparation
in `kissat_congruence_eval_gate`).
Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 1. Pure XOR-Fold, Bit0, and Self-Cancellation Semantic Lemmas -/

private theorem t1_bv32_and_not1_lt {x : BitVec 32} {cv : Nat} (hx : x.toNat < 2 * cv) :
    (x &&& ~~~1#32).toNat < 2 * cv := by
  rcases mh_bv32_and_not1_xor_eq x with ⟨h, _⟩ | ⟨h, _⟩
  · omega
  · rw [h, litNeg_eq]; split <;> omega

private theorem t1_take_one {α : Type} (xs : List α) (h0 : 0 < xs.length) :
    xs.take 1 = [xs[0]'h0] := by
  rcases xs with _ | ⟨a, as⟩
  · cases h0
  · rfl

private theorem t1_take_two {α : Type} (xs : List α) (h0 : 0 < xs.length) (h1 : 1 < xs.length) :
    xs.take 2 = [xs[0]'h0, xs[1]'h1] := by
  rcases xs with _ | ⟨a, _ | ⟨b, cs⟩⟩
  · cases h0
  · simp at h1
  · rfl

private theorem t1_xor_bit0_flip_decide (fl x : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    decide ((fl ^^^ (x &&& 1#32)) = 1#32) =
      (decide (fl = 1#32) != decide ((x &&& 1#32) = 1#32)) := by
  rcases hfl with rfl | rfl <;> rcases ev_bv32_and1_eq01 x with h | h <;> simp [h]

private theorem t1_xor_eval_bit0_step (α : Nat → Bool) (fl x : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    (evalLitVal α (x &&& ~~~1#32).toNat != decide ((fl ^^^ (x &&& 1#32)) = 1#32)) =
      (evalLitVal α x.toNat != decide (fl = 1#32)) := by
  rw [ev_xor_bit0_eval, t1_xor_bit0_flip_decide fl x hfl]
  cases evalLitVal α x.toNat <;> cases decide (fl = 1#32) <;>
    cases decide ((x &&& 1#32) = 1#32) <;> rfl

private theorem t1_xor_eval_flip_lhs (α : Nat → Bool) (lhs fl : BitVec 32)
    (hfl : fl = 0#32 ∨ fl = 1#32) :
    evalLitVal α (lhs ^^^ fl).toNat = (evalLitVal α lhs.toNat != decide (fl = 1#32)) := by
  rcases hfl with rfl | rfl
  · simp
  · rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]; simp

private theorem t1_xor_take_set_append (α : Nat → Bool) {xs : List (BitVec 32)} {n : Nat}
    {v : BitVec 32} (hn : n < xs.length) :
    xorEvalList α (((xs.set n v).take (n + 1)).map BitVec.toNat) =
      (xorEvalList α ((xs.take n).map BitVec.toNat) != evalLitVal α v.toNat) := by
  have htake : (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
    apply List.ext_getElem
    · simp [List.length_take]; omega
    · intro j hj1 _
      simp only [List.length_take, List.length_set] at hj1
      by_cases hjn : j = n
      · subst hjn; simp [List.length_take, Nat.min_eq_left (by omega : j ≤ xs.length)]
      · have hj_lt : j < n := by omega
        rw [List.getElem_take, List.getElem_set_ne (by omega),
          List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
  rw [htake, List.map_append, List.map_cons, List.map_nil, xorEvalList_append,
    xorEvalList_cons, xorEvalList_nil, Bool.bne_false]

private theorem t1_xor_dedup_keep (α : Nat → Bool) {tmpd tmps : List (BitVec 32)}
    {ua si na : Nat} (hua : ua < tmpd.length) (hsi : si < na) (hna : na ≤ tmps.length)
    (heval : xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop si).take (na - si)).map BitVec.toNat))) :
    xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α (((tmpd.set ua (tmps[si]'(by omega))).take (ua + 1)).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop (si + 1)).take (na - (si + 1))).map BitVec.toNat)) := by
  rw [t1_xor_take_set_append α hua]
  have hdrop : (tmps.drop si).take (na - si) =
      tmps[si]'(by omega) :: (tmps.drop (si + 1)).take (na - (si + 1)) := by
    rw [show na - si = (na - (si + 1)) + 1 by omega,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
  rw [heval, hdrop, List.map_cons, xorEvalList_cons]
  cases xorEvalList α ((tmpd.take ua).map BitVec.toNat) <;>
    cases evalLitVal α (tmps[si]'(by omega)).toNat <;>
    cases xorEvalList α (((tmps.drop (si + 1)).take (na - (si + 1))).map BitVec.toNat) <;> rfl

private theorem t1_xor_dedup_cancel (α : Nat → Bool) {tmpd tmps : List (BitVec 32)}
    {ua si na : Nat} (hsi1 : si + 1 < na) (hna : na ≤ tmps.length)
    (heq : tmps[si]'(by omega) = tmps[si + 1]'(by omega))
    (heval : xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop si).take (na - si)).map BitVec.toNat))) :
    xorEvalList α ((tmps.take na).map BitVec.toNat) =
      (xorEvalList α ((tmpd.take ua).map BitVec.toNat) !=
        xorEvalList α (((tmps.drop (si + 2)).take (na - (si + 2))).map BitVec.toNat)) := by
  have hdrop : (tmps.drop si).take (na - si) =
      tmps[si]'(by omega) :: tmps[si]'(by omega) ::
        (tmps.drop (si + 2)).take (na - (si + 2)) := by
    rw [show na - si = (na - (si + 2)) + 2 by omega,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, heq]
  rw [heval, hdrop, List.map_cons, List.map_cons, xorEvalList_dedup_adj]

private theorem t1_list_eraseIdx_perm {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      List.Perm xs (xs[i]'hi :: xs.eraseIdx i)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Perm.refl _
  | x :: xs, i + 1, hi => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact ((t1_list_eraseIdx_perm xs i (by simpa using hi)).cons x).trans (List.Perm.swap ..)

private theorem t1_self_cancel_shift_perm {tmp tmps : List (BitVec 32)} {ua si : Nat}
    (hsi : si < ua) (hua : ua ≤ tmp.length) (htl : tmps.length = tmp.length)
    (hhead : ∀ j < si, tmps[j]? = tmp[j]?)
    (hmid : ∀ j, si ≤ j → j < ua - 1 → tmps[j]? = tmp[j + 1]?) :
    List.Perm (tmps.take (ua - 1)) ((tmp.take ua).eraseIdx si) := by
  have hlen1 : (tmps.take (ua - 1)).length = ua - 1 := by
    simp [List.length_take]; omega
  have hlen2 : ((tmp.take ua).eraseIdx si).length = ua - 1 := by
    rw [List.length_eraseIdx, List.length_take, Nat.min_eq_left hua, ite_eq_left hsi]
  have heq : tmps.take (ua - 1) = (tmp.take ua).eraseIdx si := by
    apply List.ext_getElem (hlen1.trans hlen2.symm)
    intro j hj1 _
    have hj_lt : j < ua - 1 := by omega
    rw [List.getElem_take, List.getElem_eraseIdx]; split
    · rename_i hjs; rw [List.getElem_take]
      have h1 := hhead j hjs
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
    · rename_i hjs; have hj_ge : si ≤ j := by omega
      rw [List.getElem_take]
      have h1 := hmid j hj_ge hj_lt
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      exact Option.some.inj h1
  rw [heq]

private theorem t1_self_cancel_eval {F : CNF Nat} {lhs : BitVec 32}
    {tmp tmps : List (BitVec 32)} {ua si : Nat} (hsi : si < ua) (hua : ua ≤ tmp.length)
    (htl : tmps.length = tmp.length)
    (hlhs : ∀ α : Nat → Bool, F.Sat α →
      evalLitVal α lhs.toNat = xorEvalList α ((tmp.take ua).map BitVec.toNat))
    (hs_eq : tmp[si]'(by omega) = (lhs &&& ~~~1#32))
    (hhead : ∀ j < si, tmps[j]? = tmp[j]?)
    (hmid : ∀ j, si ≤ j → j < ua - 1 → tmps[j]? = tmp[j + 1]?) :
    ∀ α : Nat → Bool, F.Sat α →
      xorEvalList α ((tmps.take (ua - 1)).map BitVec.toNat) =
        decide ((lhs &&& 1#32) = 1#32) := by
  intro α hα
  have hperm := (t1_self_cancel_shift_perm hsi hua htl hhead hmid).map BitVec.toNat
  have hsi_t : si < (tmp.take ua).length := by rw [List.length_take]; omega
  have hperm2 := (t1_list_eraseIdx_perm (tmp.take ua) si hsi_t).map BitVec.toNat
  have hget_si : ((tmp.take ua)[si]'hsi_t) = (lhs &&& ~~~1#32) := by
    rw [List.getElem_take]; exact hs_eq
  have hx : xorEvalList α ((tmp.take ua).map BitVec.toNat) =
      (evalLitVal α (lhs &&& ~~~1#32).toNat !=
        xorEvalList α ((tmps.take (ua - 1)).map BitVec.toNat)) := by
    rw [xorEvalList_perm α hperm2, List.map_cons, xorEvalList_cons, hget_si,
      xorEvalList_perm α hperm.symm]
  have hev := hlhs α hα
  rw [hx, ev_xor_bit0_eval] at hev
  cases hl : evalLitVal α lhs.toNat <;>
    cases hs : decide ((lhs &&& 1#32) = 1#32) <;>
    cases xr : xorEvalList α ((tmps.take (ua - 1)).map BitVec.toNat) <;>
    simp_all

private theorem t1_il_step_eval (α : Nat → Bool) {lhs fl r : BitVec 32} {ts rs : List Nat}
    (hfl : fl = 0#32 ∨ fl = 1#32)
    (hev : evalLitVal α lhs.toNat =
      ((xorEvalList α ts != (evalLitVal α r.toNat != xorEvalList α rs)) != decide (fl = 1#32))) :
    evalLitVal α lhs.toNat =
      (((xorEvalList α ts != evalLitVal α (r &&& ~~~1#32).toNat) != xorEvalList α rs) !=
        decide ((fl ^^^ (r &&& 1#32)) = 1#32)) := by
  have hs := t1_xor_eval_bit0_step α fl r hfl
  rw [hev]
  revert hs
  generalize xorEvalList α ts = a; generalize xorEvalList α rs = b
  generalize evalLitVal α r.toNat = c; generalize evalLitVal α (r &&& ~~~1#32).toNat = c'
  generalize decide (fl = 1#32) = d; generalize decide ((fl ^^^ (r &&& 1#32)) = 1#32) = d'
  intro hs
  cases a <;> cases b <;> cases c <;> cases c' <;> cases d <;> cases d' <;> simp_all

private theorem t1_pack_tl_vals {hi0 : FullHdr} {hp : BitVec 64} {vsi0 : ArrVals}
    {tmpl t : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (h' : (Eq (hi0.At hp) ⋆ (array (t := i32) hi0.tmp_lits t ⋆
      array (t := i8) hi0.values vsi0.values) ⋆
      (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values]))
        (vsi0.set .tmp_lits tmpl) ⋆ R)) m') :
    EvHeap hi0 hp (vsi0.set .tmp_lits t) R m' := by
  have h1 : (Eq (hi0.At hp) ⋆ ArrSet hi0 [.tmp_lits, .values] (vsi0.set .tmp_lits t) ⋆
      (ArrSet hi0 (congEvalGateArrs.filter (· ∉ [.tmp_lits, .values]))
        (vsi0.set .tmp_lits tmpl) ⋆ R)) m' := by
    dsimp only [ArrSet.cons, ArrSet.nil, arrAtom]
    rw [Std.ExtHashMap.sep_emp,
      show (vsi0.set .tmp_lits t).tmp_lits = t from rfl,
      show (vsi0.set .tmp_lits t).values = vsi0.values from
        ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vsi0 (by decide) t]
    framecalc using h'
  have hov := ev_overlay_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) rfl h1
  rwa [show cgOverlay [.tmp_lits, .values] (vsi0.set .tmp_lits t)
      (vsi0.set .tmp_lits tmpl) = vsi0.set .tmp_lits t from
    ArrVals.ext fun a => by cases a <;> rfl] at hov

/-! ## 2. Self-Cancellation Sub-Block WP Proof (`ev_tag1_self_cancel_wp`) -/

private abbrev T1Out (maxA : Nat) (F0 : CNF Nat) (F_cur : List (List Nat))
    (g_len g_n ctrl_off ht_off ht_sz : Nat) (scr0 scr_in : List (BitVec 32))
    (h0 : FullHdr) (vs0 : ArrVals) (hp : BitVec 64)
    (gtype lhs : BitVec 32) (R : Mem 64 → Prop) :
    Tup Val [i32, i32, .bool, .bool] → Mem 64 → Prop :=
  fun (htag', har', nh', _, ()) mj => ∃ hj vsj,
    EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
    (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs vsj.tmp_lits) ∧
    EvHeap hj hp vsj R mj

private theorem ev_tag1_self_cancel_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep lhs iw ua : BitVec 32} {J55 : Cont [i32, .bool, .bool, i32]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off)
    (hua_le4 : ua.toNat ≤ 4) (hua_cv : ua.toNat ≤ h0.cur_vars.toNat)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (htmp_lt : ∀ k < ua.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hxor : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs.toNat =
        xorEvalList α ((vsi0.tmp_lits.take ua.toNat).map BitVec.toNat))
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ55 : ∀ iw' (nh' ch' : Bool) har' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true → har' = ua ∧ vs'.tmp_lits = vsi0.tmp_lits) →
      EvHeap h' hp vs' R m' → J55 (iw', nh', ch', har', ()) m') :
    wp Γ Q X (evTag1SelfCancelExpr hp hi0.tmp_lits ctrl64 next_ep lhs iw ua J55) m0 := by
  subst hctrl
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  unfold evTag1SelfCancelExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hua_pos : 0 < ua.toNat := by omega
        refine wp_join_group (ts := [i32, i32])
          (fun (iw', si, ()) msi => msi = m0 ∧ si.toNat ≤ ua.toNat ∧
            (∀ h : si.toNat < ua.toNat,
              vsi0.tmp_lits[si.toNat]'(by omega) = (lhs &&& ~~~1#32))) ?_ ?_
        · rintro _ ⟨iw', si, ⟨⟩⟩ msi ⟨rfl, hsi_le, hsi_eq⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [.bool, .bool, i32])
                (fun (nh', ch', har', ()) mj => ∃ hj vsj,
                  EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0 scr_in h0 hj
                    vs0 vsj ∧
                  (nh' = true → har' = ua ∧ vsj.tmp_lits = vsi0.tmp_lits) ∧
                  EvHeap hj hp vsj R mj)
                (fun _ ⟨nh', ch', har', ⟨⟩⟩ mj ⟨hj, vsj, hokj, hnhj, hmj⟩ => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hJ55 iw' nh' ch' har' hj vsj mj hokj hnhj hmj) ?_
              intro J62 hJ62
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hsi_lt : si.toNat < ua.toNat := by simpa using hc
                    have hsi_eq' : vsi0.tmp_lits[si.toNat]'(by omega) = (lhs &&& ~~~1#32) :=
                      hsi_eq hsi_lt
                    refine wp_loop_inv (ts := [i32])
                      (fun (j, ()) mj => si.toNat ≤ j.toNat ∧ j.toNat ≤ ua.toNat - 1 ∧
                        ∃ tmps : List (BitVec 32), tmps.length = hi0.max_vars.toNat ∧
                          (∀ k < si.toNat, tmps[k]? = vsi0.tmp_lits[k]?) ∧
                          (∀ k, si.toNat ≤ k → k < j.toNat → tmps[k]? = vsi0.tmp_lits[k + 1]?) ∧
                          (∀ k, j.toNat ≤ k → k < ua.toNat → tmps[k]? = vsi0.tmp_lits[k]?) ∧
                          EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R mj)
                      (fun (j, ()) _ => ua.toNat - 1 - j.toNat)
                      (fun _ hJ64 => by
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨Nat.le_refl _, by omega, vsi0.tmp_lits, htmpl0,
                              fun _ _ => rfl, fun _ h1 h2 => by omega, fun _ _ _ => rfl,
                              by rw [show vsi0.set .tmp_lits vsi0.tmp_lits = vsi0 from
                                  ArrVals.ext fun a => by cases a <;> rfl]; exact hm0⟩)
                      (fun _ ⟨j, ⟨⟩⟩ mj ⟨hj_ge, hj_le, tmps, htl_s, hhead, hmid, htail, hmj⟩
                        ih64 => by
                        have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hmj
                        clear hmj
                        change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                          ((vsi0.set .tmp_lits tmps).get .tmp_lits) ⋆
                          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                            (vsi0.set .tmp_lits tmps) ⋆ R)) mj at hm_tl
                        rw [show (vsi0.set .tmp_lits tmps).get .tmp_lits = tmps from
                          ArrVals.get_set_self vsi0 .tmp_lits tmps] at hm_tl
                        have hpack_s : ∀ (t : List (BitVec 32)) {m' : Mem 64},
                            (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits t ⋆
                              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                (vsi0.set .tmp_lits tmps) ⋆ R)) m' →
                            EvHeap hi0 hp (vsi0.set .tmp_lits t) R m' := fun t {m'} h' =>
                          ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := t) (by
                            change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                              ((vsi0.set .tmp_lits t).get .tmp_lits) ⋆
                              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                vsi0 ⋆ R)) m'
                            rw [show (vsi0.set .tmp_lits t).get .tmp_lits = t from
                              ArrVals.get_set_self vsi0 .tmp_lits t]
                            have h_eq : ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                                (vsi0.set .tmp_lits tmps) =
                                ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 :=
                              ArrSet.congr_vals fun a ha =>
                                ArrVals.get_set_ne (a := .tmp_lits) (b := a) vsi0
                                  (by simpa using (List.mem_filter.mp ha).2) tmps
                            rwa [← h_eq])
                        dsimp only [Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                              have hj1_lt : j.toNat + 1 < ua.toNat := by
                                have : (j + 1).toNat < ua.toNat := by simpa using hc
                                omega
                              rw [hj1]; omega
                          · ftactic =>
                              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                              have hj1_lt : j.toNat + 1 < ua.toNat := by
                                have : (j + 1).toNat < ua.toNat := by simpa using hc
                                omega
                              have hj1_s0 : j.toNat + 1 < vsi0.tmp_lits.length := by omega
                              have hld_eq : tmps[j.toNat + 1]'(by omega) =
                                  vsi0.tmp_lits[j.toNat + 1]'hj1_s0 := by
                                have h1 := htail (j.toNat + 1) (by omega) hj1_lt
                                rw [List.getElem?_eq_getElem (by omega),
                                  List.getElem?_eq_getElem hj1_s0] at h1
                                exact Option.some.inj h1
                              rename_i m_new pk' hpk_eq _ hm_new
                              rw [hpk_eq] at hm_new
                              exact ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                                tmps.set j.toNat (vsi0.tmp_lits[j.toNat + 1]'hj1_s0),
                                by simp [htl_s],
                                (fun k hk => by
                                  rw [List.getElem?_set_ne (by omega)]; exact hhead k hk),
                                (fun k hk1 hk2 => by
                                  rw [hj1] at hk2; by_cases hkj : k = j.toNat
                                  · subst hkj; rw [List.getElem?_set_self (by omega),
                                      List.getElem?_eq_getElem hj1_s0]
                                  · rw [List.getElem?_set_ne (by omega)]
                                    exact hmid k hk1 (by omega)),
                                (fun k hk1 hk2 => by
                                  rw [hj1] at hk1; rw [List.getElem?_set_ne (by omega)]
                                  exact htail k (by omega) hk2),
                                hpack_s _ (by
                                  rw [hld_eq] at hm_new
                                  framecalc using hm_new)⟩
                          · ftactic =>
                              have hj_eq : j.toNat = ua.toNat - 1 := by
                                have h1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                                have hnot : ¬ (j + 1).toNat < ua.toNat := by simpa using hc
                                omega
                              rw [hj_eq] at hmid
                              have hok_sc := evCoreOk_tmp hok0 htl_s
                              have hperm_sc := t1_self_cancel_shift_perm hsi_lt (by omega)
                                (htl_s.trans htmpl0.symm) hhead hmid
                              have htmps_lt : ∀ k < ua.toNat - 1,
                                  (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
                                fun k hk => by
                                  have hmem : tmps[k]'(by omega) ∈ tmps.take (ua.toNat - 1) :=
                                    ev_mem_take_of_lt hk (by omega)
                                  have hmem3 : tmps[k]'(by omega) ∈
                                      vsi0.tmp_lits.take ua.toNat :=
                                    List.mem_of_mem_eraseIdx (hperm_sc.mem_iff.mp hmem)
                                  obtain ⟨q, hq, hgq⟩ := ev_lt_take_of_mem hmem3
                                  simp only [Nat.lt_min] at hq
                                  have hlt := htmp_lt q (by omega)
                                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hlt
                                  have h2 := Option.some.inj
                                    ((List.getElem?_eq_getElem (by omega)).symm.trans hgq)
                                  rwa [List.getElem?_eq_getElem (by omega), Option.getD_some, ← h2]
                              have hsc_ev := t1_self_cancel_eval hsi_lt (by omega)
                                (htl_s.trans htmpl0.symm) hxor hsi_eq' hhead hmid
                              have hua_sub1 : (ua - 1#32).toNat = ua.toNat - 1 := by bv_omega
                              have hm_sc := hpack_s tmps hm_tl
                              refine wp_join_group (ts := [.bool, .bool])
                                (fun (nh', ch', ()) mj' => nh' = false ∧ ∃ hj vsj,
                                  EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0
                                    scr_in h0 hj vs0 vsj ∧ EvHeap hj hp vsj R mj') ?_ ?_
                              · rintro _ ⟨nh', ch', ⟨⟩⟩ mj' ⟨hnh, hj, vsj, hokj, hmj'⟩
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨hj, vsj, hokj,
                                      (fun h => absurd (hnh.symm.trans h) (by decide)), hmj'⟩
                              intro J70 hJ70
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rename_i hc_u0 _ _ hm_inc
                                    have hua0 : ua.toNat - 1 = 0 := by
                                      simpa [hua_sub1] using congrArg BitVec.toNat hc_u0
                                    have hls1 : (lhs &&& 1#32) = 1#32 := by
                                      rcases ev_bv32_and1_eq01 lhs with h0' | h1'
                                      · exact absurd h0' (by simpa using hc)
                                      · exact h1'
                                    have huns : (cnfOfClauses F_cur).Unsat :=
                                      CNF.unsat_iff_not_sat.mpr fun α hα => by
                                        have hev := hsc_ev α hα
                                        rw [hua0, List.take_zero, List.map_nil, xorEvalList_nil,
                                          hls1] at hev
                                        cases hev
                                    have hok_inc := evCoreOk_inc hok_sc huns
                                    have h_arr : ArrSet (hi0.set_inconsistent 1#64)
                                        congEvalGateArrs (vsi0.set .tmp_lits tmps) =
                                        ArrSet hi0 congEvalGateArrs (vsi0.set .tmp_lits tmps) :=
                                      ArrSet.congr_hdr rfl
                                    exact hQ2 _ _ _ hok_inc
                                      (hok_sc.1.core.witness.ext_sound.2 huns)
                                      (by rw [h_arr]; framecalc using hm_inc)
                                · ftactic =>
                                    exact ⟨rfl, hi0, vsi0.set .tmp_lits tmps, hok_sc, hm_sc⟩
                                · ftactic =>
                                    refine wp_join_group (ts := [.bool, .bool])
                                      (fun (nh', ch', ()) mj' => nh' = false ∧ ∃ hj vsj,
                                        EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz
                                          scr0 scr_in h0 hj vs0 vsj ∧ EvHeap hj hp vsj R mj')
                                      (fun _ ⟨nh', ch', ⟨⟩⟩ mj' h => by
                                        sym => fsteps_nogrp; ftactic => exact h) ?_
                                    intro J72 hJ72
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hua1 : ua.toNat - 1 = 1 := by
                                            simpa [hua_sub1] using congrArg BitVec.toNat hc
                                          have h0_tmps : 0 < tmps.length := by omega
                                          have h0_lt : (tmps[0]'h0_tmps).toNat <
                                              2 * h0.cur_vars.toNat := by
                                            have h := htmps_lt 0 (by omega)
                                            rwa [List.getElem?_eq_getElem h0_tmps,
                                              Option.getD_some] at h
                                          have hls_eq := ev_bv32_and1_eq01 lhs
                                          have h1ls_eq : (1#32 ^^^ (lhs &&& 1#32)) = 0#32 ∨
                                              (1#32 ^^^ (lhs &&& 1#32)) = 1#32 := by
                                            rcases hls_eq with h0' | h1'
                                            · simp [h0']
                                            · simp [h1']
                                          have hent : (cnfOfClauses F_cur).EntailsClause
                                              (cnfClause [(tmps[0]'h0_tmps ^^^
                                                (1#32 ^^^ (lhs &&& 1#32))).toNat]) := by
                                            refine ev_entails_of_eval fun α hα => ?_
                                            have hev := hsc_ev α hα
                                            rw [hua1, t1_take_one tmps h0_tmps, List.map_singleton,
                                              xorEvalList_cons, xorEvalList_nil,
                                              Bool.bne_false] at hev
                                            rcases hls_eq with h0' | h1'
                                            · rw [h0', show (1#32 ^^^ 0#32 : BitVec 32) = 1#32
                                                from rfl, cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg,
                                                hev, h0']; rfl
                                            · rw [h1', show (1#32 ^^^ 1#32 : BitVec 32) = 0#32
                                                from rfl, BitVec.xor_zero, hev, h1']; rfl
                                          refine ev_unit_wp Γ hUnit hok_sc
                                            (ev_xor1_bit01_lt h0_lt h1ls_eq) hent hm_sc hQ2
                                            fun ch' h' vs' m' _ _ hok' hm' => by
                                              sym => fsteps_nogrp; ftactic => exact ⟨rfl, h', vs',
                                                hok', hm'⟩
                                      · ftactic =>
                                          refine wp_join_group (ts := [.bool, .bool])
                                            (fun (nh', ch', ()) mj' => nh' = false ∧ ∃ hj vsj,
                                              EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off
                                                ht_sz scr0 scr_in h0 hj vs0 vsj ∧
                                              EvHeap hj hp vsj R mj')
                                            (fun _ ⟨nh', ch', ⟨⟩⟩ mj' h => by
                                              sym => fsteps_nogrp; ftactic => exact h) ?_
                                          intro J74 hJ74
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                have hua2 : ua.toNat - 1 = 2 := by
                                                  simpa [hua_sub1] using congrArg BitVec.toNat hc
                                                have h0_tmps : 0 < tmps.length := by omega
                                                have h1_tmps : 1 < tmps.length := by omega
                                                have h0_lt : (tmps[0]'h0_tmps).toNat <
                                                    2 * h0.cur_vars.toNat := by
                                                  have h := htmps_lt 0 (by omega)
                                                  rwa [List.getElem?_eq_getElem h0_tmps,
                                                    Option.getD_some] at h
                                                have hls_eq := ev_bv32_and1_eq01 lhs
                                                have ha0_lt := ev_xor1_bit01_lt h0_lt hls_eq
                                                have ha1_lt : (tmps[1]'h1_tmps).toNat <
                                                    2 * h0.cur_vars.toNat := by
                                                  have h := htmps_lt 1 (by omega)
                                                  rwa [List.getElem?_eq_getElem h1_tmps,
                                                    Option.getD_some] at h
                                                have heqv : LitEquiv (cnfOfClauses F_cur)
                                                    (tmps[0]'h0_tmps ^^^ (lhs &&& 1#32)).toNat
                                                    (tmps[1]'h1_tmps).toNat := by
                                                  refine ev_litEquiv_of_eval fun α hα => ?_
                                                  have hev := hsc_ev α hα
                                                  rw [hua2, t1_take_two tmps h0_tmps h1_tmps,
                                                    List.map_cons, List.map_singleton,
                                                    xorEvalList_pair] at hev
                                                  rcases hls_eq with h0' | h1'
                                                  · rw [h0', BitVec.xor_zero]
                                                    cases h0e : evalLitVal α
                                                        (tmps[0]'h0_tmps).toNat <;>
                                                      cases h1e : evalLitVal α
                                                          (tmps[1]'h1_tmps).toNat <;>
                                                      rw [h0e, h1e, h0'] at hev <;>
                                                      first | rfl | (exfalso; revert hev; decide)
                                                  · rw [h1', cg_bv32_xor1_eq_litNeg,
                                                      evalLitVal_litNeg]
                                                    cases h0e : evalLitVal α
                                                        (tmps[0]'h0_tmps).toNat <;>
                                                      cases h1e : evalLitVal α
                                                          (tmps[1]'h1_tmps).toNat <;>
                                                      rw [h0e, h1e, h1'] at hev <;>
                                                      first | rfl | (exfalso; revert hev; decide)
                                                refine ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl
                                                  hok_sc ha0_lt ha1_lt heqv hm_sc hQ2
                                                  fun ch' h' vs' m' _ hok' hm' => by
                                                    sym => fsteps_nogrp; ftactic => exact ⟨rfl, h',
                                                      vs', hok', hm'⟩
                                            · ftactic =>
                                                exact ⟨rfl, hi0, vsi0.set .tmp_lits tmps,
                                                  hok_sc, hm_sc⟩)
                · ftactic => exact ⟨hi0, vsi0, hok0, fun _ => ⟨rfl, rfl⟩, hm0⟩
        · intro J60 hJ60
          have hua_max : ua.toNat ≤ vsi0.tmp_lits.length := by
            rw [htmpl0]; exact Nat.le_trans (hcv_nat ▸ hua_cv) hcv_le
          refine wp_loop_inv (ts := [i32])
            (fun (k, ()) mk => mk = m0 ∧ k.toNat ≤ ua.toNat ∧
              ∀ j < k.toNat, vsi0.tmp_lits[j]?.getD 0#32 ≠ (lhs &&& ~~~1#32))
            (fun (k, ()) _ => ua.toNat - k.toNat)
            (fun _ _ => by
              sym => fsteps_nogrp; ftactic => exact ⟨rfl, Nat.zero_le _,
                fun _ h => absurd h (Nat.not_lt_zero _)⟩)
            (fun _ ⟨k, ⟨⟩⟩ mk ⟨hm_eq, hk_le, hne⟩ ihk => by
              subst mk
              have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm0
              change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits vsi0.tmp_lits ⋆
                (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)) m0 at hm_tl
              dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hc_k
                    have hk_lt : k.toNat < ua.toNat := by simpa using hc_k
                    exact ⟨rfl, hk_le, fun _ => by simpa using hc⟩
                · ftactic =>
                    rename_i hc_k
                    have hk_lt : k.toNat < ua.toNat := by simpa using hc_k
                    have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                    rw [hk1]; omega
                · ftactic =>
                    rename_i hc_k
                    have hk_lt : k.toNat < ua.toNat := by simpa using hc_k
                    have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                    exact ⟨rfl, by rw [hk1]; omega, fun j hj => by
                      rw [hk1] at hj
                      by_cases hjk : j = k.toNat
                      · subst hjk
                        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                        simpa using hc
                      · exact hne j (by omega)⟩
                · ftactic =>
                    exact ⟨rfl, Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩)
    · ftactic => exact hJ55 iw true false ua hi0 vsi0 m0 hok0 (fun _ => ⟨rfl, rfl⟩) hm0

/-! ## 3. Canonical XOR-Gate WP Theorem (`ev_tag1_wp`) -/

private def evTag1PostDedupAst {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off ld5 ld7 : V i64) (next_ep p19 p21 v49 p52 p53 : V i32)
    (J39 : L [i32, i32, i32, i32, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[i32, .bool, .bool, i32]]) (fun (_J55, ()) => .cons (fun (p56, (p57, (p58,
    (p59, ())))) =>
  .group (sig := [[i32, .bool, .bool]]) (fun (_J60, ()) => .cons (fun (p61, (p62, (p63, ()))) =>
  .jump J39 (.var v49, (.var p56, (.var p21, (.var p61, (.var p62, (.var p63, ()))))))
  ) .nil) fun (J60, ()) => .jnz (.var p57) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J61, ()) => .cons (fun (p62, (p63, (p64, ()))) =>
  .jump J60 (.var p62, (.var p63, (.var p64, ()))) ) .nil) fun (J61, ()) =>
  evCmp32 .eq (.var p59) (.imm 0) fun v62 => .jnz (.var v62) (
  evL2 (.xor i32) (.var v49) (.imm 1) fun v63 => evUnitExpr h v63 next_ep (.var p58) (fun p67 =>
  .jump J61 (.var p19, (.imm false, (.var p67, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J63, ()) => .cons (fun (p64, (p65, (p66, ()))) =>
  .jump J61 (.var p64, (.var p65, (.var p66, ()))) ) .nil) fun (J63, ()) =>
  evCmp32 .eq (.var p59) (.imm 1) fun v64 => .jnz (.var v64) ( evLdK32 ld5 0 fun ld68 =>
  evEquivEnq2Expr h ctrl_off v49 ld68 next_ep (.var p58) (fun p72 =>
  .jump J63 (.var p19, (.imm false, (.var p72, ()))) ) ) (
  .group (sig := [[i32, .bool, .bool]]) (fun (_J65, ()) => .cons (fun (p66, (p67, (p68, ()))) =>
  .jump J63 (.var p66, (.var p67, (.var p68, ()))) ) .nil) fun (J65, ()) =>
  evCmp32 .eq (.var p59) (.imm 2) fun v66 => .jnz (.var v66) ( evLd8 ld7 v49 fun ld69 =>
  evSgn0 .ne ld69 fun v73 => .jnz (.var v73) (
  .group (sig := [[i32]]) (fun (_J74, ()) => .cons (fun (p75, ()) => evLdK32 ld5 1 fun ld79 =>
  evEquivEnq2Expr h ctrl_off p75 ld79 next_ep (.var p58) (fun p83 =>
  .jump J65 (.var p19, (.imm false, (.var p83, ()))) ) ) .nil) fun (J74, ()) =>
  evLd8 ld7 v49 fun ld77 => evSgn0 .sgt ld77 fun v81 => .jnz (.var v81) (
  evLdK32 ld5 0 fun ld85 => evL2 (.xor i32) (.var ld85) (.imm 1) fun v86 =>
  .jump J74 (.var v86, ()) ) ( evLdK32 ld5 0 fun ld85 => .jump J74 (.var ld85, ()) ) ) (
  .jump J65 (.var p59, (.var p57, (.var p58, ()))) ) ) (
  .jump J65 (.var p59, (.var p57, (.var p58, ()))) ) ) ) ) (
  .jump J60 (.var p19, (.var p57, (.var p58, ()))) ) ) .nil) fun (J55, ()) =>
  evTag1SelfCancelExpr h ld5 ctrl_off next_ep v49 p52 p53 J55

private theorem ev_tag1_post_dedup_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 : BitVec 64} {md : Mem 64}
    {next_ep arity gtype lhs1 iw ua : BitVec 32} {tmpd : List (BitVec 32)}
    {J39 : Cont [i32, i32, i32, i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 1#32)
    (_har_cv : arity.toNat ≤ h0.cur_vars.toNat) (hua_le4 : ua.toNat ≤ 4)
    (hua_cv : ua.toNat ≤ h0.cur_vars.toNat) (hua_max : ua.toNat ≤ maxA)
    (hlhs1_lt : lhs1.toNat < 2 * h0.cur_vars.toNat)
    (htl_d : tmpd.length = hi0.max_vars.toNat)
    (hlt_d : ∀ k < ua.toNat, (tmpd[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hev_tmpd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs1.toNat = xorEvalList α ((tmpd.take ua.toNat).map BitVec.toNat))
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hmd : EvHeap hi0 hp (vsi0.set .tmp_lits tmpd) R md)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ39 : ∀ iw' har' nh' ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs1 vs'.tmp_lits) →
      EvHeap h' hp vs' R m' → J39 (lhs1, iw', gtype, har', nh', ch', ()) m') :
    wp Γ Q X (evTag1PostDedupAst hp ctrl64 hi0.tmp_lits hi0.values next_ep arity gtype lhs1 iw ua
      J39) md := by
  subst hctrl
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat :=
    congrArg BitVec.toNat hok0.1.hdr.cur_vars.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have hua_tl : ua.toNat ≤ tmpd.length := by rw [htl_d]; omega
  have hok_d := evCoreOk_tmp hok0 htl_d
  let P_j60 : Tup Val [i32, .bool, .bool] → Mem 64 → Prop :=
    fun (har', nh', _, ()) mj => ∃ hj vsj,
      EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
      (nh' = true →
        EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs1 vsj.tmp_lits) ∧
      EvHeap hj hp vsj R mj
  unfold evTag1PostDedupAst
  refine wp_join_group (ts := [i32, .bool, .bool, i32])
    (fun (iw', nh', ch', har', ()) mj => ∃ hj vsj,
      EvCoreOk maxA F0 F_cur g_len g_n ctrl64.toNat ht_off ht_sz scr0 scr_in h0 hj vs0 vsj ∧
      (nh' = true → har' = ua ∧ vsj.tmp_lits = tmpd) ∧ EvHeap hj hp vsj R mj) ?_ ?_
  · rintro _ ⟨iw', nh', ch', har', ⟨⟩⟩ mj ⟨hj, vsj, hokj, hnhj, hmj⟩
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group (ts := [i32, .bool, .bool]) P_j60 ?_ ?_
        · rintro _ ⟨har', nh', ch', ⟨⟩⟩ mj' ⟨hj', vsj', hokj', hgj', hmj'⟩
          dsimp only [Blocks.get]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJ39 iw' har' nh' ch' hj' vsj' mj' hokj' hgj' hmj'
        · intro J60 hJ60
          sym =>
            fsteps_nogrp
            · ftactic =>
              obtain ⟨hnh_u, htmp_u⟩ := hnhj hc
              subst har'
              refine wp_join_group (ts := [i32, .bool, .bool]) P_j60
                (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj' h => by
                  dsimp only [Blocks.get]; sym => fsteps_nogrp) ?_
              intro J61 hJ61
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hua0 : ua.toNat = 0 := by rw [hc]; rfl
                    have hent : (cnfOfClauses F_cur).EntailsClause
                        (cnfClause [(lhs1 ^^^ 1#32).toNat]) :=
                      ev_entails_of_eval fun α hα => by
                        have h := hev_tmpd α hα
                        rw [hua0, List.take_zero, List.map_nil, xorEvalList_nil] at h
                        rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg, h]; rfl
                    refine ev_unit_wp Γ hUnit hokj (ev_bv32_xor1_lt_cv hlhs1_lt)
                      hent hmj hQ2 fun ch'' h' vs' m' _ _ hok' hm' => by
                        sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                          (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                · ftactic =>
                    refine wp_join_group (ts := [i32, .bool, .bool]) P_j60
                      (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj' h => by
                        sym => fsteps_nogrp) ?_
                    intro J63 hJ63
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hua1 : ua.toNat = 1 := by rw [hc]; rfl
                          have hm_tl' := ev_carve_single_heap (a := .tmp_lits) (by decide) hmj
                          clear hmj
                          have h0_tm : 0 < vsj.tmp_lits.length := by rw [htmp_u, htl_d]; omega
                          have h0_d : 0 < tmpd.length := by omega
                          have h0_eq : vsj.tmp_lits[0]'h0_tm = tmpd[0]'h0_d := by
                            simp only [htmp_u]
                          have h0_lt : (tmpd[0]'h0_d).toNat < 2 * h0.cur_vars.toNat := by
                            have h := hlt_d 0 (by omega)
                            rwa [List.getElem?_eq_getElem h0_d, Option.getD_some] at h
                          have heqv : LitEquiv (cnfOfClauses F_cur) lhs1.toNat
                              (tmpd[0]'h0_d).toNat := by
                            refine ev_litEquiv_of_eval fun α hα => ?_
                            have h := hev_tmpd α hα
                            rwa [hua1, t1_take_one tmpd h0_d, List.map_singleton,
                              xorEvalList_cons, xorEvalList_nil, Bool.bne_false] at h
                          have htk_j : hj.tmp_lits = hi0.tmp_lits :=
                            congrArg FullHdrCfg.tmp_lits
                              (hok0.1.hdr.cfg.symm.trans hokj.1.hdr.cfg)
                          change hj.tmp_lits = hi0.tmp_lits at htk_j
                          change (Eq (hj.At hp) ⋆ array (t := i32) hj.tmp_lits vsj.tmp_lits ⋆
                            (ArrSet hj (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsj ⋆ R)) mj
                            at hm_tl'
                          rw [htk_j] at hm_tl'
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [← htk_j] at hm_tl'
                              have hmj_p := ev_pack_single_heap (a := .tmp_lits) (by decide)
                                (by simpa only [arrAtom] using hm_tl')
                              clear hm_tl'
                              rw [← h0_eq] at h0_lt heqv
                              exact ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hokj hlhs1_lt
                                h0_lt heqv hmj_p hQ2 fun ch'' h' vs' m' _ hok' hm' => by
                                  sym => fsteps_nogrp; ftactic => exact ⟨h', vs', hok',
                                    (fun h => False.elim (Bool.noConfusion h)), hm'⟩
                      · ftactic =>
                          refine wp_join_group (ts := [i32, .bool, .bool]) P_j60
                            (fun _ ⟨har', nh', ch', ⟨⟩⟩ mj' h => by
                              sym => fsteps_nogrp) ?_
                          intro J65 hJ65
                          have hm_vl := ev_carve_single_heap (a := .values) (by decide) hmj
                          clear hmj
                          have hvl_j : hj.values = hi0.values :=
                            congrArg FullHdrCfg.values (hok0.1.hdr.cfg.symm.trans hokj.1.hdr.cfg)
                          change hj.values = hi0.values at hvl_j
                          change (Eq (hj.At hp) ⋆ array (t := i8) hj.values vsj.values ⋆
                            (ArrSet hj (congEvalGateArrs.filter (· ≠ .values)) vsj ⋆ R)) mj
                            at hm_vl
                          rw [hvl_j] at hm_vl
                          have hvl_len : vsj.values.length = 2 * hj.max_vars.toNat :=
                            hokj.1.arr_lens .values (by decide)
                          have hcv_j := hokj.1.hdr.cur_vars
                          have hcv_j_eq : hj.cur_vars.toNat = h0.cur_vars.toNat :=
                            congrArg BitVec.toNat hcv_j
                          have hcv_j_le : hj.cur_vars.toNat ≤ hj.max_vars.toNat :=
                            hokj.1.core.bounds.cur_vars_le
                          have hl_v : lhs1.toNat < vsj.values.length := by omega
                          have hl_z : (BitVec.setWidth 64 lhs1).toNat < vsj.values.length := by
                            bv_omega
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hua2 : ua.toNat = 2 := by bv_omega
                                have hmj_p := ev_pack_single_heap (a := .values) (by decide)
                                  (by rw [← hvl_j] at hm_vl; simpa only [arrAtom] using hm_vl)
                                have h0_tm : 0 < vsj.tmp_lits.length := by
                                  rw [htmp_u, htl_d]; omega
                                have h1_tm : 1 < vsj.tmp_lits.length := by
                                  rw [htmp_u, htl_d]; omega
                                have h0_d : 0 < tmpd.length := by omega
                                have h1_d : 1 < tmpd.length := by omega
                                have h0_eq : vsj.tmp_lits[0]'h0_tm = tmpd[0]'h0_d := by
                                  simp only [htmp_u]
                                have h1_eq : vsj.tmp_lits[1]'h1_tm = tmpd[1]'h1_d := by
                                  simp only [htmp_u]
                                have h0_lt : (tmpd[0]'h0_d).toNat < 2 * h0.cur_vars.toNat := by
                                  have h := hlt_d 0 (by omega)
                                  rwa [List.getElem?_eq_getElem h0_d, Option.getD_some] at h
                                have h1_lt : (tmpd[1]'h1_d).toNat < 2 * h0.cur_vars.toNat := by
                                  have h := hlt_d 1 (by omega)
                                  rwa [List.getElem?_eq_getElem h1_d, Option.getD_some] at h
                                have hvs_j := cg_congValsSound_of_core hokj.1.core.witness
                                  hokj.1.core.cur_level_zero
                                have hdom_j := (hcv_j ▸ hvs_j).domain lhs1.toNat hlhs1_lt
                                refine wp_join_group (ts := [i32])
                                  (fun (nl0, ()) m74 => m74 = mj ∧
                                    nl0.toNat < 2 * h0.cur_vars.toNat ∧
                                    LitEquiv (cnfOfClauses F_cur) nl0.toNat
                                      (tmpd[1]'h1_d).toNat) ?_ ?_
                                · rintro _ ⟨nl0, ⟨⟩⟩ m74 ⟨rfl, hnl0_lt, heqv⟩
                                  have hm_tl' := ev_carve_single_heap (a := .tmp_lits)
                                    (by decide) hmj_p
                                  have htk_j : hj.tmp_lits = hi0.tmp_lits :=
                                    congrArg FullHdrCfg.tmp_lits
                                      (hok0.1.hdr.cfg.symm.trans hokj.1.hdr.cfg)
                                  change hj.tmp_lits = hi0.tmp_lits at htk_j
                                  change (Eq (hj.At hp) ⋆ array (t := i32) hj.tmp_lits
                                    vsj.tmp_lits ⋆ (ArrSet hj (congEvalGateArrs.filter
                                      (· ≠ .tmp_lits)) vsj ⋆ R)) m74 at hm_tl'
                                  rw [htk_j] at hm_tl'
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [← htk_j] at hm_tl'
                                      have hmj_p' := ev_pack_single_heap (a := .tmp_lits)
                                        (by decide) (by simpa only [arrAtom] using hm_tl')
                                      clear hm_tl'
                                      rw [← h1_eq] at h1_lt heqv
                                      exact ev_equiv_enq2_wp Γ hEquiv hEnq hg_ht rfl hokj
                                        hnl0_lt h1_lt heqv hmj_p' hQ2
                                        fun ch'' h' vs' m' _ hok' hm' => by
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact ⟨h', vs', hok',
                                                (fun h => False.elim (Bool.noConfusion h)),
                                                hm'⟩
                                intro J74 hJ74
                                have hm_tv := ev_carve_single_heap (a := .tmp_lits)
                                  (by decide) hmj_p
                                clear hmj_p
                                have htk_j : hj.tmp_lits = hi0.tmp_lits :=
                                  congrArg FullHdrCfg.tmp_lits
                                    (hok0.1.hdr.cfg.symm.trans hokj.1.hdr.cfg)
                                change hj.tmp_lits = hi0.tmp_lits at htk_j
                                change (Eq (hj.At hp) ⋆ array (t := i32) hj.tmp_lits vsj.tmp_lits
                                  ⋆ (ArrSet hj (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsj ⋆
                                    R)) mj at hm_tv
                                rw [htk_j] at hm_tv
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hv_sgt : (0#32 : BitVec 32).slt
                                          ((vsj.values[lhs1.toNat]'hl_v).signExtend 32) = true :=
                                        by simpa using hc
                                      have hv1 : vsj.values[lhs1.toNat]?.getD 0#8 = 1#8 := by
                                        rw [List.getElem?_eq_getElem hl_v, Option.getD_some]
                                        rcases show vsj.values[lhs1.toNat]'hl_v = 0#8 ∨
                                            vsj.values[lhs1.toNat]'hl_v = 1#8 ∨
                                            vsj.values[lhs1.toNat]'hl_v = 0xFF#8 by
                                          simpa [List.getElem?_eq_getElem hl_v] using hdom_j with
                                          hd | hd | hd <;> rw [hd] at hv_sgt ⊢ <;>
                                          first | rfl | exact absurd hv_sgt (by decide)
                                      have heqv0 : LitEquiv (cnfOfClauses F_cur)
                                          (tmpd[0]'h0_d ^^^ 1#32).toNat (tmpd[1]'h1_d).toNat := by
                                        refine ev_litEquiv_of_eval fun α hα => ?_
                                        have h := hev_tmpd α hα
                                        have hl_t := cg_entails_eval_true
                                          ((hcv_j ▸ hvs_j).true_sound lhs1.toNat hlhs1_lt hv1) hα
                                        rw [hua2, t1_take_two tmpd h0_d h1_d, List.map_cons,
                                          List.map_singleton, xorEvalList_pair, hl_t] at h
                                        rw [cg_bv32_xor1_eq_litNeg, evalLitVal_litNeg]
                                        cases h0e : evalLitVal α (tmpd[0]'h0_d).toNat <;>
                                          cases h1e : evalLitVal α (tmpd[1]'h1_d).toNat <;>
                                          rw [h0e, h1e] at h <;>
                                          first | rfl | (exfalso; revert h; decide)
                                      rw [h0_eq]
                                      exact ⟨rfl, ev_bv32_xor1_lt_cv h0_lt, heqv0⟩
                                  · ftactic =>
                                      rename_i _ hc_ne0
                                      have hv_ne0 : (vsj.values[lhs1.toNat]'hl_v).signExtend 32 ≠
                                          0#32 := hc_ne0
                                      have hv_nsgt : (0#32 : BitVec 32).slt
                                          ((vsj.values[lhs1.toNat]'hl_v).signExtend 32) =
                                          false := by simpa using hc
                                      have hvff : vsj.values[lhs1.toNat]?.getD 0#8 = 0xFF#8 := by
                                        rw [List.getElem?_eq_getElem hl_v, Option.getD_some]
                                        rcases show vsj.values[lhs1.toNat]'hl_v = 0#8 ∨
                                            vsj.values[lhs1.toNat]'hl_v = 1#8 ∨
                                            vsj.values[lhs1.toNat]'hl_v = 0xFF#8 by
                                          simpa [List.getElem?_eq_getElem hl_v] using hdom_j with
                                          hd | hd | hd <;> rw [hd] at hv_ne0 hv_nsgt ⊢ <;>
                                          first | rfl | exact absurd rfl hv_ne0 |
                                            exact absurd hv_nsgt (by decide)
                                      have heqv0 : LitEquiv (cnfOfClauses F_cur)
                                          (tmpd[0]'h0_d).toNat (tmpd[1]'h1_d).toNat := by
                                        refine ev_litEquiv_of_eval fun α hα => ?_
                                        have h := hev_tmpd α hα
                                        have hl_f := cg_entails_neg_eval_false
                                          ((hcv_j ▸ hvs_j).false_sound lhs1.toNat hlhs1_lt hvff)
                                          hα
                                        rw [hua2, t1_take_two tmpd h0_d h1_d, List.map_cons,
                                          List.map_singleton, xorEvalList_pair, hl_f] at h
                                        cases h0e : evalLitVal α (tmpd[0]'h0_d).toNat <;>
                                          cases h1e : evalLitVal α (tmpd[1]'h1_d).toNat <;>
                                          rw [h0e, h1e] at h <;>
                                          first | rfl | (exfalso; revert h; decide)
                                      rw [h0_eq]
                                      exact ⟨rfl, h0_lt, heqv0⟩
                            · ftactic =>
                                rename_i hne0 hne1 _
                                have hmj_p := ev_pack_single_heap (a := .values) (by decide)
                                  (by rw [← hvl_j] at hm_vl; simpa only [arrAtom] using hm_vl)
                                exact ⟨hj, vsj, hokj, fun _ => ⟨hlhs1_lt, hua_cv, hua_max,
                                  (by bv_omega), by rw [htmp_u]; exact hlt_d, Or.inl rfl,
                                  fun h => absurd (hgtype.symm.trans h) (by decide),
                                  fun _ => ⟨hua_le4, by rw [htmp_u]; exact hev_tmpd⟩,
                                  fun h => absurd (hgtype.symm.trans h) (by decide),
                                  Or.inr (Or.inl hgtype)⟩, hmj_p⟩
                            · ftactic =>
                                rename_i hne0 hne1 hne2
                                have hmj_p := ev_pack_single_heap (a := .values) (by decide)
                                  (by rw [← hvl_j] at hm_vl; simpa only [arrAtom] using hm_vl)
                                exact ⟨hj, vsj, hokj, fun _ => ⟨hlhs1_lt, hua_cv, hua_max,
                                  (by bv_omega), by rw [htmp_u]; exact hlt_d, Or.inl rfl,
                                  fun h => absurd (hgtype.symm.trans h) (by decide),
                                  fun _ => ⟨hua_le4, by rw [htmp_u]; exact hev_tmpd⟩,
                                  fun h => absurd (hgtype.symm.trans h) (by decide),
                                  Or.inr (Or.inl hgtype)⟩, hmj_p⟩
            · ftactic =>
                exact ⟨hj, vsj, hokj, (fun h => absurd (hc.symm.trans h) (by decide)), hmj⟩
  · intro J55 hJ55
    exact ev_tag1_self_cancel_wp Γ hUnit hEquiv hEnq hg_ht rfl hua_le4 hua_cv hlhs1_lt hlt_d
      hev_tmpd hok_d hmd hQ2 fun iw' nh' ch' har' h' vs' m' hok' hnh' hm' =>
        hJ55 (iw', nh', ch', har', ()) m' ⟨h', vs', hok', hnh', hm'⟩

private def evTag1DedupAst {V : Ty → Type} {L : List Ty → Type}
    (h ctrl_off ld5 ld7 : V i64) (next_ep p19 p21 v49 p47 : V i32)
    (J39 : L [i32, i32, i32, i32, .bool, .bool]) : Expr V L [i64] :=
  .group (sig := [[]]) (fun (_J50, ()) => .cons (fun () =>
  .group (sig := [[i32, i32]]) (fun (J51, ()) => .cons (fun (p52, (p53, ())) =>
  evCmp32 .ult (.var p52) (.var p47) fun v54 => .jnz (.var v54) (
  .group (sig := [[i32, i32]]) (fun (_J55, ()) => .cons (fun (p56, (p57, ())) =>
  .jump J51 (.var p56, (.var p57, ())) ) .nil) fun (J55, ()) =>
  .group (sig := [[]]) (fun (_J56, ()) => .cons (fun () =>
  .let_ ⟨.zext 32 64, (.var p53, ())⟩ fun (v57, ()) =>
  evL2 (.mul i64) (.var v57) (.imm 4) fun v58 => evL2 (.add i64) (.var ld5) (.var v58) fun v59 =>
  evLd32 ld5 p52 fun ld63 => .store (t := i32) (.var ld63) (.var v59) (
  evL2 (.add i32) (.var p53) (.imm 1) fun v64 => evL2 (.add i32) (.var p52) (.imm 1) fun v65 =>
  .jump J55 (.var v65, (.var v64, ()))) ) .nil) fun (J56, ()) =>
  evL2 (.add i32) (.var p52) (.imm 1) fun v57 => evCmp32 .ult (.var v57) (.var p47) fun v58 =>
  .jnz (.var v58) ( evLd32 ld5 p52 fun ld62 => evL2 (.add i32) (.var p52) (.imm 1) fun v63 =>
  evLd32 ld5 v63 fun ld67 => evCmp32 .eq (.var ld62) (.var ld67) fun v68 => .jnz (.var v68) (
  evL2 (.add i32) (.var p52) (.imm 2) fun v69 => .jump J55 (.var v69, (.var p53, ())) ) (
  .jump J56 () ) ) ( .jump J56 () ) ) (
  evTag1PostDedupAst h ctrl_off ld5 ld7 next_ep p19 p21 v49 p52 p53 J39 )
  ) .nil) fun (J51, ()) => .jump J51 (.imm 0, (.imm 0, ())) ) .nil) fun (J50, ()) =>
  evCmp32 .ugt (.var p47) (.imm 1) fun v51 => .jnz (.var v51) (
  .call "kissat_sort_u32" (as := [i64, i32]) (bs := []) (.var ld5, (.var p47, ())) fun () =>
  .jump J50 () ) ( .jump J50 () )

private theorem ev_tag1_dedup_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 : BitVec 64} {m1 : Mem 64}
    {next_ep arity gtype lhs1 na : BitVec 32} {tmps : List (BitVec 32)}
    {J39 : Cont [i32, i32, i32, i32, .bool, .bool]}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off) (hgtype : gtype = 1#32)
    (har_ge2 : 2 ≤ arity.toNat) (har_le4 : arity.toNat ≤ 4)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hna_le : na.toNat ≤ arity.toNat) (hlhs1_lt : lhs1.toNat < 2 * h0.cur_vars.toNat)
    (htl_s : tmps.length = hi0.max_vars.toNat)
    (htmp_s_lt : ∀ k < na.toNat, (tmps[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (hxor1 : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      evalLitVal α lhs1.toNat = xorEvalList α ((tmps.take na.toNat).map BitVec.toNat))
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hm1 : EvHeap hi0 hp (vsi0.set .tmp_lits tmps) R m1)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ39 : ∀ iw' har' nh' ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype gtype har' lhs1 vs'.tmp_lits) →
      EvHeap h' hp vs' R m' → J39 (lhs1, iw', gtype, har', nh', ch', ()) m') :
    wp Γ Q X (evTag1DedupAst hp ctrl64 hi0.tmp_lits hi0.values next_ep arity gtype lhs1 na J39)
      m1 := by
  subst hctrl
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  unfold evTag1DedupAst
  refine wp_join_group (ts := [])
    (fun () ms => ∃ t_s : List (BitVec 32), t_s.length = hi0.max_vars.toNat ∧
      (∀ k < na.toNat, (t_s[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
      (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
        evalLitVal α lhs1.toNat = xorEvalList α ((t_s.take na.toNat).map BitVec.toNat)) ∧
      EvHeap hi0 hp (vsi0.set .tmp_lits t_s) R ms) ?_ ?_
  · rintro _ ⟨⟩ ms ⟨t_s, htl_ts, hlt_ts, hxor_s, hms⟩
    refine wp_loop_inv (ts := [i32, i32])
      (fun (si, ua, ()) md => si.toNat ≤ na.toNat ∧ ua.toNat ≤ si.toNat ∧
        ∃ tmpd : List (BitVec 32), tmpd.length = hi0.max_vars.toNat ∧
          (∀ j, si.toNat ≤ j → j < na.toNat → tmpd[j]? = t_s[j]?) ∧
          (∀ k < ua.toNat, (tmpd[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
          (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
            xorEvalList α ((t_s.take na.toNat).map BitVec.toNat) =
              (xorEvalList α ((tmpd.take ua.toNat).map BitVec.toNat) !=
                xorEvalList α (((t_s.drop si.toNat).take (na.toNat - si.toNat)).map
                  BitVec.toNat))) ∧
          EvHeap hi0 hp (vsi0.set .tmp_lits tmpd) R md)
      (fun (si, _) _ => na.toNat - si.toNat)
      (fun _ _ => by
        sym =>
          fsteps_nogrp
          ftactic =>
            exact ⟨Nat.zero_le _, Nat.zero_le _, t_s, htl_ts,
              fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
              fun _ _ => by simp [xorEvalList_nil, Bool.false_bne], hms⟩)
      (fun _ ⟨si, ua, ⟨⟩⟩ md ⟨hsi_le, hua_le, tmpd, htl_d, htail_d, hlt_d, hev_d, hmd⟩
        ih => by
        have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hmd
        clear hmd
        change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
          ((vsi0.set .tmp_lits tmpd).get .tmp_lits) ⋆
          (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) (vsi0.set .tmp_lits tmpd) ⋆ R))
          md at hm_tl
        rw [show (vsi0.set .tmp_lits tmpd).get .tmp_lits = tmpd from
          ArrVals.get_set_self vsi0 .tmp_lits tmpd] at hm_tl
        have hpack_d : ∀ (t : List (BitVec 32)) {m' : Mem 64},
            (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits t ⋆
              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                (vsi0.set .tmp_lits tmpd) ⋆ R)) m' →
            EvHeap hi0 hp (vsi0.set .tmp_lits t) R m' := fun t {m'} h' =>
          ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := t) (by
            change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
              ((vsi0.set .tmp_lits t).get .tmp_lits) ⋆
              (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)) m'
            rw [show (vsi0.set .tmp_lits t).get .tmp_lits = t from
              ArrVals.get_set_self vsi0 .tmp_lits t]
            have h_eq : ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                (vsi0.set .tmp_lits tmpd) =
                ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 :=
              ArrSet.congr_vals fun a ha =>
                ArrVals.get_set_ne (a := .tmp_lits) (b := a) vsi0
                  (by simpa using (List.mem_filter.mp ha).2) tmpd
            rwa [← h_eq])
        dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hsi_lt : si.toNat < na.toNat := by simpa using hc
              have hsi_ts : si.toNat < t_s.length := by omega
              have hsi_d : si.toNat < tmpd.length := by omega
              have hua_d : ua.toNat < tmpd.length := by omega
              have hcur_d : tmpd[si.toNat]'hsi_d = t_s[si.toNat]'hsi_ts := by
                have h1 := (htail_d si.toNat (Nat.le_refl _) hsi_lt).trans
                  (List.getElem?_eq_getElem hsi_ts)
                rw [List.getElem?_eq_getElem hsi_d] at h1; exact Option.some.inj h1
              refine wp_join_group (ts := [i32, i32])
                (fun (si', ua', ()) md' => si.toNat < si'.toNat ∧ si'.toNat ≤ na.toNat ∧
                  ua'.toNat ≤ si'.toNat ∧ ∃ t' : List (BitVec 32),
                  t'.length = hi0.max_vars.toNat ∧
                  (∀ j, si'.toNat ≤ j → j < na.toNat → t'[j]? = t_s[j]?) ∧
                  (∀ k < ua'.toNat, (t'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
                  (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                    xorEvalList α ((t_s.take na.toNat).map BitVec.toNat) =
                      (xorEvalList α ((t'.take ua'.toNat).map BitVec.toNat) !=
                        xorEvalList α (((t_s.drop si'.toNat).take
                          (na.toNat - si'.toNat)).map BitVec.toNat))) ∧
                  EvHeap hi0 hp (vsi0.set .tmp_lits t') R md')
                (fun _ ⟨si', ua', ⟨⟩⟩ md' ⟨hgt, hsi', hua', t', htl', htail', hlt', hev',
                    hmd'⟩ =>
                  ih (si', ua', ()) md' (by dsimp only; omega)
                    ⟨hsi', hua', t', htl', htail', hlt', hev', hmd'⟩) ?_
              intro J55 hJ55
              refine wp_join0 (fun md' => md' = md ∧ si.toNat + 1 ≤ na.toNat)
                (fun _ _ ⟨rfl, _⟩ => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hsi1 : (si + 1).toNat = si.toNat + 1 := by bv_omega
                      have hua1 : (ua + 1).toNat = ua.toNat + 1 := by bv_omega
                      rename_i pk' hpk_eq m_new hm_new
                      rw [hpk_eq, hcur_d] at hm_new
                      exact ⟨by rw [hsi1]; omega, by rw [hsi1]; omega,
                        by rw [hsi1, hua1]; omega,
                        tmpd.set ua.toNat (t_s[si.toNat]'hsi_ts), by simp [htl_d],
                        (fun j hj1 hj2 => by
                          rw [hsi1] at hj1; rw [List.getElem?_set_ne (by omega)]
                          exact htail_d j (by omega) hj2),
                        (fun k hk => by
                          rw [hua1] at hk; by_cases hku : k = ua.toNat
                          · subst hku; rw [List.getElem?_set_self hua_d, Option.getD_some]
                            have h1 := hlt_ts si.toNat hsi_lt
                            rwa [List.getElem?_eq_getElem hsi_ts, Option.getD_some] at h1
                          · rw [List.getElem?_set_ne (by omega)]; exact hlt_d k (by omega)),
                        (fun α hα => by
                          rw [hsi1, hua1]
                          exact t1_xor_dedup_keep α hua_d hsi_lt (by omega) (hev_d α hα)),
                        hpack_d _ (by framecalc using hm_new)⟩) ?_
              intro J56 hJ56
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i hc_si hc_s1
                    have hsi1_lt : si.toNat + 1 < na.toNat := by
                      have h1 : (si + 1).toNat = si.toNat + 1 := by bv_omega
                      rw [← h1]; simpa using hc_s1
                    have hsi1_ts : si.toNat + 1 < t_s.length := by omega
                    have hsi1_d : si.toNat + 1 < tmpd.length := by omega
                    have hnx_d : tmpd[si.toNat + 1]'hsi1_d = t_s[si.toNat + 1]'hsi1_ts := by
                      have h1 := (htail_d (si.toNat + 1) (by omega) hsi1_lt).trans
                        (List.getElem?_eq_getElem hsi1_ts)
                      rw [List.getElem?_eq_getElem hsi1_d] at h1; exact Option.some.inj h1
                    have hsi2 : (si + 2).toNat = si.toNat + 2 := by bv_omega
                    have hsi1_eq : (si + 1).toNat = si.toNat + 1 := by bv_omega
                    have heq_ts : t_s[si.toNat]'hsi_ts = t_s[si.toNat + 1]'hsi1_ts := by
                      rw [← hcur_d, ← hnx_d]
                      simpa [hsi1_eq] using hc
                    exact ⟨by rw [hsi2]; omega, by rw [hsi2]; omega, by rw [hsi2]; omega,
                      tmpd, htl_d, (fun j hj1 hj2 => by
                        rw [hsi2] at hj1; exact htail_d j (by omega) hj2),
                      hlt_d, (fun α hα => by
                        rw [hsi2]; exact t1_xor_dedup_cancel α hsi1_lt (by omega) heq_ts
                          (hev_d α hα)),
                      hpack_d tmpd hm_tl⟩
                · ftactic => exact ⟨rfl, by omega⟩
                · ftactic => exact ⟨rfl, by omega⟩
          · ftactic =>
              have hsi_eq : si.toNat = na.toNat := by omega
              have hev_tmpd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                  evalLitVal α lhs1.toNat =
                    xorEvalList α ((tmpd.take ua.toNat).map BitVec.toNat) := fun α hα => by
                have h1 := (hxor_s α hα).trans (hev_d α hα)
                rw [hsi_eq, Nat.sub_self, List.take_zero, List.map_nil, xorEvalList_nil,
                  Bool.bne_false] at h1
                exact h1
              change wp Γ Q X (evTag1PostDedupAst hp ctrl64 hi0.tmp_lits hi0.values next_ep arity
                gtype lhs1 si ua J39) md
              exact ev_tag1_post_dedup_wp Γ hUnit hEquiv hEnq hg_ht rfl hgtype har_cv (by omega)
                (by omega) (by omega) hlhs1_lt htl_d hlt_d hev_tmpd hok0
                (hpack_d tmpd hm_tl) hQ2 hJ39)
  · intro _ hJsort
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hm_tl := ev_carve_single_heap (a := .tmp_lits) (by decide) hm1
          clear hm1
          change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
            ((vsi0.set .tmp_lits tmps).get .tmp_lits) ⋆
            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) (vsi0.set .tmp_lits tmps) ⋆ R))
            m1 at hm_tl
          rw [show (vsi0.set .tmp_lits tmps).get .tmp_lits = tmps from
            ArrVals.get_set_self vsi0 .tmp_lits tmps] at hm_tl
          let R_sort := (Eq (hi0.At hp) ⋆
            (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) (vsi0.set .tmp_lits tmps) ⋆ R))
          c0_hcall hSort
          refine ⟨tmps, R_sort, by omega, by dsimp only [R_sort]; framecalc using hm_tl,
            fun t_s ms htl_ts hperm_ts _ hms => ?_⟩
          have hm_p : EvHeap hi0 hp (vsi0.set .tmp_lits t_s) R ms :=
            ev_set_single_heap (a := .tmp_lits) (by decide) rfl (v := t_s) (by
              dsimp only [R_sort] at hms
              change (Eq (hi0.At hp) ⋆ array (t := i32) hi0.tmp_lits
                ((vsi0.set .tmp_lits t_s).get .tmp_lits) ⋆
                (ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 ⋆ R)) ms
              rw [show (vsi0.set .tmp_lits t_s).get .tmp_lits = t_s from
                ArrVals.get_set_self vsi0 .tmp_lits t_s]
              have h_eq : ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits))
                  (vsi0.set .tmp_lits tmps) =
                  ArrSet hi0 (congEvalGateArrs.filter (· ≠ .tmp_lits)) vsi0 :=
                ArrSet.congr_vals fun a ha =>
                  ArrVals.get_set_ne (a := .tmp_lits) (b := a) vsi0
                    (by simpa using (List.mem_filter.mp ha).2) tmps
              rw [← h_eq]; framecalc using hms)
          have hlt_ts : ∀ k < na.toNat, (t_s[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
            fun k hk => by
              have hmem : t_s[k]'(by omega) ∈ t_s.take na.toNat :=
                ev_mem_take_of_lt hk (by omega)
              obtain ⟨q, hq, hgq⟩ := ev_lt_take_of_mem (hperm_ts.mem_iff.mp hmem)
              simp only [Nat.lt_min] at hq
              have hlt := htmp_s_lt q (by omega)
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hlt
              have h2 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hgq)
              rwa [List.getElem?_eq_getElem (by omega), Option.getD_some, ← h2]
          have hxor_s : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
              evalLitVal α lhs1.toNat =
                xorEvalList α ((t_s.take na.toNat).map BitVec.toNat) := fun α hα => by
            rw [hxor1 α hα]
            exact xorEvalList_perm α (hperm_ts.symm.map BitVec.toNat)
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨t_s, htl_ts.trans htl_s, hlt_ts, hxor_s, hm_p⟩
      · ftactic => exact ⟨tmps, htl_s, htmp_s_lt, hxor1, hm1⟩

public theorem ev_tag1_wp (Γ : Env)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    (hUnit : Γ.Has "kissat_congruence_unit_fold" congUnitFoldSpec)
    (hEquiv : Γ.Has "kissat_congruence_equiv_fold" congEquivFoldSpec)
    (hEnq : Γ.Has "kissat_congruence_enqueue_var" congEnqVarSpec)
    {maxA : Nat} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {g_len g_n ctrl_off ht_off ht_sz : Nat} {scr0 scr_in : List (BitVec 32)}
    {h0 hi0 : FullHdr} {vs0 vsi0 : ArrVals} {hp ctrl64 : BitVec 64} {m0 : Mem 64}
    {next_ep arity gtype lhs lhs0 : BitVec 32}
    {J39 : Cont [i32, i32, i32, i32, .bool, .bool]} {J40 : Cont []}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_ht : g_len ≤ ht_off) (hctrl : ctrl64.toNat = ctrl_off)
    (har_cv : arity.toNat ≤ h0.cur_vars.toNat) (har_max : arity.toNat ≤ maxA)
    (hscr_ge : g_n + 2 + arity.toNat ≤ scr0.length)
    (hlhs_lt : lhs.toNat < 2 * h0.cur_vars.toNat)
    (hlhs_eqv : LitEquiv (cnfOfClauses F_cur) lhs0.toNat lhs.toNat)
    (hxor0 : gtype = 1#32 → 2 ≤ arity.toNat → arity.toNat ≤ 4 →
      XorListGateDef (cnfOfClauses F_cur) lhs0.toNat
        (((scr0.drop (g_n + 2)).take arity.toNat).map BitVec.toNat))
    (htmp_i : ∀ k < arity.toNat, (vsi0.tmp_lits[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat ∧
      LitEquiv (cnfOfClauses F_cur) (scr0[g_n + 2 + k]?.getD 0#32).toNat
        (vsi0.tmp_lits[k]?.getD 0#32).toNat)
    (hok0 : EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 hi0 vs0 vsi0)
    (hm0 : EvHeap hi0 hp vsi0 R m0)
    (hQ2 : ∀ h' vs' m', EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz
      scr0 scr_in h0 h' vs0 vs' → F0.Unsat → EvHeap h' hp vs' R m' → Q (2#64, ()) m')
    (hJ39 : ∀ lhs' iw' htag' har' nh' ch' h' vs' m',
      EvCoreOk maxA F0 F_cur g_len g_n ctrl_off ht_off ht_sz scr0 scr_in h0 h' vs0 vs' →
      (nh' = true → EvHashGateOk maxA F_cur h0.cur_vars.toNat gtype htag' har' lhs' vs'.tmp_lits) →
      EvHeap h' hp vs' R m' → J39 (lhs', iw', htag', har', nh', ch', ()) m')
    (hJ40 : J40 () m0) :
    wp Γ Q X (evTag1Expr hp ctrl64 hi0.tmp_lits hi0.values next_ep arity gtype lhs J39 J40)
      m0 := by
  subst hctrl
  have hmx := hok0.1.core.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hvs0 := cg_congValsSound_of_core hok0.1.core.witness hok0.1.core.cur_level_zero
  have hcv := hok0.1.hdr.cur_vars
  have hcv_nat : h0.cur_vars.toNat = hi0.cur_vars.toNat := congrArg BitVec.toNat hcv.symm
  have hcv_le : hi0.cur_vars.toNat ≤ hi0.max_vars.toNat := hok0.1.core.bounds.cur_vars_le
  have har_vsi : arity.toNat ≤ hi0.max_vars.toNat := by omega
  have htmpl0 : vsi0.tmp_lits.length = hi0.max_vars.toNat := hok0.1.arr_lens .tmp_lits (by decide)
  have hvlen0 : vsi0.values.length = 2 * hi0.max_vars.toNat := hok0.1.arr_lens .values (by decide)
  let raw := vsi0.tmp_lits.take arity.toNat
  have hraw_len : raw.length = arity.toNat := by simp only [raw, List.length_take]; omega
  have hraw_lt : ∀ k < arity.toNat, (raw[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
    fun k hk => by have h := (htmp_i k hk).1; simpa only [raw, List.getElem?_take_of_lt hk] using h
  unfold evTag1Expr
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hg1 hge2
        have hgtype : gtype = 1#32 := hg1
        have har_ge2 : 2 ≤ arity.toNat := hge2
        have har_le4 : arity.toNat ≤ 4 := hc
        have hxor_raw : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
            evalLitVal α lhs.toNat = xorEvalList α (raw.map BitVec.toNat) := fun α hα => by
          have h0_eq := (hxor0 hgtype har_ge2 har_le4) α hα
          have hlhs_e : evalLitVal α lhs.toNat = evalLitVal α lhs0.toNat :=
            (litEquiv_eval hα hlhs_eqv).symm
          have hmap := xorEvalList_of_litEquiv hα (xs := raw.map BitVec.toNat)
            (ys := ((scr0.drop (g_n + 2)).take arity.toNat).map BitVec.toNat)
            (by simp [hraw_len, List.length_take, List.length_drop]; omega)
            (fun i hi => by
              simp only [List.length_map, hraw_len] at hi
              rw [List.getElem?_eq_getElem (by rw [List.length_map, hraw_len]; exact hi),
                List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)]
              simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
                Option.getD_some, raw]
              have he := (htmp_i i hi).2
              rw [List.getElem?_eq_getElem (by omega), Option.getD_some,
                List.getElem?_eq_getElem (by omega), Option.getD_some] at he
              exact he.symm)
          rw [hlhs_e, h0_eq, hmap]
        refine wp_loop_inv (ts := [i32, i32, i32])
          (fun (il, fl, na, ()) ml => il.toNat ≤ arity.toNat ∧ na.toNat ≤ il.toNat ∧
            (fl = 0#32 ∨ fl = 1#32) ∧ ∃ tmpl : List (BitVec 32),
            tmpl.length = hi0.max_vars.toNat ∧
            (∀ j, il.toNat ≤ j → j < arity.toNat → tmpl[j]? = raw[j]?) ∧
            (∀ k < na.toNat, (tmpl[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
            (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
              evalLitVal α lhs.toNat =
                ((xorEvalList α ((tmpl.take na.toNat).map BitVec.toNat) !=
                  xorEvalList α ((raw.drop il.toNat).map BitVec.toNat)) !=
                    decide (fl = 1#32))) ∧
            EvHeap hi0 hp (vsi0.set .tmp_lits tmpl) R ml)
          (fun (il, _) _ => arity.toNat - il.toNat)
          (fun _ _ => by
            sym =>
              fsteps_nogrp
              ftactic =>
                exact ⟨Nat.zero_le _, Nat.zero_le _, Or.inl rfl, vsi0.tmp_lits, htmpl0,
                  fun j _ hj => by simp only [raw, List.getElem?_take_of_lt hj],
                  fun _ h => absurd h (Nat.not_lt_zero _),
                  fun α hα => by simp [xorEvalList_nil, Bool.false_bne, hxor_raw α hα],
                  by rw [show vsi0.set .tmp_lits vsi0.tmp_lits = vsi0 from
                      ArrVals.ext fun a => by cases a <;> rfl]
                     exact hm0⟩)
          (fun _ ⟨il, fl, na, ⟨⟩⟩ ml ⟨hil_le, hna_le, hfl, tmpl, htl_l, htail_l, hlt_l,
              hev_l, hml⟩ ih => by
            have hm_tl := ev_carve_heap (sub := [.tmp_lits, .values]) (by decide) (by decide) hml
            clear hml
            dsimp only [ArrSet.cons, ArrSet.nil, arrAtom] at hm_tl
            rw [Std.ExtHashMap.sep_emp,
              show (vsi0.set .tmp_lits tmpl).tmp_lits = tmpl from rfl,
              show (vsi0.set .tmp_lits tmpl).values = vsi0.values from
                ArrVals.get_set_ne (a := .tmp_lits) (b := .values) vsi0 (by decide) tmpl] at hm_tl
            have har_tl : arity.toNat ≤ tmpl.length := by omega
            dsimp only [Blocks.get]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hil_lt : il.toNat < arity.toNat := by simpa using hc
                  have hil_tl : il.toNat < tmpl.length := by omega
                  have hil_raw : il.toNat < raw.length := by omega
                  let r := raw[il.toNat]'hil_raw
                  have hr_tl : tmpl[il.toNat]'hil_tl = r := by
                    have h1 := (htail_l il.toNat (Nat.le_refl _) hil_lt).trans
                      (List.getElem?_eq_getElem hil_raw)
                    rw [List.getElem?_eq_getElem hil_tl] at h1; exact Option.some.inj h1
                  have hr_lt : r.toNat < 2 * h0.cur_vars.toNat := by
                    have h := hraw_lt il.toNat hil_lt
                    rwa [List.getElem?_eq_getElem hil_raw, Option.getD_some] at h
                  have hr_vals : r.toNat < vsi0.values.length := by omega
                  have hdom_r := (hcv ▸ hvs0).domain r.toNat hr_lt
                  have hil1 : (il + 1).toNat = il.toNat + 1 := by bv_omega
                  have hdrop_r : raw.drop il.toNat = r :: raw.drop (il.toNat + 1) :=
                    List.drop_eq_getElem_cons hil_raw
                  have hr_raw : r = vsi0.tmp_lits[il.toNat]'(by omega) := by
                    simp [r, raw, List.getElem_take]
                  rw [hr_tl]
                  sym =>
                    fsteps_nogrp
                    ftactic => (
                  refine wp_join_group (ts := [i32, i32])
                    (fun (fl', na', ()) ml' => na'.toNat ≤ il.toNat + 1 ∧
                      (fl' = 0#32 ∨ fl' = 1#32) ∧ ∃ t' : List (BitVec 32),
                      t'.length = hi0.max_vars.toNat ∧
                      (∀ j, il.toNat + 1 ≤ j → j < arity.toNat → t'[j]? = raw[j]?) ∧
                      (∀ k < na'.toNat, (t'[k]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat) ∧
                      (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                        evalLitVal α lhs.toNat =
                          ((xorEvalList α ((t'.take na'.toNat).map BitVec.toNat) !=
                            xorEvalList α ((raw.drop (il.toNat + 1)).map BitVec.toNat)) !=
                              decide (fl' = 1#32))) ∧
                      EvHeap hi0 hp (vsi0.set .tmp_lits t') R ml') ?_ ?_
                  · rintro _ ⟨fl', na', ⟨⟩⟩ ml' ⟨hna', hfl', t', htl', htail', hlt', hev', hml'⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hil1]; omega
                      · ftactic =>
                          exact ⟨by rw [hil1]; omega, by rw [hil1]; exact hna', hfl', t', htl',
                           (fun j hj1 hj2 => htail' j (by rw [hil1] at hj1; exact hj1) hj2),
                           hlt', (fun α hα => by rw [hil1]; exact hev' α hα), hml'⟩
                  intro J56 hJ56
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group (ts := [i32])
                          (fun (fl', ()) ml' => ml' = ml ∧ (fl' = 0#32 ∨ fl' = 1#32) ∧
                            ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                              evalLitVal α lhs.toNat =
                                ((xorEvalList α ((tmpl.take na.toNat).map BitVec.toNat) !=
                                  xorEvalList α ((raw.drop (il.toNat + 1)).map BitVec.toNat)) !=
                                    decide (fl' = 1#32)))
                          (fun _ ⟨fl', ⟨⟩⟩ ml' ⟨rfl, hfl', hev'⟩ => by
                            dsimp only [Blocks.get]
                            sym => fsteps_nogrp; ftactic => exact ⟨by omega, hfl', tmpl, htl_l,
                              fun j hj1 hj2 => htail_l j (by omega) hj2, hlt_l, hev',
                              t1_pack_tl_vals hm_tl⟩) ?_
                        intro J61 hJ61
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hv_sgt : (0#32 : BitVec 32).slt
                                  ((vsi0.values[r.toNat]'hr_vals).signExtend 32) = true := by
                                simpa [hr_raw] using hc
                              have hv1 : vsi0.values[r.toNat]?.getD 0#8 = 1#8 := by
                                rw [List.getElem?_eq_getElem hr_vals, Option.getD_some]
                                rcases show vsi0.values[r.toNat]'hr_vals = 0#8 ∨
                                    vsi0.values[r.toNat]'hr_vals = 1#8 ∨
                                    vsi0.values[r.toNat]'hr_vals = 0xFF#8 by
                                  simpa [List.getElem?_eq_getElem hr_vals] using hdom_r with
                                  hd | hd | hd <;> rw [hd] at hv_sgt ⊢ <;>
                                  first | rfl | exact absurd hv_sgt (by decide)
                              exact ⟨rfl, by rcases hfl with rfl | rfl <;> simp, fun α hα => by
                                have h := hev_l α hα
                                have hr_t := cg_entails_eval_true
                                  ((hcv ▸ hvs0).true_sound r.toNat hr_lt hv1) hα
                                rw [hdrop_r, List.map_cons, xorEvalList_cons, hr_t] at h
                                rw [h]
                                rcases hfl with rfl | rfl <;>
                                  cases xorEvalList α ((tmpl.take na.toNat).map BitVec.toNat) <;>
                                  cases xorEvalList α
                                    ((raw.drop (il.toNat + 1)).map BitVec.toNat) <;> rfl⟩
                          · ftactic =>
                              rename_i hc_ne0
                              have hv_ne0 : (vsi0.values[r.toNat]'hr_vals).signExtend 32 ≠
                                  0#32 := by simpa [hr_raw] using hc_ne0
                              have hv_nsgt : (0#32 : BitVec 32).slt
                                  ((vsi0.values[r.toNat]'hr_vals).signExtend 32) = false := by
                                simpa [hr_raw] using hc
                              have hvff : vsi0.values[r.toNat]?.getD 0#8 = 0xFF#8 := by
                                rw [List.getElem?_eq_getElem hr_vals, Option.getD_some]
                                rcases show vsi0.values[r.toNat]'hr_vals = 0#8 ∨
                                    vsi0.values[r.toNat]'hr_vals = 1#8 ∨
                                    vsi0.values[r.toNat]'hr_vals = 0xFF#8 by
                                  simpa [List.getElem?_eq_getElem hr_vals] using hdom_r with
                                  hd | hd | hd <;> rw [hd] at hv_ne0 hv_nsgt ⊢ <;>
                                  first | rfl | exact absurd rfl hv_ne0 |
                                    exact absurd hv_nsgt (by decide)
                              exact ⟨rfl, hfl, fun α hα => by
                                have h := hev_l α hα
                                have hr_f := cg_entails_neg_eval_false
                                  ((hcv ▸ hvs0).false_sound r.toNat hr_lt hvff) hα
                                rw [hdrop_r, List.map_cons, xorEvalList_cons, hr_f] at h
                                rw [h]
                                rcases hfl with rfl | rfl <;>
                                  cases xorEvalList α ((tmpl.take na.toNat).map BitVec.toNat) <;>
                                  cases xorEvalList α
                                    ((raw.drop (il.toNat + 1)).map BitVec.toNat) <;> rfl⟩
                    · ftactic =>
                        have hna_l : na.toNat < tmpl.length := by omega
                        have hna1 : (na + 1).toNat = na.toNat + 1 := by bv_omega
                        rename_i m_new pk' hpk_eq _ hm_new
                        rw [hpk_eq] at hm_new
                        refine ⟨by rw [hna1]; omega, ?_,
                          tmpl.set na.toNat (r &&& ~~~1#32), by simp [htl_l],
                          (fun j hj1 hj2 => by
                            rw [List.getElem?_set_ne (by omega)]
                            exact htail_l j (by omega) hj2),
                          (fun k hk => by
                            rw [hna1] at hk; by_cases hkn : k = na.toNat
                            · subst hkn; rw [List.getElem?_set_self hna_l, Option.getD_some]
                              exact t1_bv32_and_not1_lt hr_lt
                            · rw [List.getElem?_set_ne (by omega)]; exact hlt_l k (by omega)),
                          (fun α hα => by
                            rw [hna1, t1_xor_take_set_append α hna_l]
                            have hev := hev_l α hα
                            rw [hdrop_r, List.map_cons, xorEvalList_cons] at hev
                            exact t1_il_step_eval α hfl hev),
                          t1_pack_tl_vals (by framecalc using hm_new)⟩
                        rcases hfl with rfl | rfl <;>
                          rcases ev_bv32_and1_eq01 r with h0' | h1' <;>
                            first | simp [h0'] | simp [h1'])
              · ftactic =>
                  have hil_eq : il.toNat = arity.toNat := by omega
                  have hev_t : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
                      evalLitVal α (lhs ^^^ fl).toNat =
                        xorEvalList α ((tmpl.take na.toNat).map BitVec.toNat) := fun α hα => by
                    have h := hev_l α hα
                    have hdrop_nil : raw.drop arity.toNat = [] := hraw_len ▸ List.drop_length
                    rw [hil_eq, hdrop_nil, List.map_nil, xorEvalList_nil, Bool.bne_false] at h
                    rw [t1_xor_eval_flip_lhs α lhs fl hfl, h]
                    cases decide (fl = 1#32) <;>
                      cases xorEvalList α ((tmpl.take na.toNat).map BitVec.toNat) <;> rfl
                  change wp Γ Q X (evTag1DedupAst hp ctrl64 hi0.tmp_lits hi0.values next_ep arity
                    gtype (lhs ^^^ fl) na J39) ml
                  exact ev_tag1_dedup_wp Γ hSort hUnit hEquiv hEnq hg_ht rfl hgtype har_ge2
                    har_le4 har_cv har_max (hil_eq ▸ hna_le) (by
                      rcases hfl with rfl | rfl
                      · simpa using hlhs_lt
                      · exact ev_bv32_xor1_lt_cv hlhs_lt)
                    htl_l hlt_l hev_t hok0 (t1_pack_tl_vals hm_tl) hQ2 (fun iw' har' nh' ch' =>
                      hJ39 (lhs ^^^ fl) iw' gtype har' nh' ch'))

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
