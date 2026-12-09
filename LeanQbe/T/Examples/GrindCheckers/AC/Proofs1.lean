/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.AC.Proofs1`: FrameCalc WP proofs for AC normalization & sorting primitives

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`) for the 9 core C0 functions:
`ac_copy_u32`, `ac_flatten_rpn`, `ac_erase0`, `ac_merge_run`, `ac_merge_pass`, `ac_sort_u32`,
`ac_erase_dup`, `ac_norm_seq`, and `ac_seq_eq`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure List & Slice32 Helpers -/

private theorem drop_succ_of_drop_eq {α : Type} {xs ys : List α} {i : Nat}
    (h : xs.drop i = ys.drop i) : xs.drop (i + 1) = ys.drop (i + 1) := by
  simpa only [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) h

private theorem getElem_eq_of_idx_eq {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by
  subst h; rfl

private theorem getElem_eq_of_drop_eq {α : Type} {xs ys : List α} {i : Nat}
    (hd : xs.drop i = ys.drop i) (hx : i < xs.length) (hy : i < ys.length) :
    xs[i] = ys[i] := by
  have h1 := List.drop_eq_getElem_cons hx
  have h2 := List.drop_eq_getElem_cons hy
  rw [h1, h2, List.cons.injEq] at hd
  exact hd.1

/-! ## 2. WP Proofs for Copy, Equality, Flatten, Erase0, EraseDup -/

/-- `ac_copy_u32` satisfies `copySpec`. -/
public theorem ac_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, copySpec xs m Q X → Func.wp Γ ac_copy_u32_body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mem Q X ⟨ds, ss, R, hm, hnd, hns, hfd, hfs, hQ⟩
  unfold Func.wp ac_copy_u32_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ds' : List (BitVec 32),
          ds'.length = ds.length ∧
          i.toNat ≤ n.toNat ∧
          ds'.take i.toNat = ss.take i.toNat ∧
          (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ds, rfl, Nat.zero_le _, rfl, hm⟩
      · rcases hi with ⟨ds', hdl, hle, htk, hml⟩
        sym =>
          fsteps
          · tactic => wnf_omega
          · tactic =>
              rename_i hlt mm pk hpkeq hpk hmem
              have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
              refine ⟨pk, by wnf_omega, by wnf_omega, ?_, by framecalc⟩
              rw [hi1, hpkeq, take_set_succ _ _ _ (by wnf_omega), htk,
                List.take_add_one, List.getElem?_eq_getElem (by wnf_omega), Option.toList_some]
          · tactic =>
              have heq : i.toNat = n.toNat := by wnf_omega
              exact hQ ds' ml hdl (heq ▸ htk) hml

/-- `ac_seq_eq` satisfies `seqEqSpec`. -/
public theorem ac_seq_eq_wp (Γ : Env) :
    ∀ xs m Q X, seqEqSpec xs m Q X → Func.wp Γ ac_seq_eq_body xs m Q X := by
  rintro ⟨a, na, b, nb, ⟨⟩⟩ mem Q X ⟨as0, bs0, R, hm, hna, hnb, hfa, hfb, hQ⟩
  unfold Func.wp ac_seq_eq_body
  sym =>
    fsteps_nogrp
    · tactic => exact Or.inl rfl
    · tactic => intro h; exact absurd h (by decide)
    · ftactic =>
        have hlenNat : na.toNat = nb.toNat := congrArg BitVec.toNat hc
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ na.toNat ∧
            as0.take i.toNat = bs0.take i.toNat)
          (fun (i, ()) _ => na.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨rfl, Nat.zero_le _, rfl⟩
        · rcases hi with ⟨rfl, hle, htk⟩
          sym =>
            fsteps
            · tactic => exact Or.inl rfl
            · tactic => intro h; exact absurd h (by decide)
            · tactic => wnf_omega
            · tactic =>
                have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                refine ⟨rfl, by wnf_omega, ?_⟩
                rw [hi1, List.take_add_one, List.take_add_one, htk,
                  List.getElem?_eq_getElem (by wnf_omega), List.getElem?_eq_getElem (by wnf_omega),
                  Option.toList_some, Option.toList_some, hc]
            · tactic => exact Or.inr rfl
            · tactic =>
                intro _
                have hiEq : i.toNat = na.toNat := by wnf_omega
                rw [← hiEq, ← hlenNat, ← hiEq]
                exact htk

/-- `ac_flatten_rpn` satisfies `flattenRpnSpec`. -/
public theorem ac_flatten_rpn_wp (Γ : Env) :
    ∀ xs m Q X, flattenRpnSpec xs m Q X → Func.wp Γ ac_flatten_rpn_body xs m Q X := by
  rintro ⟨prob, tokOff, nToks, out, outOff, outCap, ⟨⟩⟩ mem Q X
    ⟨ps, os, R, hm, htoks, hoffCap, hcapLen, hfp, hfo, hQ⟩
  unfold Func.wp ac_flatten_rpn_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (i, depth, w, ()) ml => ∃ (os' : List (BitVec 32)) (vars : List (BitVec 32)),
          os'.length = os.length ∧
          i.toNat ≤ nToks.toNat ∧
          depth.toNat ≤ vars.length ∧
          depth.toNat ≤ i.toNat ∧
          w.toNat = outOff.toNat + vars.length ∧
          w.toNat ≤ outCap.toNat ∧
          (slice32 ps tokOff.toNat i.toNat).foldl rpnFlatStep (some (0, [])) =
            some (depth.toNat, vars) ∧
          os'.take w.toNat = os.take outOff.toNat ++ vars ∧
          (array (t := i32) prob ps ⋆ array (t := i32) out os' ⋆ R) ml)
        (fun (i, _, _, ()) _ => nToks.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, depth, w, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨os, [], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
              rfl, hoffCap, rfl, by simp only [List.append_nil], hm⟩
      · rcases hi with ⟨os', vars, hol, hile, hdvl, hdil, hwEq, hwCap, hfold, htk, hml⟩
        sym =>
          fsteps
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic => wnf_omega
          · tactic =>
              rename_i hlt htokLt mm pk hpkeq hpk hmem
              have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
              have hw1 : (w + 1).toNat = w.toNat + 1 := by wnf_omega
              have hd1 : (depth + 1).toNat = depth.toNat + 1 := by wnf_omega
              have hltTok : ps[tokOff.toNat + i.toNat].toNat < 2147483648 := by wnf_omega
              refine ⟨pk, vars ++ [ps[tokOff.toNat + i.toNat]], by wnf_omega, by wnf_omega,
                by simp only [List.length_append, List.length_singleton]; wnf_omega, by wnf_omega,
                by simp only [List.length_append, List.length_singleton]; wnf_omega, by wnf_omega,
                ?_, ?_, by framecalc⟩
              · rw [hi1, slice32_snoc _ _ _ (by wnf_omega), List.foldl_append, hfold]
                dsimp only [List.foldl, rpnFlatStep]
                simp only [hltTok, ↓reduceIte, hd1]
              · rw [hw1, hpkeq, take_set_succ _ _ _ (by wnf_omega), htk, List.append_assoc]
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic => wnf_omega
          · tactic =>
              rename_i hlt htokGe htokEq
              have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
              have hd2 : 2 ≤ depth.toNat := by wnf_omega
              have hdSub : (depth - 1).toNat = depth.toNat - 1 := by wnf_omega
              have hgeTok : ¬ ps[tokOff.toNat + i.toNat].toNat < 2147483648 := by wnf_omega
              refine ⟨os', vars, hol, by wnf_omega, by wnf_omega, by wnf_omega, hwEq, hwCap,
                ?_, htk, hml⟩
              rw [hi1, slice32_snoc _ _ _ (by wnf_omega), List.foldl_append, hfold]
              dsimp only [List.foldl, rpnFlatStep]
              have htok : (ps[tokOff.toNat + i.toNat] == 2147483648#32) = true := by
                simp only [htokEq]; rfl
              simp only [hgeTok, ↓reduceIte, htok, hd2, decide_true, Bool.true_and, hdSub]
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic =>
              rename_i hge
              have hiEq : i.toNat = nToks.toNat := by wnf_omega
              have hdEq : depth.toNat = 1 := congrArg BitVec.toNat hc
              refine hQ w os' ml hol hml fun _ => ⟨vars, by wnf_omega, hwCap, ?_, htk⟩
              unfold rpnFlatRun
              rw [← hiEq, hfold, hdEq]

/-- `ac_erase0` satisfies `erase0Spec`. -/
public theorem ac_erase0_wp (Γ : Env) :
    ∀ xs m Q X, erase0Spec xs m Q X → Func.wp Γ ac_erase0_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn1, hna, hfa, hQ⟩
  unfold Func.wp ac_erase0_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (w, i, ()) ml => ∃ as' : List (BitVec 32),
          as'.length = as0.length ∧
          w.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
          as'.take w.toNat = (as0.take i.toNat).filter (· != 0#32) ∧
          as'.drop i.toNat = as0.drop i.toNat ∧
          (array (t := i32) arr as' ⋆ R) ml)
        (fun (_, i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (w, i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨as0, rfl, Nat.le_refl _, Nat.zero_le _, rfl, rfl, hm⟩
      · rcases hi with ⟨as', hal, hwi, hin, htk, hdr, hml⟩
        sym =>
          fsteps
          · tactic => wnf_omega
          · tactic =>
              rename_i hlt mm pk hpkeq hpk hmem
              have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
              have hw1 : (w + 1).toNat = w.toNat + 1 := by wnf_omega
              have helem : as'[i.toNat] = as0[i.toNat] :=
                getElem_eq_of_drop_eq hdr (by wnf_omega) (by wnf_omega)
              rw [helem] at hc hpkeq
              have hbne : (as0[i.toNat] != 0#32) = true := bne_iff_ne.mpr hc
              refine ⟨pk, by wnf_omega, by wnf_omega, by wnf_omega, ?_, ?_, by framecalc⟩
              · rw [hw1, hi1, hpkeq, take_set_succ _ _ _ (by wnf_omega), htk,
                  List.take_add_one, List.getElem?_eq_getElem (by wnf_omega), Option.toList_some,
                  List.filter_append, List.filter_cons, hbne]
                rfl
              · rw [hi1, hpkeq, drop_set_of_lt _ _ _ _ (by wnf_omega)]
                exact drop_succ_of_drop_eq hdr
          · tactic => wnf_omega
          · tactic =>
              rename_i hlt
              have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
              have helem : as'[i.toNat] = as0[i.toNat] :=
                getElem_eq_of_drop_eq hdr (by wnf_omega) (by wnf_omega)
              rw [helem] at hc
              refine ⟨as', hal, by wnf_omega, by wnf_omega, ?_, ?_, hml⟩
              · rw [hi1, List.take_add_one, List.getElem?_eq_getElem (by wnf_omega),
                  Option.toList_some, List.filter_append, List.filter_cons, hc]
                simpa only [show ((0 : BitVec 32) != 0#32) = false from rfl, Bool.false_eq_true,
                  ↓reduceIte, List.filter_nil, List.append_nil] using htk
              · rw [hi1]; exact drop_succ_of_drop_eq hdr
          · tactic =>
              rename_i hge mm pk hpkeq hpk hmem
              have hiEq : i.toNat = n.toNat := by wnf_omega
              have hwEq : w.toNat = 0 := congrArg BitVec.toNat hc
              have hfEmpty : (as0.take n.toNat).filter (· != 0#32) = [] := by
                rw [← hiEq, ← htk, hwEq]; exact List.take_zero
              refine hQ 1#64 pk mm (by wnf_omega) (by decide) hn1 ?_ (by framecalc)
              rw [hpkeq]
              have h1 : (1#64).toNat = 1 := rfl
              have hset : (as'.set 0 0#32).take 1 = [0#32] :=
                take_set_succ as' 0 0#32 (by wnf_omega)
              rw [h1, erase0Bv32, hfEmpty, List.isEmpty_nil]
              simp only [↓reduceIte]
              exact hset
          · tactic =>
              rename_i hge
              have hiEq : i.toNat = n.toNat := by wnf_omega
              have hwPos : 1 ≤ w.toNat := by wnf_omega
              have hfNe : ((as0.take n.toNat).filter (· != 0#32)).isEmpty = false := by
                rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, ← hiEq, ← htk,
                  List.length_take_of_le (by wnf_omega)]
                exact hwPos
              refine hQ w as' ml hal hwPos (by wnf_omega) ?_ hml
              rw [← hiEq] at hfNe ⊢
              unfold erase0Bv32
              rw [hfNe]
              exact htk

private theorem dedupBv32_take_succ {as0 : List (BitVec 32)} {i : Nat} {prev : BitVec 32}
    (hi0 : 1 ≤ i) (hiLen : i < as0.length)
    (hprev : prev = (dedupBv32 (as0.take i)).getLastD 0#32) :
    dedupBv32 (as0.take (i + 1)) =
      if as0[i] == prev then dedupBv32 (as0.take i) else dedupBv32 (as0.take i) ++ [as0[i]] := by
  rcases htake0 : as0.take i with _ | ⟨x0, rest0⟩
  · have h0 := congrArg List.length htake0
    rw [List.length_take, List.length_nil] at h0; omega
  · have hsnoc : as0.take (i + 1) = (x0 :: rest0) ++ [as0[i]] := by
      rw [← htake0, List.take_add_one, List.getElem?_eq_getElem hiLen, Option.toList_some]
    rw [hsnoc]
    simp only [dedupBv32, List.cons_append, dedupAux_snoc]
    have hlastEq : (x0 :: dedupAux x0 rest0).getLastD 0#32 = (dedupAux x0 rest0).getLastD x0 := by
      cases dedupAux x0 rest0 <;> rfl
    rw [htake0] at hprev
    dsimp only [dedupBv32] at hprev
    rw [hlastEq] at hprev
    rw [← hprev]
    by_cases heq : (as0[i] == prev) = true
    · simp only [heq, ↓reduceIte]
    · have hf : (as0[i] == prev) = false := Bool.eq_false_iff.mpr heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- `ac_erase_dup` satisfies `eraseDupSpec`. -/
public theorem ac_erase_dup_wp (Γ : Env) :
    ∀ xs m Q X, eraseDupSpec xs m Q X → Func.wp Γ ac_erase_dup_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn1, hna, hfa, hQ⟩
  unfold Func.wp ac_erase_dup_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hnEq1 : n.toNat = 1 := by wnf_omega
        refine hQ n as0 mem rfl hn1 (Nat.le_refl _) ?_ hm
        rw [hnEq1]
        have hpos : 0 < as0.length := by wnf_omega
        rcases as0 with _ | ⟨x, rest⟩
        · exact absurd hpos (by decide)
        · rfl
    · ftactic =>
        have hn2 : 2 ≤ n.toNat := by wnf_omega
        refine wp_loop_inv (ts := [i64, i64, i32])
          (fun (w, i, prev, ()) ml => ∃ as' : List (BitVec 32),
            as'.length = as0.length ∧
            1 ≤ w.toNat ∧ w.toNat ≤ i.toNat ∧
            1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
            prev = (dedupBv32 (as0.take i.toNat)).getLastD 0#32 ∧
            as'.take w.toNat = dedupBv32 (as0.take i.toNat) ∧
            as'.drop i.toNat = as0.drop i.toNat ∧
            (array (t := i32) arr as' ⋆ R) ml)
          (fun (_, i, _, ()) _ => n.toNat - i.toNat)
          (fun J hJ => ?_) (fun J (w, i, prev, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨as0, rfl, by decide, by decide, by decide, by wnf_omega, ?_, ?_, rfl, hm⟩
              · rcases as0 with _ | ⟨x, rest⟩
                · simp only [List.length_nil] at hna; wnf_omega
                · rfl
              · rcases as0 with _ | ⟨x, rest⟩
                · simp only [List.length_nil] at hna; wnf_omega
                · rfl
        · rcases hi with ⟨as', hal, hw1, hwi, hi1_ge, hin, hprev, htk, hdr, hml⟩
          sym =>
            fsteps
            · tactic => wnf_omega
            · tactic =>
                rename_i hlt mm pk hpkeq hpk hmem
                have hiNext : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                have hwNext : (w + 1).toNat = w.toNat + 1 := by wnf_omega
                have helem : as'[i.toNat] = as0[i.toNat] :=
                  getElem_eq_of_drop_eq hdr (by wnf_omega) (by wnf_omega)
                rw [helem] at hc hpkeq
                have hbeqF : (as0[i.toNat] == prev) = false := beq_false_of_ne hc
                have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
                    dedupBv32 (as0.take i.toNat) ++ [as0[i.toNat]] := by
                  rw [dedupBv32_take_succ hi1_ge (by wnf_omega) hprev, hbeqF]; rfl
                refine ⟨pk, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega,
                  ?_, ?_, ?_, by framecalc⟩
                · rw [helem, hiNext, hdedupStep, List.getLastD_concat]
                · rw [hwNext, hiNext, hpkeq, take_set_succ _ _ _ (by wnf_omega), htk, hdedupStep]
                · rw [hiNext, hpkeq, drop_set_of_lt _ _ _ _ (by wnf_omega)]
                  exact drop_succ_of_drop_eq hdr
            · tactic => wnf_omega
            · tactic =>
                rename_i hlt
                have hiNext : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                have helem : as'[i.toNat] = as0[i.toNat] :=
                  getElem_eq_of_drop_eq hdr (by wnf_omega) (by wnf_omega)
                rw [helem] at hc
                have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
                    dedupBv32 (as0.take i.toNat) := by
                  rw [dedupBv32_take_succ hi1_ge (by wnf_omega) hprev, hc, beq_self_eq_true]; rfl
                refine ⟨as', hal, hw1, by wnf_omega, by wnf_omega, by wnf_omega, ?_, ?_, ?_, hml⟩
                · rw [hiNext, hdedupStep]; exact hprev
                · rw [hiNext, hdedupStep]; exact htk
                · rw [hiNext]; exact drop_succ_of_drop_eq hdr
            · tactic =>
                have hiEq : i.toNat = n.toNat := by wnf_omega
                exact hQ w as' ml hal hw1 (by wnf_omega) (hiEq ▸ htk) hml

/-! ## 3. WP Proofs for `O(n log n)` Merge Sort & `ac_norm_seq` -/

private theorem perm_step_left {α : Type} {out xs ys rhs : List α} {x : α}
    (h : List.Perm (out ++ (x :: xs) ++ ys) rhs) :
    List.Perm ((out ++ [x]) ++ xs ++ ys) rhs := by
  rw [List.append_assoc out [x] xs]
  exact h

private theorem perm_step_right {α : Type} {out xs ys rhs : List α} {y : α}
    (h : List.Perm (out ++ xs ++ (y :: ys)) rhs) :
    List.Perm ((out ++ [y]) ++ xs ++ ys) rhs := by
  have hswap : List.Perm ([y] ++ xs) (xs ++ [y]) := List.perm_append_comm
  have h1 : List.Perm ((out ++ [y]) ++ xs ++ ys) (out ++ ([y] ++ xs) ++ ys) := by
    simp only [List.append_assoc]; exact List.Perm.refl _
  have h2 : List.Perm (out ++ ([y] ++ xs) ++ ys) (out ++ (xs ++ [y]) ++ ys) :=
    (List.Perm.refl out).append hswap |>.append (List.Perm.refl ys)
  have h3 : out ++ (xs ++ [y]) ++ ys = out ++ xs ++ (y :: ys) := by
    simp only [List.append_assoc]; rfl
  exact h1.trans (h2.trans (h3 ▸ h))

private theorem ac_merge_run_tail_right (Γ : Env)
    (src dst lo mid hi qInit oInit : BitVec 64)
    (ss ds dsInit : List (BitVec 32)) (R : Mem 64 → Prop)
    (mlInit : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hlomid : lo.toNat ≤ mid.toNat) (hmidq : mid.toNat ≤ qInit.toNat)
    (hqhi : qInit.toNat ≤ hi.toNat)
    (hhiss : hi.toNat ≤ ss.length) (hhids : hi.toNat ≤ ds.length)
    (hfss : ss.length < 2 ^ 60) (_hfds : ds.length < 2 ^ 60)
    (hdl : dsInit.length = ds.length)
    (hoEq : oInit.toNat = lo.toNat + (mid.toNat - lo.toNat) + (qInit.toNat - mid.toNat))
    (htkLo : dsInit.take lo.toNat = ds.take lo.toNat)
    (hperm : List.Perm
      (slice32 dsInit lo.toNat (oInit.toNat - lo.toNat) ++
        slice32 ss qInit.toNat (hi.toNat - qInit.toNat))
      (slice32 ss lo.toNat (hi.toNat - lo.toNat)))
    (hml : (array (t := i32) src ss ⋆ array (t := i32) dst dsInit ⋆ R) mlInit)
    (hQ : ∀ (ds3 : List (BitVec 32)) (ml3 : Mem 64),
      ds3.length = ds.length →
      ds3.take lo.toNat = ds.take lo.toNat →
      List.Perm (slice32 ds3 lo.toNat (hi.toNat - lo.toNat))
        (slice32 ss lo.toNat (hi.toNat - lo.toNat)) →
      (array (t := i32) src ss ⋆ array (t := i32) dst ds3 ⋆ R) ml3 →
      Q (hi, PUnit.unit) ml3) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64],
                  code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var hi, PUnit.unit) }
                fun p_1 =>
                Expr.jnz (Arg.var p_1.fst)
                  (Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                      args := (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit) }
                    fun p_2 =>
                    Expr.let_
                      { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var dst, Arg.var p_2.fst, PUnit.unit) }
                      fun p_3 =>
                      Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                          args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                        fun p_4 =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var src, Arg.var p_4.fst, PUnit.unit) }
                          fun p_5 =>
                          Expr.load (Ty.bits 32) (Arg.var p_5.fst) fun ld =>
                            Expr.store (Arg.var ld) (Arg.var p_3.fst)
                              (Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                  args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                                fun p_6 =>
                                Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                    code := OpCode.add (Ty.bits 64),
                                    args := (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) }
                                  fun p =>
                                    Expr.jump Js.fst (Arg.var p_6.fst, Arg.var p.fst, PUnit.unit)))
                  (Expr.ret (Arg.var hi, PUnit.unit)))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var qInit, Arg.var oInit, PUnit.unit))
      mlInit := by
  refine wp_loop_inv (ts := [i64, i64])
    (fun (q3, o3, ()) ml3 => ∃ ds3 : List (BitVec 32),
      ds3.length = ds.length ∧
      mid.toNat ≤ q3.toNat ∧ q3.toNat ≤ hi.toNat ∧
      o3.toNat = lo.toNat + (mid.toNat - lo.toNat) + (q3.toNat - mid.toNat) ∧
      ds3.take lo.toNat = ds.take lo.toNat ∧
      List.Perm
        (slice32 ds3 lo.toNat (o3.toNat - lo.toNat) ++
          slice32 ss q3.toNat (hi.toNat - q3.toNat))
        (slice32 ss lo.toNat (hi.toNat - lo.toNat)) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds3 ⋆ R) ml3)
    (fun (q3, _, ()) _ => hi.toNat - q3.toNat)
    (fun J3 hJ3 => hJ3 (qInit, oInit, ()) mlInit
      ⟨dsInit, hdl, hmidq, hqhi, hoEq, htkLo, hperm, hml⟩)
    (fun J3 (q3, o3, ()) ml3 hi3 ih3 => ?_)
  rcases hi3 with ⟨ds3, hdl3, hmidq3, hqhi3, ho3Eq, htkLo3, hperm3, hml3⟩
  sym =>
    fsteps
    · tactic => wnf_omega
    · tactic =>
        rename_i hq3Lt mm pk hpkeq hpk hmem
        have hq1 : (q3 + 1).toNat = q3.toNat + 1 := by wnf_omega
        have ho1 : (o3 + 1).toNat = o3.toNat + 1 := by wnf_omega
        refine ⟨pk, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega, ?_, ?_, by framecalc⟩
        · rw [hpkeq, List.take_set_of_le (by wnf_omega)]; exact htkLo3
        · rw [ho1, hq1, hpkeq, slice32_set_snoc _ _ _ _ (by wnf_omega) (by wnf_omega)]
          rw [slice32_cons ss q3.toNat hi.toNat (by wnf_omega) (by wnf_omega)] at hperm3
          rw [List.append_assoc]; exact hperm3
    · tactic =>
        have hq3Eq : q3.toNat = hi.toNat := by wnf_omega
        have ho3Hi : o3.toNat = hi.toNat := by wnf_omega
        rw [hq3Eq, ho3Hi, Nat.sub_self, slice32_zero, List.append_nil] at hperm3
        exact hQ ds3 ml3 hdl3 htkLo3 hperm3 hml3

private theorem ac_merge_run_tails (Γ : Env)
    (src dst lo mid hi pInit qInit oInit : BitVec 64)
    (ss ds dsInit : List (BitVec 32)) (R : Mem 64 → Prop)
    (mlInit : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hlomid : lo.toNat ≤ mid.toNat) (hmidhi : mid.toNat ≤ hi.toNat)
    (hlop : lo.toNat ≤ pInit.toNat) (hpmid : pInit.toNat ≤ mid.toNat)
    (hmidq : mid.toNat ≤ qInit.toNat) (hqhi : qInit.toNat ≤ hi.toNat)
    (hhiss : hi.toNat ≤ ss.length) (hhids : hi.toNat ≤ ds.length)
    (hfss : ss.length < 2 ^ 60) (hfds : ds.length < 2 ^ 60)
    (hdl : dsInit.length = ds.length)
    (hoEq : oInit.toNat = lo.toNat + (pInit.toNat - lo.toNat) + (qInit.toNat - mid.toNat))
    (htkLo : dsInit.take lo.toNat = ds.take lo.toNat)
    (hperm : List.Perm
      (slice32 dsInit lo.toNat (oInit.toNat - lo.toNat) ++
        slice32 ss pInit.toNat (mid.toNat - pInit.toNat) ++
        slice32 ss qInit.toNat (hi.toNat - qInit.toNat))
      (slice32 ss lo.toNat (hi.toNat - lo.toNat)))
    (hml : (array (t := i32) src ss ⋆ array (t := i32) dst dsInit ⋆ R) mlInit)
    (hQ : ∀ (ds3 : List (BitVec 32)) (ml3 : Mem 64),
      ds3.length = ds.length →
      ds3.take lo.toNat = ds.take lo.toNat →
      List.Perm (slice32 ds3 lo.toNat (hi.toNat - lo.toNat))
        (slice32 ss lo.toNat (hi.toNat - lo.toNat)) →
      (array (t := i32) src ss ⋆ array (t := i32) dst ds3 ⋆ R) ml3 →
      Q (hi, PUnit.unit) ml3) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64],
                  code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool rfl,
                  args := (Arg.var p.fst, Arg.var mid, PUnit.unit) }
                fun p_2 =>
                Expr.jnz (Arg.var p_2.fst)
                  (Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                      args := (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit) }
                    fun p_3 =>
                    Expr.let_
                      { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                        args := (Arg.var dst, Arg.var p_3.fst, PUnit.unit) }
                      fun p_4 =>
                      Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                          args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                        fun p_5 =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var src, Arg.var p_5.fst, PUnit.unit) }
                          fun p_6 =>
                          Expr.load (Ty.bits 32) (Arg.var p_6.fst) fun ld =>
                            Expr.store (Arg.var ld) (Arg.var p_4.fst)
                              (Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                  args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                                fun p_7 =>
                                Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                    code := OpCode.add (Ty.bits 64),
                                    args := (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) }
                                  fun p =>
                                    Expr.jump Js.fst (Arg.var p_7.fst, Arg.var p.fst, PUnit.unit)))
                  (Expr.group (sig := [[i64, i64]])
                    (fun Js =>
                      Blocks.cons
                        (fun p =>
                          Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64],
                              code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool rfl,
                              args := (Arg.var p.fst, Arg.var hi, PUnit.unit) }
                            fun p_3 =>
                            Expr.jnz (Arg.var p_3.fst)
                              (Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                                  args := (Arg.var p.snd.fst, Arg.imm 4, PUnit.unit) }
                                fun p_4 =>
                                Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                    code := OpCode.add (Ty.bits 64),
                                    args := (Arg.var dst, Arg.var p_4.fst, PUnit.unit) }
                                  fun p_5 =>
                                  Expr.let_
                                    { sig := [Ty.bits 64, Ty.bits 64],
                                      code := OpCode.mul (Ty.bits 64),
                                      args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                                    fun p_6 =>
                                    Expr.let_
                                      { sig := [Ty.bits 64, Ty.bits 64],
                                        code := OpCode.add (Ty.bits 64),
                                        args := (Arg.var src, Arg.var p_6.fst, PUnit.unit) }
                                      fun p_7 =>
                                      Expr.load (Ty.bits 32) (Arg.var p_7.fst) fun ld =>
                                        Expr.store (Arg.var ld) (Arg.var p_5.fst)
                                          (Expr.let_
                                            { sig := [Ty.bits 64, Ty.bits 64],
                                              code := OpCode.add (Ty.bits 64),
                                              args := (Arg.var p.fst, Arg.imm 1, PUnit.unit) }
                                            fun p_8 =>
                                            Expr.let_
                                              { sig := [Ty.bits 64, Ty.bits 64],
                                                code := OpCode.add (Ty.bits 64),
                                                args := (Arg.var p.snd.fst, Arg.imm 1, PUnit.unit) }
                                              fun p =>
                                                Expr.jump Js.fst
                                                  (Arg.var p_8.fst, Arg.var p.fst, PUnit.unit)))
                              (Expr.ret (Arg.var hi, PUnit.unit)))
                        Blocks.nil)
                    fun Js => Expr.jump Js.fst (Arg.var qInit, Arg.var p.snd.fst, PUnit.unit)))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.var pInit, Arg.var oInit, PUnit.unit))
      mlInit := by
  refine wp_loop_inv (ts := [i64, i64])
    (fun (p2, o2, ()) ml2 => ∃ ds2 : List (BitVec 32),
      ds2.length = ds.length ∧
      lo.toNat ≤ p2.toNat ∧ p2.toNat ≤ mid.toNat ∧
      o2.toNat = lo.toNat + (p2.toNat - lo.toNat) + (qInit.toNat - mid.toNat) ∧
      ds2.take lo.toNat = ds.take lo.toNat ∧
      List.Perm
        (slice32 ds2 lo.toNat (o2.toNat - lo.toNat) ++
          slice32 ss p2.toNat (mid.toNat - p2.toNat) ++
          slice32 ss qInit.toNat (hi.toNat - qInit.toNat))
        (slice32 ss lo.toNat (hi.toNat - lo.toNat)) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds2 ⋆ R) ml2)
    (fun (p2, _, ()) _ => mid.toNat - p2.toNat)
    (fun J2 hJ2 => hJ2 (pInit, oInit, ()) mlInit
      ⟨dsInit, hdl, hlop, hpmid, hoEq, htkLo, hperm, hml⟩)
    (fun J2 (p2, o2, ()) ml2 hi2 ih2 => ?_)
  rcases hi2 with ⟨ds2, hdl2, hlop2, hpmid2, ho2Eq, htkLo2, hperm2, hml2⟩
  sym =>
    fsteps_nogrp
    · tactic => wnf_omega
    · tactic =>
        rename_i hp2Lt mm pk hpkeq hpk hmem
        have hp1 : (p2 + 1).toNat = p2.toNat + 1 := by wnf_omega
        have ho1 : (o2 + 1).toNat = o2.toNat + 1 := by wnf_omega
        refine ⟨pk, by wnf_omega, by wnf_omega, by wnf_omega, by wnf_omega, ?_, ?_, by framecalc⟩
        · rw [hpkeq, List.take_set_of_le (by wnf_omega)]; exact htkLo2
        · rw [ho1, hp1, hpkeq, slice32_set_snoc _ _ _ _ (by wnf_omega) (by wnf_omega)]
          rw [slice32_cons ss p2.toNat mid.toNat (by wnf_omega) (by wnf_omega)] at hperm2
          exact perm_step_left hperm2
    · ftactic =>
        have hp2Eq : p2.toNat = mid.toNat := by wnf_omega
        rw [hp2Eq, Nat.sub_self, slice32_zero, List.append_nil] at hperm2
        exact ac_merge_run_tail_right Γ src dst lo mid hi qInit o2 ss ds ds2 R ml2 Q X
          hlomid hmidq hqhi hhiss hhids hfss hfds hdl2 (hp2Eq ▸ ho2Eq) htkLo2 hperm2 hml2 hQ

/-- `ac_merge_run` satisfies `mergeRunSpec`. -/
public theorem ac_merge_run_wp (Γ : Env) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ ac_merge_run_body xs m Q X := by
  rintro ⟨src, dst, lo, mid, hi, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hlomid, hmidhi, hhiss, hhids, hfss, hfds, hQ⟩
  unfold Func.wp ac_merge_run_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64, i64])
        (fun (p, q, o, ()) ml => ∃ ds' : List (BitVec 32),
          ds'.length = ds.length ∧
          lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
          mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
          o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat) ∧
          ds'.take lo.toNat = ds.take lo.toNat ∧
          List.Perm
            (slice32 ds' lo.toNat (o.toNat - lo.toNat) ++
              slice32 ss p.toNat (mid.toNat - p.toNat) ++
              slice32 ss q.toNat (hi.toNat - q.toNat))
            (slice32 ss lo.toNat (hi.toNat - lo.toNat)) ∧
          (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) ml)
        (fun (p, q, _, ()) _ => (mid.toNat - p.toNat) + (hi.toNat - q.toNat))
        (fun J hJ => ?_) (fun J (p, q, o, ()) ml hi1 ih1 => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨ds, rfl, Nat.le_refl _, hlomid, Nat.le_refl _, hmidhi, by wnf_omega,
              rfl, ?_, hm⟩
            rw [Nat.sub_self, slice32_zero, List.nil_append,
              slice32_append_eq ss lo.toNat mid.toNat hi.toNat hlomid hmidhi]
      · rcases hi1 with ⟨ds', hdl, hlop, hpmid, hmidq, hqhi, hoEq, htkLo, hperm, hml⟩
        sym =>
          fsteps
          · tactic => wnf_omega
          · tactic =>
              rename_i hpLt hqLt mm pk hpkeq hpk hmem
              have hp1 : (p + 1).toNat = p.toNat + 1 := by wnf_omega
              have ho1 : (o + 1).toNat = o.toNat + 1 := by wnf_omega
              refine ⟨pk, by wnf_omega, by wnf_omega, by wnf_omega, hmidq, hqhi,
                by wnf_omega, ?_, ?_, by framecalc⟩
              · rw [hpkeq, List.take_set_of_le (by wnf_omega)]; exact htkLo
              · rw [ho1, hp1, hpkeq, slice32_set_snoc _ _ _ _ (by wnf_omega) (by wnf_omega)]
                rw [slice32_cons ss p.toNat mid.toNat (by wnf_omega) (by wnf_omega)] at hperm
                exact perm_step_left hperm
          · tactic => wnf_omega
          · tactic =>
              rename_i hpLt hqLt mm pk hpkeq hpk hmem
              have hq1 : (q + 1).toNat = q.toNat + 1 := by wnf_omega
              have ho1 : (o + 1).toNat = o.toNat + 1 := by wnf_omega
              refine ⟨pk, by wnf_omega, hlop, hpmid, by wnf_omega, by wnf_omega,
                by wnf_omega, ?_, ?_, by framecalc⟩
              · rw [hpkeq, List.take_set_of_le (by wnf_omega)]; exact htkLo
              · rw [ho1, hq1, hpkeq, slice32_set_snoc _ _ _ _ (by wnf_omega) (by wnf_omega)]
                rw [slice32_cons ss q.toNat hi.toNat (by wnf_omega) (by wnf_omega)] at hperm
                exact perm_step_right hperm
          · ftactic =>
              dsimp only [Blocks.get_here]
              exact ac_merge_run_tails Γ src dst lo mid hi p q o ss ds ds' R ml Q X
                hlomid hmidhi hlop hpmid hmidq hqhi hhiss hhids hfss hfds
                hdl hoEq htkLo hperm hml hQ
          · ftactic =>
              dsimp only [Blocks.get_here]
              exact ac_merge_run_tails Γ src dst lo mid hi p q o ss ds ds' R ml Q X
                hlomid hmidhi hlop hpmid hmidq hqhi hhiss hhids hfss hfds
                hdl hoEq htkLo hperm hml hQ

private theorem merge_pass_combine {ss ds ds' : List (BitVec 32)} {lo hi : Nat}
    (hlo : lo ≤ hi)
    (hprev : List.Perm (ds.take lo) (ss.take lo))
    (htk : ds'.take lo = ds.take lo)
    (hrun : List.Perm (slice32 ds' lo (hi - lo)) (slice32 ss lo (hi - lo))) :
    List.Perm (ds'.take hi) (ss.take hi) := by
  rw [take_eq_take_append_slice32 ds' lo hi hlo, take_eq_take_append_slice32 ss lo hi hlo, htk]
  exact hprev.append hrun

/-- `ac_merge_pass` satisfies `mergePassSpec`. -/
public theorem ac_merge_pass_wp (Γ : Env) (hRun : Γ.Has "ac_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ ac_merge_pass_body xs m Q X := by
  rintro ⟨src, dst, n, width, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hw1, hwn, hnss, hnds, hfss, hfds, hQ⟩
  unfold Func.wp ac_merge_pass_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (lo, ()) ml => ∃ ds' : List (BitVec 32),
          ds'.length = ds.length ∧
          lo.toNat ≤ n.toNat ∧
          List.Perm (ds'.take lo.toNat) (ss.take lo.toNat) ∧
          (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) ml)
        (fun (lo, ()) _ => n.toNat - lo.toNat)
        (fun J hJ => ?_) (fun J (lo, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ds, rfl, Nat.zero_le _, List.Perm.refl _, hm⟩
      · rcases hi with ⟨ds', hdl, hlon, hperm, hml⟩
        sym =>
          fsteps
          · fcall hRun
            rename_i ds2 ml2 hdl2 htk2 hrun2
            fsteps
            · tactic => wnf_omega
            · tactic =>
                exact ⟨ds2, hdl2.trans hdl, Nat.le_refl _,
                  merge_pass_combine (by wnf_omega) hperm htk2 hrun2, by framecalc⟩
          · fcall hRun
            rename_i ds2 ml2 hdl2 htk2 hrun2
            fsteps
            · tactic => wnf_omega
            · tactic =>
                exact ⟨ds2, hdl2.trans hdl, Nat.le_refl _,
                  merge_pass_combine (by wnf_omega) hperm htk2 hrun2, by framecalc⟩
          · fcall hRun
            rename_i ds2 ml2 hdl2 htk2 hrun2
            fsteps
            · tactic => wnf_omega
            · tactic =>
                exact ⟨ds2, hdl2.trans hdl, by wnf_omega,
                  merge_pass_combine (by wnf_omega) hperm htk2 hrun2, by framecalc⟩
          · tactic =>
              have hloEq : lo.toNat = n.toNat := by wnf_omega
              exact hQ ds' ml hdl (hloEq ▸ hperm) hml

/-- `ac_sort_u32` satisfies `sortSpec`. -/
public theorem ac_sort_u32_wp (Γ : Env)
    (hPass : Γ.Has "ac_merge_pass" mergePassSpec)
    (hCopy : Γ.Has "ac_copy_u32" copySpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ ac_sort_u32_body xs m Q X := by
  rintro ⟨arr, tmp, n, ⟨⟩⟩ mem Q X ⟨as0, ts0, R, hm, hna, hnt, hfa, hft, hQ⟩
  unfold Func.wp ac_sort_u32_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (width, ()) ml => ∃ as' ts' : List (BitVec 32),
          as'.length = as0.length ∧ ts'.length = ts0.length ∧
          1 ≤ width.toNat ∧
          List.Perm (as'.take n.toNat) (as0.take n.toNat) ∧
          (array (t := i32) arr as' ⋆ array (t := i32) tmp ts' ⋆ R) ml)
        (fun (width, ()) _ => n.toNat - width.toNat)
        (fun J hJ => ?_) (fun J (width, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨as0, ts0, rfl, rfl, by decide, List.Perm.refl _, hm⟩
      · rcases hi with ⟨as', ts', hal, htl, hw1, hperm, hml⟩
        sym =>
          fsteps
          · fcall hPass
            rename_i ts1 ml1 htl1 hp1
            fsteps
            · fcall hPass
              rename_i as2 ml2 hal2 hp2
              fsteps
              · tactic => wnf_omega
              · tactic =>
                  exact ⟨as2, ts1, hal2.trans hal, htl1.trans htl, by wnf_omega,
                    hp2.trans (hp1.trans hperm), by framecalc⟩
            · fcall hCopy
              rename_i as2 ml2 hal2 htk2
              fsteps
              tactic =>
                refine hQ as2 ts1 ml2 (hal2.trans hal) (htl1.trans htl) ?_ (by framecalc)
                rw [htk2]
                exact hp1.trans hperm
          · tactic => exact hQ as' ts' ml hal htl hperm hml

private theorem flag_bne_true {flags : BitVec 32} {k : Nat} (_hk : k < 2 ^ 32)
    (h : ¬ flags &&& OfNat.ofNat k = 0) :
    (flags &&& BitVec.ofNat 32 k != 0#32) = true := by
  rw [BitVec.ofNat_eq_ofNat] at h; exact bne_iff_ne.mpr h

private theorem flag_bne_false {flags : BitVec 32} {k : Nat} (_hk : k < 2 ^ 32)
    (h : flags &&& OfNat.ofNat k = 0) :
    (flags &&& BitVec.ofNat 32 k != 0#32) = false := by
  rw [BitVec.ofNat_eq_ofNat] at h
  change (flags &&& BitVec.ofNat 32 k != (0 : BitVec 32)) = false
  rw [h]; rfl

/-- `ac_norm_seq` satisfies `normSeqSpec`. -/
public theorem ac_norm_seq_wp (Γ : Env)
    (hErase0 : Γ.Has "ac_erase0" erase0Spec)
    (hSort : Γ.Has "ac_sort_u32" sortSpec)
    (hDedup : Γ.Has "ac_erase_dup" eraseDupSpec) :
    ∀ xs m Q X, normSeqSpec xs m Q X → Func.wp Γ ac_norm_seq_body xs m Q X := by
  rintro ⟨arr, tmp, n, flags, ⟨⟩⟩ mem Q X ⟨as0, ts0, R, hm, hn1, hna, hnt, hfa, hft, hQ⟩
  unfold Func.wp ac_norm_seq_body
  sym =>
    fsteps
    · fcall hErase0
      rename_i n1 as1 ml1 hal1 hn1_ge hn1_le htk1
      fsteps
      · fcall hSort
        rename_i as2 ts2 ml2 hal2 htl2 hp2
        fsteps
        · fcall hDedup
          rename_i n3 as3 ml3 hal3 hn3_ge hn3_le htk3
          fsteps
          tactic =>
            refine hQ n3 as3 ts2 ml3 (hal3.trans (hal2.trans hal1)) htl2 hn3_ge (by wnf_omega)
              ⟨as1.take n1.toNat, as2.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp only [↓reduceIte, htk1]
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp only [↓reduceIte, hp2]
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp only [↓reduceIte, htk3]
        · tactic =>
            refine hQ n1 as2 ts2 ml2 (hal2.trans hal1) htl2 hn1_ge hn1_le
              ⟨as1.take n1.toNat, as2.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp only [↓reduceIte, htk1]
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp only [↓reduceIte, hp2]
            · rw [flag_bne_false (by decide) hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      · fcall hDedup
        rename_i n3 as3 ml3 hal3 hn3_ge hn3_le htk3
        fsteps
        tactic =>
          refine hQ n3 as3 ts0 ml3 (hal3.trans hal1) rfl hn3_ge (by wnf_omega)
            ⟨as1.take n1.toNat, as1.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp only [↓reduceIte, htk1]
          · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp only [Bool.false_eq_true,
              ↓reduceIte]
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp only [↓reduceIte, htk3]
      · tactic =>
          refine hQ n1 as1 ts0 ml1 hal1 rfl hn1_ge hn1_le
            ⟨as1.take n1.toNat, as1.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp only [↓reduceIte, htk1]
          · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp only [Bool.false_eq_true,
              ↓reduceIte]
          · rw [flag_bne_false (by decide) hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    · fcall hSort
      rename_i as2 ts2 ml2 hal2 htl2 hp2
      fsteps
      · fcall hDedup
        rename_i n3 as3 ml3 hal3 hn3_ge hn3_le htk3
        fsteps
        tactic =>
          refine hQ n3 as3 ts2 ml3 (hal3.trans hal2) htl2 hn3_ge hn3_le
            ⟨as0.take n.toNat, as2.take n.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp only [Bool.false_eq_true,
              ↓reduceIte]
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp only [↓reduceIte, hp2]
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp only [↓reduceIte, htk3]
      · tactic =>
          refine hQ n as2 ts2 ml2 hal2 htl2 hn1 (Nat.le_refl _)
            ⟨as0.take n.toNat, as2.take n.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp only [Bool.false_eq_true,
              ↓reduceIte]
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp only [↓reduceIte, hp2]
          · rw [flag_bne_false (by decide) hc]; simp only [Bool.false_eq_true, ↓reduceIte]
    · fcall hDedup
      rename_i n3 as3 ml3 hal3 hn3_ge hn3_le htk3
      fsteps
      tactic =>
        refine hQ n3 as3 ts0 ml3 hal3 rfl hn3_ge hn3_le
          ⟨as0.take n.toNat, as0.take n.toNat, ?_, ?_, ?_⟩ (by framecalc)
        · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp only [Bool.false_eq_true,
            ↓reduceIte]
        · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp only [Bool.false_eq_true,
            ↓reduceIte]
        · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp only [↓reduceIte, htk3]
    · tactic =>
        refine hQ n as0 ts0 mem rfl rfl hn1 (Nat.le_refl _)
          ⟨as0.take n.toNat, as0.take n.toNat, ?_, ?_, ?_⟩ hm
        · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp only [Bool.false_eq_true,
            ↓reduceIte]
        · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp only [Bool.false_eq_true,
            ↓reduceIte]
        · rw [flag_bne_false (by decide) hc]; simp only [Bool.false_eq_true, ↓reduceIte]

end LeanQbe.T.Examples.GrindCheckers.AC
