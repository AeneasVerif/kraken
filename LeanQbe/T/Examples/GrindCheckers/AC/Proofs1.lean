/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.AC.Proofs1`: FrameCalc WP proofs for AC normalization & sorting primitives

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`) for the 9 core C0 functions:
`ac_copy_u32`, `ac_flatten_rpn`, `ac_erase0`, `ac_merge_run`, `ac_merge_pass`, `ac_sort_u32`,
`ac_erase_dup`, `ac_norm_seq`, and `ac_seq_eq`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure List & Slice32 Helpers -/

private theorem idx32_nat (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by
  omega

private theorem idx32_bv (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by
  bv_omega

private theorem idx32_add_bv (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  bv_omega

private theorem idx32_add_nat (a b : Nat) (h : a + b < 2 ^ 60) :
    (a + b) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = a + b := by
  omega

private theorem drop_succ_of_drop_eq {α : Type} {xs ys : List α} {i : Nat}
    (h : xs.drop i = ys.drop i) : xs.drop (i + 1) = ys.drop (i + 1) := by
  simpa [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) h

private theorem take_set_self_snoc {α : Type} (xs : List α) (w : Nat) (v : α)
    (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self hw, Option.toList_some,
    List.take_set_of_le (Nat.le_refl _)]

private theorem drop_set_of_lt {α : Type} (xs : List α) (w i : Nat) (v : α) (hw : w < i) :
    (xs.set w v).drop i = xs.drop i := by
  induction xs generalizing w i with
  | nil => simp
  | cons x rest ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases w with
      | zero => simp
      | succ w => simp [ih w i (by omega)]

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

private theorem slice32_zero (xs : List (BitVec 32)) (lo : Nat) :
    slice32 xs lo 0 = [] := by
  simp [slice32]

private theorem slice32_snoc (xs : List (BitVec 32)) (off i : Nat)
    (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := by
  simp only [slice32]
  rw [List.take_add_one]
  have hlt : i < (xs.drop off).length := by rw [List.length_drop]; omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]

private theorem take_eq_take_append_slice32 (xs : List (BitVec 32)) (lo hi : Nat) (h : lo ≤ hi) :
    xs.take hi = xs.take lo ++ slice32 xs lo (hi - lo) := by
  have hsum : hi = lo + (hi - lo) := by omega
  conv => lhs; rw [hsum, List.take_add]
  rfl

private theorem slice32_set_snoc (xs : List (BitVec 32)) (lo o : Nat) (v : BitVec 32)
    (hlo : lo ≤ o) (ho : o < xs.length) :
    slice32 (xs.set o v) lo (o + 1 - lo) = slice32 xs lo (o - lo) ++ [v] := by
  have h1 := take_eq_take_append_slice32 (xs.set o v) lo (o + 1) (by omega)
  have h2 := take_eq_take_append_slice32 xs lo o hlo
  rw [take_set_self_snoc xs o v ho, List.take_set_of_le hlo, h2, List.append_assoc] at h1
  exact ((List.append_right_inj _).mp h1).symm

private theorem slice32_cons (xs : List (BitVec 32)) (p mid : Nat) (hp : p < mid)
    (hmid : mid ≤ xs.length) :
    slice32 xs p (mid - p) = xs[p] :: slice32 xs (p + 1) (mid - (p + 1)) := by
  have hlt : p < xs.length := by omega
  have hsub : mid - p = (mid - (p + 1)) + 1 := by omega
  simp only [slice32]
  rw [List.drop_eq_getElem_cons hlt, hsub, List.take_succ_cons]

private theorem slice32_append_eq (xs : List (BitVec 32)) (lo mid hi : Nat)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    slice32 xs lo (mid - lo) ++ slice32 xs mid (hi - mid) = slice32 xs lo (hi - lo) := by
  simp only [slice32]
  have hsum : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hsum, List.take_add, List.drop_drop, show lo + (mid - lo) = mid by omega]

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
          · tactic => bv_omega
          · tactic =>
              rename_i hlt mm pk hpkeq hpk hmem
              have hi60 : i.toNat < 2 ^ 60 := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              simp only [idx32_bv _ hi60] at hpkeq
              refine ⟨pk, by omega, by omega, ?_, by framecalc⟩
              rw [hi1, hpkeq, take_set_self_snoc _ _ _ (by omega), htk,
                List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
          · tactic =>
              have heq : i.toNat = n.toNat := by omega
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
            · tactic => bv_omega
            · tactic =>
                have hi60 : i.toNat < 2 ^ 60 := by omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                simp only [idx32_nat _ hi60] at hc
                refine ⟨rfl, by omega, ?_⟩
                rw [hi1, List.take_add_one, List.take_add_one, htk,
                  List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
                  Option.toList_some, Option.toList_some, hc]
            · tactic => exact Or.inr rfl
            · tactic =>
                intro _
                have hiEq : i.toNat = na.toNat := by omega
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
            exact ⟨os, [], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp,
              hoffCap, by simp [slice32], by simp, hm⟩
      · rcases hi with ⟨os', vars, hol, hile, hdvl, hdil, hwEq, hwCap, hfold, htk, hml⟩
        sym =>
          fsteps
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic => bv_omega
          · tactic =>
              rename_i hlt htokLt mm pk hpkeq hpk hmem
              have hidx60 : tokOff.toNat + i.toNat < 2 ^ 60 := by omega
              have hw60 : w.toNat < 2 ^ 60 := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hw1 : (w + 1).toNat = w.toNat + 1 := by bv_omega
              have hd1 : (depth + 1).toNat = depth.toNat + 1 := by bv_omega
              simp only [idx32_add_nat _ _ hidx60, idx32_add_bv _ _ hidx60, idx32_bv _ hw60]
                at htokLt hpkeq
              have hltTok : ps[tokOff.toNat + i.toNat].toNat < 2147483648 := by
                simpa [BitVec.ult] using htokLt
              refine ⟨pk, vars ++ [ps[tokOff.toNat + i.toNat]], by omega, by omega,
                by simp; omega, by omega, by simp; omega, by bv_omega, ?_, ?_, by framecalc⟩
              · rw [hi1, slice32_snoc _ _ _ (by omega), List.foldl_append, hfold, hd1]
                simp [rpnFlatStep, hltTok]
              · rw [hw1, hpkeq, take_set_self_snoc _ _ _ (by omega), htk, List.append_assoc]
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic => bv_omega
          · tactic =>
              rename_i hlt htokGe htokEq
              have hidx60 : tokOff.toNat + i.toNat < 2 ^ 60 := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hd2 : 2 ≤ depth.toNat := by simpa [BitVec.ule, BitVec.ult] using hc
              have hdSub : (depth - 1).toNat = depth.toNat - 1 := by bv_omega
              simp only [idx32_add_nat _ _ hidx60] at htokGe htokEq
              have hgeTok : ¬ ps[tokOff.toNat + i.toNat].toNat < 2147483648 := by
                simpa [BitVec.ult] using htokGe
              refine ⟨os', vars, hol, by omega, by omega, by omega, hwEq, hwCap, ?_, htk, hml⟩
              rw [hi1, slice32_snoc _ _ _ (by omega), List.foldl_append, hfold, hdSub]
              simp [rpnFlatStep, htokEq, hd2]
          · tactic => exact hQ _ os' ml hol hml (fun h => absurd rfl h)
          · tactic =>
              rename_i hge
              have hiEq : i.toNat = nToks.toNat := by omega
              have hdEq : depth.toNat = 1 := by
                have := congrArg BitVec.toNat hc; simpa using this
              refine hQ w os' ml hol hml fun _ => ⟨vars, by omega, hwCap, ?_, htk⟩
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
          · tactic => bv_omega
          · tactic =>
              rename_i hlt mm pk hpkeq hpk hmem
              have hi60 : i.toNat < 2 ^ 60 := by omega
              have hw60 : w.toNat < 2 ^ 60 := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              have hw1 : (w + 1).toNat = w.toNat + 1 := by bv_omega
              simp only [idx32_bv _ hi60, idx32_nat _ hi60, idx32_bv _ hw60] at hc hpkeq
              have helem : as'[i.toNat] = as0[i.toNat] :=
                getElem_eq_of_drop_eq hdr (by omega) (by omega)
              rw [helem] at hc hpkeq
              have hbne : (as0[i.toNat] != 0#32) = true := bne_iff_ne.mpr hc
              refine ⟨pk, by omega, by omega, by omega, ?_, ?_, by framecalc⟩
              · rw [hw1, hi1, hpkeq, take_set_self_snoc _ _ _ (by omega), htk,
                  List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
                  List.filter_append, List.filter_cons]
                simp [hbne]
              · rw [hi1, hpkeq, drop_set_of_lt _ _ _ _ (by omega)]
                exact drop_succ_of_drop_eq hdr
          · tactic => bv_omega
          · tactic =>
              rename_i hlt
              have hi60 : i.toNat < 2 ^ 60 := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              simp only [idx32_nat _ hi60] at hc
              have helem : as'[i.toNat] = as0[i.toNat] :=
                getElem_eq_of_drop_eq hdr (by omega) (by omega)
              rw [helem] at hc
              refine ⟨as', hal, by omega, by omega, ?_, ?_, hml⟩
              · rw [hi1, List.take_add_one, List.getElem?_eq_getElem (by omega),
                  Option.toList_some, List.filter_append, List.filter_cons, hc]
                simpa using htk
              · rw [hi1]; exact drop_succ_of_drop_eq hdr
          · tactic =>
              rename_i hge mm pk hpkeq hpk hmem
              have hiEq : i.toNat = n.toNat := by omega
              have hwEq : w.toNat = 0 := by simpa using congrArg BitVec.toNat hc
              have hfEmpty : (as0.take n.toNat).filter (· != 0#32) = [] := by
                rw [← hiEq, ← htk, hwEq]; simp
              refine hQ 1#64 pk mm (by omega) (by decide) hn1 ?_ (by framecalc)
              rw [hpkeq]
              have hset : (as'.set 0 0#32).take 1 = [0#32] :=
                take_set_self_snoc as' 0 0#32 (by omega)
              change (as'.set (0 / 4) 0#32).take 1 = _
              simpa [erase0Bv32, hfEmpty] using hset
          · tactic =>
              rename_i hge
              have hiEq : i.toNat = n.toNat := by omega
              have hwPos : 1 ≤ w.toNat := by bv_omega
              have hfNe : ((as0.take n.toNat).filter (· != 0#32)).isEmpty = false := by
                rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, ← hiEq, ← htk,
                  List.length_take_of_le (by omega)]
                exact hwPos
              refine hQ w as' ml hal hwPos (by omega) ?_ hml
              rw [← hiEq] at hfNe ⊢
              unfold erase0Bv32
              rw [hfNe]
              exact htk

/-- `ac_erase_dup` satisfies `eraseDupSpec`. -/
public theorem ac_erase_dup_wp (Γ : Env) :
    ∀ xs m Q X, eraseDupSpec xs m Q X → Func.wp Γ ac_erase_dup_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn1, hna, hfa, hQ⟩
  unfold Func.wp ac_erase_dup_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hnEq1 : n.toNat = 1 := by
          have : n.toNat ≤ 1 := by simpa [BitVec.ule] using hc
          omega
        refine hQ n as0 mem rfl hn1 (Nat.le_refl _) ?_ hm
        rw [hnEq1]
        have hpos : 0 < as0.length := by omega
        rcases as0 with _ | ⟨x, rest⟩
        · simp at hpos
        · rfl
    · ftactic =>
        have hn2 : 2 ≤ n.toNat := by
          have : ¬ n.toNat ≤ 1 := by simpa [BitVec.ule] using hc
          omega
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
              refine ⟨as0, rfl, by decide, by decide, by decide, by omega, ?_, ?_, rfl, hm⟩
              · rcases as0 with _ | ⟨x, rest⟩
                · simp [List.length_nil] at hna; omega
                · rfl
              · rcases as0 with _ | ⟨x, rest⟩
                · simp [List.length_nil] at hna; omega
                · rfl
        · rcases hi with ⟨as', hal, hw1, hwi, hi1_ge, hin, hprev, htk, hdr, hml⟩
          sym =>
            fsteps
            · tactic => bv_omega
            · tactic =>
                rename_i hlt mm pk hpkeq hpk hmem
                have hi60 : i.toNat < 2 ^ 60 := by omega
                have hw60 : w.toNat < 2 ^ 60 := by omega
                have hiNext : (i + 1).toNat = i.toNat + 1 := by bv_omega
                have hwNext : (w + 1).toNat = w.toNat + 1 := by bv_omega
                simp only [idx32_bv _ hi60, idx32_nat _ hi60, idx32_bv _ hw60] at hc hpkeq
                have helem : as'[i.toNat] = as0[i.toNat] :=
                  getElem_eq_of_drop_eq hdr (by omega) (by omega)
                rw [helem] at hc hpkeq
                have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
                    dedupBv32 (as0.take i.toNat) ++ [as0[i.toNat]] := by
                  rcases htake0 : as0.take i.toNat with _ | ⟨x0, rest0⟩
                  · have h0 := congrArg List.length htake0
                    rw [List.length_take, List.length_nil] at h0; omega
                  · have hsnoc : as0.take (i.toNat + 1) = (x0 :: rest0) ++ [as0[i.toNat]] := by
                      rw [← htake0, List.take_add_one, List.getElem?_eq_getElem (by omega),
                        Option.toList_some]
                    rw [hsnoc]
                    simp only [dedupBv32, List.cons_append, dedupAux_snoc]
                    have hlastEq : (x0 :: dedupAux x0 rest0).getLastD 0#32 =
                        (dedupAux x0 rest0).getLastD x0 := by
                      cases dedupAux x0 rest0 <;> rfl
                    rw [htake0] at hprev
                    dsimp only [dedupBv32] at hprev
                    rw [hlastEq] at hprev
                    have hbeqF : (as0[i.toNat] == (dedupAux x0 rest0).getLastD x0) = false :=
                      beq_false_of_ne (hprev ▸ hc)
                    rw [hbeqF]; simp
                refine ⟨pk, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_,
                  by framecalc⟩
                · rw [getElem_eq_of_idx_eq as' _ (by omega) (idx32_bv _ hi60),
                    helem, hiNext, hdedupStep, List.getLastD_concat]
                · rw [hwNext, hiNext, hpkeq, take_set_self_snoc _ _ _ (by omega), htk, hdedupStep]
                · rw [hiNext, hpkeq, drop_set_of_lt _ _ _ _ (by omega)]
                  exact drop_succ_of_drop_eq hdr
            · tactic => bv_omega
            · tactic =>
                rename_i hlt
                have hi60 : i.toNat < 2 ^ 60 := by omega
                have hiNext : (i + 1).toNat = i.toNat + 1 := by bv_omega
                simp only [idx32_nat _ hi60] at hc
                have helem : as'[i.toNat] = as0[i.toNat] :=
                  getElem_eq_of_drop_eq hdr (by omega) (by omega)
                rw [helem] at hc
                have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
                    dedupBv32 (as0.take i.toNat) := by
                  rcases htake0 : as0.take i.toNat with _ | ⟨x0, rest0⟩
                  · have h0 := congrArg List.length htake0
                    rw [List.length_take, List.length_nil] at h0; omega
                  · have hsnoc : as0.take (i.toNat + 1) = (x0 :: rest0) ++ [as0[i.toNat]] := by
                      rw [← htake0, List.take_add_one, List.getElem?_eq_getElem (by omega),
                        Option.toList_some]
                    rw [hsnoc]
                    simp only [dedupBv32, List.cons_append, dedupAux_snoc]
                    have hlastEq : (x0 :: dedupAux x0 rest0).getLastD 0#32 =
                        (dedupAux x0 rest0).getLastD x0 := by
                      cases dedupAux x0 rest0 <;> rfl
                    rw [htake0] at hprev
                    dsimp only [dedupBv32] at hprev
                    rw [hlastEq] at hprev
                    rw [hc, hprev, beq_self_eq_true]
                    rfl
                refine ⟨as', hal, hw1, by omega, by omega, by omega, ?_, ?_, ?_, hml⟩
                · rw [hiNext, hdedupStep]; exact hprev
                · rw [hiNext, hdedupStep]; exact htk
                · rw [hiNext]; exact drop_succ_of_drop_eq hdr
            · tactic =>
                have hiEq : i.toNat = n.toNat := by omega
                exact hQ w as' ml hal hw1 (by omega) (hiEq ▸ htk) hml

/-! ## 3. WP Proofs for `O(n log n)` Merge Sort & `ac_norm_seq` -/

private theorem perm_step_left {α : Type} {out xs ys rhs : List α} {x : α}
    (h : List.Perm (out ++ (x :: xs) ++ ys) rhs) :
    List.Perm ((out ++ [x]) ++ xs ++ ys) rhs := by
  simpa [List.append_assoc] using h

private theorem perm_step_right {α : Type} {out xs ys rhs : List α} {y : α}
    (h : List.Perm (out ++ xs ++ (y :: ys)) rhs) :
    List.Perm ((out ++ [y]) ++ xs ++ ys) rhs := by
  have hswap : List.Perm ([y] ++ xs) (xs ++ [y]) := List.perm_append_comm
  have h1 : List.Perm ((out ++ [y]) ++ xs ++ ys) (out ++ ([y] ++ xs) ++ ys) := by
    simp [List.append_assoc]
  have h2 : List.Perm (out ++ ([y] ++ xs) ++ ys) (out ++ (xs ++ [y]) ++ ys) :=
    (List.Perm.refl out).append hswap |>.append (List.Perm.refl ys)
  have h3 : out ++ (xs ++ [y]) ++ ys = out ++ xs ++ (y :: ys) := by
    simp [List.append_assoc]
  exact h1.trans (h2.trans (h3 ▸ h))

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
            refine ⟨ds, rfl, Nat.le_refl _, hlomid, Nat.le_refl _, hmidhi, by omega, rfl, ?_, hm⟩
            rw [Nat.sub_self, slice32_zero, List.nil_append,
              slice32_append_eq ss lo.toNat mid.toNat hi.toNat hlomid hmidhi]
      · rcases hi1 with ⟨ds', hdl, hlop, hpmid, hmidq, hqhi, hoEq, htkLo, hperm, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hpLt hqLt mm pk hpkeq hpk hmem
              have hp60 : p.toNat < 2 ^ 60 := by omega
              have ho60 : o.toNat < 2 ^ 60 := by omega
              have hp1 : (p + 1).toNat = p.toNat + 1 := by bv_omega
              have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
              simp only [idx32_bv _ hp60, idx32_bv _ ho60] at hpkeq
              refine ⟨pk, by omega, by omega, by omega, hmidq, hqhi, by omega, ?_, ?_,
                by framecalc⟩
              · rw [hpkeq, List.take_set_of_le (by omega)]; exact htkLo
              · rw [ho1, hp1, hpkeq, slice32_set_snoc _ _ _ _ (by omega) (by omega)]
                rw [slice32_cons ss p.toNat mid.toNat (by omega) (by omega)] at hperm
                exact perm_step_left hperm
          · tactic => bv_omega
          · tactic =>
              rename_i hpLt hqLt mm pk hpkeq hpk hmem
              have hq60 : q.toNat < 2 ^ 60 := by omega
              have ho60 : o.toNat < 2 ^ 60 := by omega
              have hq1 : (q + 1).toNat = q.toNat + 1 := by bv_omega
              have ho1 : (o + 1).toNat = o.toNat + 1 := by bv_omega
              simp only [idx32_bv _ hq60, idx32_bv _ ho60] at hpkeq
              refine ⟨pk, by omega, hlop, hpmid, by omega, by omega, by omega, ?_, ?_,
                by framecalc⟩
              · rw [hpkeq, List.take_set_of_le (by omega)]; exact htkLo
              · rw [ho1, hq1, hpkeq, slice32_set_snoc _ _ _ _ (by omega) (by omega)]
                rw [slice32_cons ss q.toNat hi.toNat (by omega) (by omega)] at hperm
                exact perm_step_right hperm
          · ftactic =>
              dsimp only [Blocks.get_here]
              refine wp_loop_inv (ts := [i64, i64])
                (fun (p2, o2, ()) ml2 => ∃ ds2 : List (BitVec 32),
                  ds2.length = ds.length ∧
                  lo.toNat ≤ p2.toNat ∧ p2.toNat ≤ mid.toNat ∧
                  o2.toNat = lo.toNat + (p2.toNat - lo.toNat) + (q.toNat - mid.toNat) ∧
                  ds2.take lo.toNat = ds.take lo.toNat ∧
                  List.Perm
                    (slice32 ds2 lo.toNat (o2.toNat - lo.toNat) ++
                      slice32 ss p2.toNat (mid.toNat - p2.toNat) ++
                      slice32 ss q.toNat (hi.toNat - q.toNat))
                    (slice32 ss lo.toNat (hi.toNat - lo.toNat)) ∧
                  (array (t := i32) src ss ⋆ array (t := i32) dst ds2 ⋆ R) ml2)
                (fun (p2, _, ()) _ => mid.toNat - p2.toNat)
                (fun J2 hJ2 => hJ2 (p, o, ()) ml ⟨ds', hdl, hlop, hpmid, hoEq, htkLo, hperm, hml⟩)
                (fun J2 (p2, o2, ()) ml2 hi2 ih2 => ?_)
              rcases hi2 with ⟨ds2, hdl2, hlop2, hpmid2, ho2Eq, htkLo2, hperm2, hml2⟩
              sym =>
                fsteps_nogrp
                · tactic => bv_omega
                · tactic =>
                    rename_i hp2Lt mm pk hpkeq hpk hmem
                    have hp60 : p2.toNat < 2 ^ 60 := by omega
                    have ho60 : o2.toNat < 2 ^ 60 := by omega
                    have hp1 : (p2 + 1).toNat = p2.toNat + 1 := by bv_omega
                    have ho1 : (o2 + 1).toNat = o2.toNat + 1 := by bv_omega
                    simp only [idx32_bv _ hp60, idx32_bv _ ho60] at hpkeq
                    refine ⟨pk, by omega, by omega, by omega, by omega, ?_, ?_, by framecalc⟩
                    · rw [hpkeq, List.take_set_of_le (by omega)]; exact htkLo2
                    · rw [ho1, hp1, hpkeq, slice32_set_snoc _ _ _ _ (by omega) (by omega)]
                      rw [slice32_cons ss p2.toNat mid.toNat (by omega) (by omega)] at hperm2
                      exact perm_step_left hperm2
                · ftactic =>
                    dsimp only [Blocks.get_here]
                    have hp2Eq : p2.toNat = mid.toNat := by omega
                    rw [hp2Eq, Nat.sub_self, slice32_zero, List.append_nil] at hperm2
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
                      (fun J3 hJ3 => hJ3 (q, o2, ()) ml2
                        ⟨ds2, hdl2, hmidq, hqhi, hp2Eq ▸ ho2Eq, htkLo2, hperm2, hml2⟩)
                      (fun J3 (q3, o3, ()) ml3 hi3 ih3 => ?_)
                    rcases hi3 with ⟨ds3, hdl3, hmidq3, hqhi3, ho3Eq, htkLo3, hperm3, hml3⟩
                    sym =>
                      fsteps
                      · tactic => bv_omega
                      · tactic =>
                          rename_i hq3Lt mm pk hpkeq hpk hmem
                          have hq60 : q3.toNat < 2 ^ 60 := by omega
                          have ho60 : o3.toNat < 2 ^ 60 := by omega
                          have hq1 : (q3 + 1).toNat = q3.toNat + 1 := by bv_omega
                          have ho1 : (o3 + 1).toNat = o3.toNat + 1 := by bv_omega
                          simp only [idx32_bv _ hq60, idx32_bv _ ho60] at hpkeq
                          refine ⟨pk, by omega, by omega, by omega, by omega, ?_, ?_,
                            by framecalc⟩
                          · rw [hpkeq, List.take_set_of_le (by omega)]; exact htkLo3
                          · rw [ho1, hq1, hpkeq, slice32_set_snoc _ _ _ _ (by omega) (by omega)]
                            rw [slice32_cons ss q3.toNat hi.toNat (by omega) (by omega)] at hperm3
                            have hp' : List.Perm
                                (slice32 ds3 lo.toNat (o3.toNat - lo.toNat) ++ [] ++
                                  (ss[q3.toNat] :: slice32 ss (q3.toNat + 1)
                                    (hi.toNat - (q3.toNat + 1))))
                                (slice32 ss lo.toNat (hi.toNat - lo.toNat)) := by
                              simpa using hperm3
                            simpa using perm_step_right hp'
                      · tactic =>
                          have hq3Eq : q3.toNat = hi.toNat := by omega
                          have ho3Hi : o3.toNat = hi.toNat := by omega
                          rw [hq3Eq, ho3Hi, Nat.sub_self, slice32_zero, List.append_nil] at hperm3
                          exact hQ ds3 ml3 hdl3 htkLo3 hperm3 hml3
          · ftactic =>
              dsimp only [Blocks.get_here]
              have hpEq : p.toNat = mid.toNat := by omega
              refine wp_loop_inv (ts := [i64, i64])
                (fun (p2, o2, ()) ml2 => p2 = p ∧ o2 = o ∧ ml2 = ml)
                (fun (p2, _, ()) _ => mid.toNat - p2.toNat)
                (fun J2 hJ2 => hJ2 (p, o, ()) ml ⟨rfl, rfl, rfl⟩)
                (fun J2 (p2, o2, ()) ml2 hi2 _ => ?_)
              rcases hi2 with ⟨rfl, rfl, rfl⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  dsimp only [Blocks.get_here]
                  rw [hpEq, Nat.sub_self, slice32_zero, List.append_nil] at hperm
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
                    (fun J3 hJ3 => hJ3 (q, o2, ()) ml2
                      ⟨ds', hdl, hmidq, hqhi, hpEq ▸ hoEq, htkLo, hperm, hml⟩)
                    (fun J3 (q3, o3, ()) ml3 hi3 ih3 => ?_)
                  rcases hi3 with ⟨ds3, hdl3, hmidq3, hqhi3, ho3Eq, htkLo3, hperm3, hml3⟩
                  sym =>
                    fsteps
                    · tactic => bv_omega
                    · tactic =>
                        rename_i hq3Lt mm pk hpkeq hpk hmem
                        have hq60 : q3.toNat < 2 ^ 60 := by omega
                        have ho60 : o3.toNat < 2 ^ 60 := by omega
                        have hq1 : (q3 + 1).toNat = q3.toNat + 1 := by bv_omega
                        have ho1 : (o3 + 1).toNat = o3.toNat + 1 := by bv_omega
                        simp only [idx32_bv _ hq60, idx32_bv _ ho60] at hpkeq
                        refine ⟨pk, by omega, by omega, by omega, by omega, ?_, ?_,
                          by framecalc⟩
                        · rw [hpkeq, List.take_set_of_le (by omega)]; exact htkLo3
                        · rw [ho1, hq1, hpkeq, slice32_set_snoc _ _ _ _ (by omega) (by omega)]
                          rw [slice32_cons ss q3.toNat hi.toNat (by omega) (by omega)] at hperm3
                          have hp' : List.Perm
                              (slice32 ds3 lo.toNat (o3.toNat - lo.toNat) ++ [] ++
                                (ss[q3.toNat] :: slice32 ss (q3.toNat + 1)
                                  (hi.toNat - (q3.toNat + 1))))
                              (slice32 ss lo.toNat (hi.toNat - lo.toNat)) := by
                            simpa using hperm3
                          simpa using perm_step_right hp'
                    · tactic =>
                        have hq3Eq : q3.toNat = hi.toNat := by omega
                        have ho3Hi : o3.toNat = hi.toNat := by omega
                        rw [hq3Eq, ho3Hi, Nat.sub_self, slice32_zero, List.append_nil] at hperm3
                        exact hQ ds3 ml3 hdl3 htkLo3 hperm3 hml3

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
            · tactic => bv_omega
            · tactic =>
                exact ⟨ds2, hdl2.trans hdl, Nat.le_refl _,
                  merge_pass_combine (by omega) hperm htk2 hrun2, by framecalc⟩
          · fcall hRun
            rename_i ds2 ml2 hdl2 htk2 hrun2
            fsteps
            · tactic => bv_omega
            · tactic =>
                exact ⟨ds2, hdl2.trans hdl, Nat.le_refl _,
                  merge_pass_combine (by omega) hperm htk2 hrun2, by framecalc⟩
          · fcall hRun
            rename_i ds2 ml2 hdl2 htk2 hrun2
            fsteps
            · tactic => bv_omega
            · tactic =>
                exact ⟨ds2, hdl2.trans hdl, by bv_omega,
                  merge_pass_combine (by bv_omega) hperm htk2 hrun2, by framecalc⟩
          · tactic =>
              have hloEq : lo.toNat = n.toNat := by omega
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
              · tactic => bv_omega
              · tactic =>
                  exact ⟨as2, ts1, hal2.trans hal, htl1.trans htl, by bv_omega,
                    hp2.trans (hp1.trans hperm), by framecalc⟩
            · fcall hCopy
              rename_i as2 ml2 hal2 htk2
              fsteps
              tactic =>
                refine hQ as2 ts1 ml2 (hal2.trans hal) (htl1.trans htl) ?_ (by framecalc)
                rw [htk2]
                exact hp1.trans hperm
          · tactic => exact hQ as' ts' ml hal htl hperm hml

private theorem flag_bne_true {flags : BitVec 32} {k : Nat} (hk : k < 2 ^ 32)
    (h : ¬ flags &&& OfNat.ofNat k = 0) :
    (flags &&& BitVec.ofNat 32 k != 0#32) = true := by
  have heq : BitVec.ofNat 32 k = (OfNat.ofNat k : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hk]
  rw [heq]; exact bne_iff_ne.mpr h

private theorem flag_bne_false {flags : BitVec 32} {k : Nat} (hk : k < 2 ^ 32)
    (h : flags &&& OfNat.ofNat k = 0) :
    (flags &&& BitVec.ofNat 32 k != 0#32) = false := by
  have heq : BitVec.ofNat 32 k = (OfNat.ofNat k : BitVec 32) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hk]
  rw [heq]
  change (flags &&& (OfNat.ofNat k : BitVec 32) != (0 : BitVec 32)) = false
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
            refine hQ n3 as3 ts2 ml3 (hal3.trans (hal2.trans hal1)) htl2 hn3_ge (by omega)
              ⟨as1.take n1.toNat, as2.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp [htk1]
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp [hp2]
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp [htk3]
        · tactic =>
            refine hQ n1 as2 ts2 ml2 (hal2.trans hal1) htl2 hn1_ge hn1_le
              ⟨as1.take n1.toNat, as2.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp [htk1]
            · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp [hp2]
            · rw [flag_bne_false (by decide) hc]; simp
      · fcall hDedup
        rename_i n3 as3 ml3 hal3 hn3_ge hn3_le htk3
        fsteps
        tactic =>
          refine hQ n3 as3 ts0 ml3 (hal3.trans hal1) rfl hn3_ge (by omega)
            ⟨as1.take n1.toNat, as1.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp [htk1]
          · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp [htk3]
      · tactic =>
          refine hQ n1 as1 ts0 ml1 hal1 rfl hn1_ge hn1_le
            ⟨as1.take n1.toNat, as1.take n1.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 4 = 0›]; simp [htk1]
          · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp
          · rw [flag_bne_false (by decide) hc]; simp
    · fcall hSort
      rename_i as2 ts2 ml2 hal2 htl2 hp2
      fsteps
      · fcall hDedup
        rename_i n3 as3 ml3 hal3 hn3_ge hn3_le htk3
        fsteps
        tactic =>
          refine hQ n3 as3 ts2 ml3 (hal3.trans hal2) htl2 hn3_ge hn3_le
            ⟨as0.take n.toNat, as2.take n.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp [hp2]
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp [htk3]
      · tactic =>
          refine hQ n as2 ts2 ml2 hal2 htl2 hn1 (Nat.le_refl _)
            ⟨as0.take n.toNat, as2.take n.toNat, ?_, ?_, ?_⟩ (by framecalc)
          · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp
          · rw [flag_bne_true (by decide) ‹¬ flags &&& 1 = 0›]; simp [hp2]
          · rw [flag_bne_false (by decide) hc]; simp
    · fcall hDedup
      rename_i n3 as3 ml3 hal3 hn3_ge hn3_le htk3
      fsteps
      tactic =>
        refine hQ n3 as3 ts0 ml3 hal3 rfl hn3_ge hn3_le
          ⟨as0.take n.toNat, as0.take n.toNat, ?_, ?_, ?_⟩ (by framecalc)
        · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp
        · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp
        · rw [flag_bne_true (by decide) ‹¬ flags &&& 2 = 0›]; simp [htk3]
    · tactic =>
        refine hQ n as0 ts0 mem rfl rfl hn1 (Nat.le_refl _)
          ⟨as0.take n.toNat, as0.take n.toNat, ?_, ?_, ?_⟩ hm
        · rw [flag_bne_false (by decide) ‹flags &&& 4 = 0›]; simp
        · rw [flag_bne_false (by decide) ‹flags &&& 1 = 0›]; simp
        · rw [flag_bne_false (by decide) hc]; simp

end LeanQbe.T.Examples.GrindCheckers.AC
