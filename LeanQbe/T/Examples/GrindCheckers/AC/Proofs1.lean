/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge

/-!
# `GrindCheckers.AC.Proofs1`: Direct WP proofs for AC normalization & sorting primitives

Proves `Func.wp` (`<= std3`) for the 9 core C0 functions:
`ac_copy_u32`, `ac_flatten_rpn`, `ac_erase0`, `ac_merge_run`, `ac_merge_pass`, `ac_sort_u32`,
`ac_erase_dup`, `ac_norm_seq`, and `ac_seq_eq`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Pure List, BitVec & Slice32 Helpers -/

private theorem addr_mul4_imm (p : BitVec 64) (i : Nat) (hi : i < 2 ^ 60) :
    p + BitVec.ofNat 64 i * 4#64 = p + BitVec.ofNat 64 (i32.bytes * i) := by
  rw [Common.addr_mul4, Common.toNat_ofNat_lt64 (Nat.lt_trans hi (by decide))]; rfl

private theorem drop_succ_of_drop_eq {α : Type} {xs ys : List α} {i : Nat}
    (h : xs.drop i = ys.drop i) : xs.drop (i + 1) = ys.drop (i + 1) := by
  simpa only [List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) h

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
  change BitVec 64 at dst src n
  unfold Func.wp ac_copy_u32_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧ i.toNat ≤ n.toNat ∧
      ds'.take i.toNat = ss.take i.toNat ∧
      (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) ml)
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps; exact hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, rfl, hm⟩)
    (fun J (i, ()) ml hi ih => ?_)
  change BitVec 64 at i
  rcases hi with ⟨ds', hdl, hle, htk, hml⟩
  clear hm
  fbranch hiLt hiGe
  · have hiSs : i.toNat < ss.length := Nat.lt_of_lt_of_le hiLt hns
    have hiDs : i.toNat < ds'.length := hdl.symm ▸ Nat.lt_of_lt_of_le hiLt hnd
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiSs hfs)
    c0_hstraight
    refine wp_load_array (t := i32) (i := i.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 src i) hiSs (by fperm hml) ?_
    refine wp_store_array (t := i32) (i := i.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 dst i) hiDs (by fperm hml) fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1
    c0_hsteps
    refine ih (i + 1, ()) m1 (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
      ⟨ds'.set i.toNat ss[i.toNat], by rw [List.length_set, hdl], hi1 ▸ hiLt, ?_, by fperm hm1⟩
    rw [hi1, take_set_succ _ _ _ hiDs, htk, List.take_add_one,
      List.getElem?_eq_getElem hiSs, Option.toList_some]
  · c0_hsteps
    have hiEq : i.toNat = n.toNat := Nat.le_antisymm hle hiGe
    exact hQ ds' ml hdl (hiEq ▸ htk) hml

/-- `ac_seq_eq` satisfies `seqEqSpec`. -/
public theorem ac_seq_eq_wp (Γ : Env) :
    ∀ xs m Q X, seqEqSpec xs m Q X → Func.wp Γ ac_seq_eq_body xs m Q X := by
  rintro ⟨a, na, b, nb, ⟨⟩⟩ mem Q X ⟨as0, bs0, R, hm, hna, hnb, hfa, hfb, hQ⟩
  change BitVec 64 at a na b nb
  unfold Func.wp ac_seq_eq_body
  fbranch hne heq
  · c0_hsteps; exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlenNat : na.toNat = nb.toNat := congrArg BitVec.toNat heq
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ na.toNat ∧ as0.take i.toNat = bs0.take i.toNat)
    (fun (i, ()) _ => na.toNat - i.toNat)
    (fun J hJ => by c0_hsteps; exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, rfl⟩)
    (fun J (i, ()) ml hi ih => ?_)
  change BitVec 64 at i
  rcases hi with ⟨rfl, hle, htk⟩
  fbranch hiLt hiGe
  · have hiA : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
    have hiB : i.toNat < bs0.length := Nat.lt_of_lt_of_le (hlenNat ▸ hiLt) hnb
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiA hfa)
    c0_hstraight
    refine wp_load_array (t := i32) (i := i.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 a i) hiA (by fperm hm) ?_
    c0_hstraight
    refine wp_load_array (t := i32) (i := i.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 b i) hiB (by fperm hm) ?_
    fbranch _hne_i heq_i
    · c0_hsteps; exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
    c0_hsteps
    refine ih (i + 1, ()) ml (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
      ⟨rfl, hi1 ▸ hiLt, ?_⟩
    rw [hi1, List.take_add_one, List.take_add_one, htk,
      List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
      Option.toList_some, Option.toList_some, heq_i]
  · c0_hsteps
    have hiEq : i.toNat = na.toNat := Nat.le_antisymm hle hiGe
    exact hQ 1#64 (Or.inr rfl) fun _ => by rw [← hiEq, ← hlenNat, ← hiEq]; exact htk

/-- `ac_flatten_rpn` satisfies `flattenRpnSpec`. -/
public theorem ac_flatten_rpn_wp (Γ : Env) :
    ∀ xs m Q X, flattenRpnSpec xs m Q X → Func.wp Γ ac_flatten_rpn_body xs m Q X := by
  rintro ⟨prob, tokOff, nToks, out, outOff, outCap, ⟨⟩⟩ mem Q X
    ⟨ps, os, R, hm, htoks, hoffCap, hcapLen, hfp, hfo, hQ⟩
  change BitVec 64 at prob tokOff nToks out outOff outCap
  unfold Func.wp ac_flatten_rpn_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (i, depth, w, ()) ml => ∃ (os' : List (BitVec 32)) (vars : List (BitVec 32)),
      os'.length = os.length ∧ i.toNat ≤ nToks.toNat ∧
      depth.toNat ≤ vars.length ∧ depth.toNat ≤ i.toNat ∧
      w.toNat = outOff.toNat + vars.length ∧ w.toNat ≤ outCap.toNat ∧
      (slice32 ps tokOff.toNat i.toNat).foldl rpnFlatStep (some (0, [])) =
        some (depth.toNat, vars) ∧
      os'.take w.toNat = os.take outOff.toNat ++ vars ∧
      (array (t := i32) prob ps ⋆ array (t := i32) out os' ⋆ R) ml)
    (fun (i, _, _, ()) _ => nToks.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (0#64, 0#64, outOff, ()) mem
        ⟨os, [], rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl, hoffCap, rfl,
          by simp only [List.append_nil], hm⟩)
    (fun J (i, depth, w, ()) ml hi ih => ?_)
  change BitVec 64 at i depth w
  rcases hi with ⟨os', vars, hol, hile, hdvl, hdil, hwEq, hwCap, hfold, htk, hml⟩
  clear hm
  fbranch hiLt hiGe
  · have hidxLt : tokOff.toNat + i.toNat < ps.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt tokOff.toNat) htoks
    have hidx60 : tokOff.toNat + i.toNat < 2 ^ 60 := Nat.lt_trans hidxLt hfp
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      bv64_add1_lt60 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hidx60)
    let tok := ps[tokOff.toNat + i.toNat]
    c0_hstraight
    refine wp_load_array (t := i32) (i := tokOff.toNat + i.toNat) i32_bytes_le_pow64
      (Common.addr_add_mul4 prob tokOff i hidx60) hidxLt (by fperm hml) ?_
    c0_hstraight
    fjoin_tup (fun (depth', w', ()) m' => ∃ os'' vars' : List (BitVec 32),
      os''.length = os.length ∧
      depth'.toNat ≤ vars'.length ∧ depth'.toNat ≤ i.toNat + 1 ∧
      w'.toNat = outOff.toNat + vars'.length ∧ w'.toNat ≤ outCap.toNat ∧
      (slice32 ps tokOff.toNat (i.toNat + 1)).foldl rpnFlatStep (some (0, [])) =
        some (depth'.toNat, vars') ∧
      os''.take w'.toNat = os.take outOff.toNat ++ vars' ∧
      (array (t := i32) prob ps ⋆ array (t := i32) out os'' ⋆ R) m')
    · rintro ⟨depth', w', ⟨⟩⟩ m'
        ⟨os'', vars', hol', hdvl', hdil', hwEq', hwCap', hfold', htk', hml'⟩
      c0_hsteps
      exact ih (i + 1, depth', w', ()) m'
        (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
        ⟨os'', vars', hol', hi1 ▸ hiLt, hdvl', hi1 ▸ hdil', hwEq', hwCap',
          hi1 ▸ hfold', htk', hml'⟩
    · intro ⟨Jnx, ⟨⟩⟩ hJnx
      fbranch hltTokRaw hgeTokRaw
      · fbranch _hwBad hwLt
        · c0_hsteps; exact hQ _ os' ml hol hml (fun h => absurd rfl h)
        have hltTok : tok.toNat < 2147483648 := hltTokRaw
        have hwOs : w.toNat < os'.length := hol.symm ▸ Nat.lt_of_lt_of_le hwLt hcapLen
        have hw60 : w.toNat < 2 ^ 60 := Nat.lt_trans hwOs (hol ▸ hfo)
        have hw1 : (w + 1).toNat = w.toNat + 1 := bv64_add1_lt60 hw60
        have hd1 : (depth + 1).toNat = depth.toNat + 1 :=
          bv64_add1_lt60 (Nat.lt_of_le_of_lt hdil (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hidx60))
        c0_hstraight
        refine wp_store_array (t := i32) (i := w.toNat) i32_bytes_le_pow64
          (Common.addr_mul4 out w) hwOs (by fperm hml) fun m1 hm1 => ?_
        dsimp only [Arg.val] at hm1
        c0_hsteps
        refine hJnx (depth + 1, w + 1, ()) m1 ⟨os'.set w.toNat tok, vars ++ [tok],
          by rw [List.length_set, hol],
          by rw [hd1, List.length_append, List.length_singleton]; exact Nat.succ_le_succ hdvl,
          by rw [hd1]; exact Nat.succ_le_succ hdil,
          by rw [hw1, hwEq, List.length_append, List.length_singleton, Nat.add_assoc],
          hw1 ▸ hwLt, ?_, ?_, by dsimp only [tok]; fperm hm1⟩
        · rw [slice32_snoc _ _ _ hidxLt, List.foldl_append, hfold]
          dsimp only [List.foldl, rpnFlatStep, tok]
          split
          · exact hd1 ▸ rfl
          · contradiction
        · rw [hw1, take_set_succ _ _ _ hwOs, htk, List.append_assoc]
      · fbranch _htokBad htokEq
        · c0_hsteps; exact hQ _ os' ml hol hml (fun h => absurd rfl h)
        fbranch _hdBad hdGe2
        · c0_hsteps; exact hQ _ os' ml hol hml (fun h => absurd rfl h)
        c0_hsteps
        have hgeTok : ¬ tok.toNat < 2147483648 := Nat.not_lt_of_ge hgeTokRaw
        have hdSub : (depth - 1).toNat = depth.toNat - 1 :=
          bv64_sub1_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hdGe2)
        refine hJnx (depth - 1, w, ()) ml ⟨os', vars, hol,
          hdSub ▸ Nat.le_trans (Nat.sub_le _ _) hdvl,
          hdSub ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ_of_le hdil),
          hwEq, hwCap, ?_, htk, hml⟩
        rw [slice32_snoc _ _ _ hidxLt, List.foldl_append, hfold]
        dsimp only [List.foldl, rpnFlatStep]
        have htokB : (tok == 2147483648#32) = true := by
          dsimp only [tok] at htokEq ⊢; rw [htokEq]; rfl
        have hdGe2' : 2 ≤ depth.toNat := hdGe2
        dsimp only [tok] at hgeTok htokB
        simp only [hgeTok, ↓reduceIte, htokB, hdGe2', decide_true, Bool.true_and, hdSub]
  · fbranch _hdBad hdEqRaw
    · c0_hsteps; exact hQ _ os' ml hol hml (fun h => absurd rfl h)
    c0_hsteps
    have hiEq : i.toNat = nToks.toNat := Nat.le_antisymm hile hiGe
    have hdEq : depth.toNat = 1 := congrArg BitVec.toNat hdEqRaw
    refine hQ w os' ml hol hml fun _ =>
      ⟨vars, hwEq ▸ Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by rw [hdEq]; decide) hdvl),
        hwCap, ?_, htk⟩
    unfold rpnFlatRun
    rw [← hiEq, hfold, hdEq]

/-- `ac_erase0` satisfies `erase0Spec`. -/
public theorem ac_erase0_wp (Γ : Env) :
    ∀ xs m Q X, erase0Spec xs m Q X → Func.wp Γ ac_erase0_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn1, hna, hfa, hQ⟩
  change BitVec 64 at arr n
  unfold Func.wp ac_erase0_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64])
    (fun (w, i, ()) ml => ∃ as' : List (BitVec 32),
      as'.length = as0.length ∧ w.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
      as'.take w.toNat = (as0.take i.toNat).filter (· != 0#32) ∧
      as'.drop i.toNat = as0.drop i.toNat ∧
      (array (t := i32) arr as' ⋆ R) ml)
    (fun (_, i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (0#64, 0#64, ()) mem ⟨as0, rfl, Nat.le_refl _, Nat.zero_le _, rfl, rfl, hm⟩)
    (fun J (w, i, ()) ml hi ih => ?_)
  change BitVec 64 at w i
  rcases hi with ⟨as', hal, hwi, hin, htk, hdr, hml⟩
  clear hm
  fbranch hiLt hiGe
  · have hiAs' : i.toNat < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hiLt hna
    have hiAs0 : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiAs0 hfa)
    have hwAs' : w.toNat < as'.length := Nat.lt_of_le_of_lt hwi hiAs'
    have hw1 : (w + 1).toNat = w.toNat + 1 :=
      bv64_add1_lt60 (Nat.lt_trans (Nat.lt_of_le_of_lt hwi hiAs0) hfa)
    have helem : as'[i.toNat] = as0[i.toNat] := getElem_eq_of_drop_eq hdr hiAs' hiAs0
    c0_hstraight
    refine wp_load_array (t := i32) (i := i.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 arr i) hiAs' hml ?_
    c0_hstraight
    fjoin_tup (fun (w', ()) m' => ∃ as'' : List (BitVec 32),
      as''.length = as0.length ∧ w'.toNat ≤ i.toNat + 1 ∧
      as''.take w'.toNat = (as0.take (i.toNat + 1)).filter (· != 0#32) ∧
      as''.drop (i.toNat + 1) = as0.drop (i.toNat + 1) ∧
      (array (t := i32) arr as'' ⋆ R) m')
    · rintro ⟨w', ⟨⟩⟩ m' ⟨as'', hal', hwi', htk', hdr', hml'⟩
      c0_hsteps
      exact ih (w', i + 1, ()) m'
        (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
        ⟨as'', hal', hi1 ▸ hwi', hi1 ▸ hiLt, hi1 ▸ htk', hi1 ▸ hdr', hml'⟩
    · intro ⟨Jnx, ⟨⟩⟩ hJnx
      fbranch hvNz hvZ
      · c0_hstraight
        refine wp_store_array (t := i32) (i := w.toNat) i32_bytes_le_pow64
          (Common.addr_mul4 arr w) hwAs' hml fun m1 hm1 => ?_
        dsimp only [Arg.val] at hm1
        c0_hsteps
        have hbne : (as0[i.toNat] != 0#32) = true := bne_iff_ne.mpr (helem ▸ hvNz)
        refine hJnx (w + 1, ()) m1 ⟨as'.set w.toNat as'[i.toNat], by rw [List.length_set, hal],
          hw1 ▸ Nat.succ_le_succ hwi, ?_, ?_, hm1⟩
        · rw [hw1, take_set_succ _ _ _ hwAs', helem, htk, List.take_add_one,
            List.getElem?_eq_getElem hiAs0, Option.toList_some, List.filter_append,
            List.filter_cons, hbne]
          rfl
        · rw [drop_set_of_lt _ _ _ _ (Nat.lt_of_le_of_lt hwi (Nat.lt_succ_self _))]
          exact drop_succ_of_drop_eq hdr
      · c0_hsteps
        have hz0 : as0[i.toNat] = 0#32 := helem.symm.trans hvZ
        refine hJnx (w, ()) ml ⟨as', hal, Nat.le_trans hwi (Nat.le_succ _), ?_,
          drop_succ_of_drop_eq hdr, hml⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hiAs0, Option.toList_some,
          List.filter_append, List.filter_cons, hz0]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.append_nil]
        exact htk
  · have hiEq : i.toNat = n.toNat := Nat.le_antisymm hin hiGe
    fbranch hwZ hwNz
    · have hwEq : w.toNat = 0 := congrArg BitVec.toNat hwZ
      have h0len : 0 < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hn1 hna
      c0_hstraight
      refine wp_store_array (t := i32) (i := 0) i32_bytes_le_pow64
        (addr_mul4_imm arr 0 (by decide)) h0len hml fun m1 hm1 => ?_
      dsimp only [Arg.val] at hm1
      c0_hsteps
      have hfEmpty : (as0.take n.toNat).filter (· != 0#32) = [] := by
        rw [← hiEq, ← htk, hwEq]; exact List.take_zero
      refine hQ 1#64 (as'.set 0 0#32) m1 (by rw [List.length_set, hal]) (by decide) hn1 ?_ hm1
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl, erase0Bv32, hfEmpty, List.isEmpty_nil]
      simp only [↓reduceIte]
      exact take_set_succ as' 0 0#32 h0len
    · c0_hsteps
      have hwPos : 1 ≤ w.toNat := Nat.pos_of_ne_zero fun h0 => hwNz (BitVec.eq_of_toNat_eq h0)
      have hfNe : ((as0.take n.toNat).filter (· != 0#32)).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, ← hiEq, ← htk,
          List.length_take_of_le (Nat.le_trans (hiEq ▸ hwi) (hal.symm ▸ hna))]
        exact hwPos
      refine hQ w as' ml hal hwPos (hiEq ▸ hwi) ?_ hml
      rw [← hiEq] at hfNe ⊢
      unfold erase0Bv32; rw [hfNe]; exact htk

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
  change BitVec 64 at arr n
  unfold Func.wp ac_erase_dup_body
  fbranch hnLe1 hnGt1
  · c0_hsteps
    have hnEq1 : n.toNat = 1 := Nat.le_antisymm hnLe1 hn1
    refine hQ n as0 mem rfl hn1 (Nat.le_refl _) ?_ hm
    rw [hnEq1]
    rcases as0 with _ | ⟨x, rest⟩
    · exact absurd hna (Nat.not_le_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1))
    · rfl
  have hn2 : 2 ≤ n.toNat := hnGt1
  have h0len : 0 < as0.length := Nat.lt_of_lt_of_le (by decide) (Nat.le_trans hn2 hna)
  c0_hstraight
  refine wp_load_array (t := i32) (i := 0) i32_bytes_le_pow64
    (addr_mul4_imm arr 0 (by decide)) h0len hm ?_
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i32])
    (fun (w, i, prev, ()) ml => ∃ as' : List (BitVec 32),
      as'.length = as0.length ∧ 1 ≤ w.toNat ∧ w.toNat ≤ i.toNat ∧
      1 ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
      prev = (dedupBv32 (as0.take i.toNat)).getLastD 0#32 ∧
      as'.take w.toNat = dedupBv32 (as0.take i.toNat) ∧
      as'.drop i.toNat = as0.drop i.toNat ∧
      (array (t := i32) arr as' ⋆ R) ml)
    (fun (_, i, _, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps
      refine hJ (1#64, 1#64, as0[0]'h0len, ()) mem
        ⟨as0, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
          Nat.le_trans (by decide) hn2, ?_, ?_, rfl, hm⟩ <;>
        (rcases as0 with _ | ⟨x, rest⟩; exact absurd h0len (Nat.lt_irrefl _); rfl))
    (fun J (w, i, prev, ()) ml hi ih => ?_)
  change BitVec 64 at w i; change BitVec 32 at prev
  rcases hi with ⟨as', hal, hw1, hwi, hi1_ge, hin, hprev, htk, hdr, hml⟩
  clear hm
  fbranch hiLt hiGe
  · have hiAs' : i.toNat < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hiLt hna
    have hiAs0 : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
    have hwAs' : w.toNat < as'.length := Nat.lt_of_le_of_lt hwi hiAs'
    have hiNext : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiAs0 hfa)
    have hwNext : (w + 1).toNat = w.toNat + 1 :=
      bv64_add1_lt60 (Nat.lt_trans (Nat.lt_of_le_of_lt hwi hiAs0) hfa)
    have helem : as'[i.toNat] = as0[i.toNat] := getElem_eq_of_drop_eq hdr hiAs' hiAs0
    c0_hstraight
    refine wp_load_array (t := i32) (i := i.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 arr i) hiAs' hml ?_
    c0_hstraight
    fjoin_tup (fun (w', prev', ()) m' => ∃ as'' : List (BitVec 32),
      as''.length = as0.length ∧ 1 ≤ w'.toNat ∧ w'.toNat ≤ i.toNat + 1 ∧
      prev' = (dedupBv32 (as0.take (i.toNat + 1))).getLastD 0#32 ∧
      as''.take w'.toNat = dedupBv32 (as0.take (i.toNat + 1)) ∧
      as''.drop (i.toNat + 1) = as0.drop (i.toNat + 1) ∧
      (array (t := i32) arr as'' ⋆ R) m')
    · rintro ⟨w', prev', ⟨⟩⟩ m' ⟨as'', hal', hw1', hwi', hprev', htk', hdr', hml'⟩
      c0_hsteps
      exact ih (w', i + 1, prev', ()) m'
        (by dsimp only; rw [hiNext]; exact Nat.sub_succ_lt_self _ _ hiLt)
        ⟨as'', hal', hw1', hiNext ▸ hwi', hiNext ▸ Nat.le_succ_of_le hi1_ge,
          hiNext ▸ hiLt, hiNext ▸ hprev', hiNext ▸ htk', hiNext ▸ hdr', hml'⟩
    · intro ⟨Jnx, ⟨⟩⟩ hJnx
      fbranch hcurNe hcurEq
      · c0_hstraight
        refine wp_store_array (t := i32) (i := w.toNat) i32_bytes_le_pow64
          (Common.addr_mul4 arr w) hwAs' hml fun m1 hm1 => ?_
        dsimp only [Arg.val] at hm1
        c0_hsteps
        have hbeqF : (as0[i.toNat] == prev) = false := beq_false_of_ne (helem ▸ hcurNe)
        have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
            dedupBv32 (as0.take i.toNat) ++ [as0[i.toNat]] := by
          rw [dedupBv32_take_succ hi1_ge hiAs0 hprev, hbeqF]; rfl
        refine hJnx (w + 1, as'[i.toNat], ()) m1 ⟨as'.set w.toNat as'[i.toNat],
          by rw [List.length_set, hal],
          hwNext ▸ Nat.le_succ_of_le hw1, hwNext ▸ Nat.succ_le_succ hwi, ?_, ?_, ?_, hm1⟩
        · rw [helem, hdedupStep, List.getLastD_concat]
        · rw [hwNext, take_set_succ _ _ _ hwAs', helem, htk, hdedupStep]
        · rw [drop_set_of_lt _ _ _ _ (Nat.lt_of_le_of_lt hwi (Nat.lt_succ_self _))]
          exact drop_succ_of_drop_eq hdr
      · c0_hsteps
        have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
            dedupBv32 (as0.take i.toNat) := by
          rw [dedupBv32_take_succ hi1_ge hiAs0 hprev, ← helem, hcurEq, beq_self_eq_true]; rfl
        exact hJnx (w, prev, ()) ml ⟨as', hal, hw1, Nat.le_trans hwi (Nat.le_succ _),
          hdedupStep ▸ hprev, hdedupStep ▸ htk, drop_succ_of_drop_eq hdr, hml⟩
  · c0_hsteps
    have hiEq : i.toNat = n.toNat := Nat.le_antisymm hin hiGe
    exact hQ w as' ml hal hw1 (hiEq ▸ hwi) (hiEq ▸ htk) hml

/-! ## 3. WP Proofs for `O(n log n)` Merge Sort & `ac_norm_seq` -/

private theorem ac_merge_run_tails (Γ : Env)
    (src dst lo mid hi pInit qInit oInit : BitVec 64)
    (ss ds dsInit : List (BitVec 32)) (R : Mem 64 → Prop) (mlInit : Mem 64)
    (Q : Tup Val [i64] → Mem 64 → Prop) (X : XPost)
    (_hlomid : lo.toNat ≤ mid.toNat) (hmidhi : mid.toNat ≤ hi.toNat)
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
      (drainSliceU32Expr src dst mid pInit oInit fun oMid =>
        drainSliceU32Expr src dst hi qInit oMid fun _ =>
          Expr.ret (Arg.var hi, PUnit.unit)) mlInit := by
  refine wp_drain_slice_u32 Γ src dst mid pInit oInit lo.toNat ss dsInit R mlInit Q X _
    hpmid (Nat.le_trans hmidhi hhiss) (by omega) (by omega) hfss (hdl ▸ hfds) hml
    fun oMid ds2 ml2 hdl2 hoMid htk2 hsl2 hml2 => ?_
  refine wp_drain_slice_u32 Γ src dst hi qInit oMid lo.toNat ss ds2 R ml2 Q X _
    hqhi hhiss (by omega) (by omega) hfss ((hdl2.trans hdl) ▸ hfds) hml2
    fun oEnd ds3 ml3 hdl3 hoEnd htk3 hsl3 hml3 => ?_
  dsimp only [wp]
  have hoHi : oEnd.toNat = hi.toNat := by omega
  rw [hoHi] at hsl3
  refine hQ ds3 ml3 (hdl3.trans (hdl2.trans hdl)) (htk3.trans (htk2.trans htkLo)) ?_ hml3
  rw [hsl3, hsl2]
  exact hperm

/-- `ac_merge_run` satisfies `mergeRunSpec`. -/
public theorem ac_merge_run_wp (Γ : Env) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ ac_merge_run_body xs m Q X := by
  rintro ⟨src, dst, lo, mid, hi, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hlomid, hmidhi, hhiss, hhids, hfss, hfds, hQ⟩
  change BitVec 64 at src dst lo mid hi
  unfold Func.wp ac_merge_run_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p, q, o, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧ lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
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
    (fun J hJ => by
      c0_hsteps
      exact hJ (lo, mid, lo, ()) mem
        ⟨ds, rfl, Nat.le_refl _, hlomid, Nat.le_refl _, hmidhi, by omega, rfl,
          listMerge_init_perm ss ds hlomid hmidhi hhiss, hm⟩)
    (fun J (p, q, o, ()) ml hi1 ih1 => ?_)
  change BitVec 64 at p q o
  rcases hi1 with ⟨ds', hdl, hlop, hpmid, hmidq, hqhi, hoEq, htkLo, hperm, hml⟩
  clear hm
  c0_hstraight
  fjoin_tup (fun (_ : Tup Val []) ml' => ml' = ml)
  · rintro _ ml' hmlEq; subst ml'
    exact ac_merge_run_tails Γ src dst lo mid hi p q o ss ds ds' R ml Q X
      hlomid hmidhi hlop hpmid hmidq hqhi hhiss hhids hfss hfds
      hdl hoEq htkLo hperm hml hQ
  · intro ⟨Jt, ⟨⟩⟩ hJt
    fbranch hpLt hpGe
    · fbranch hqLt hqGe
      · have hpSs : p.toNat < ss.length := Nat.lt_of_lt_of_le hpLt (Nat.le_trans hmidhi hhiss)
        have hqSs : q.toNat < ss.length := Nat.lt_of_lt_of_le hqLt hhiss
        have hoLtHi : o.toNat < hi.toNat := by omega
        have hoDs : o.toNat < ds'.length := hdl.symm ▸ Nat.lt_of_lt_of_le hoLtHi hhids
        have ho60 : o.toNat < 2 ^ 60 := Nat.lt_trans hoDs (hdl ▸ hfds)
        have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_lt60 ho60
        have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hpSs hfss)
        have hq1 : (q + 1).toNat = q.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hqSs hfss)
        c0_hstraight
        refine wp_load_array (t := i32) (i := p.toNat) i32_bytes_le_pow64
          (Common.addr_mul4 src p) hpSs (by fperm hml) ?_
        c0_hstraight
        refine wp_load_array (t := i32) (i := q.toNat) i32_bytes_le_pow64
          (Common.addr_mul4 src q) hqSs (by fperm hml) ?_
        c0_hstraight
        fjoin_tup (fun ((p', q', ()) : Tup Val [i64, i64]) m' => ∃ ds'' : List (BitVec 32),
          ds''.length = ds.length ∧ lo.toNat ≤ p'.toNat ∧ p'.toNat ≤ mid.toNat ∧
          mid.toNat ≤ q'.toNat ∧ q'.toNat ≤ hi.toNat ∧
          (o + 1).toNat = lo.toNat + (p'.toNat - lo.toNat) + (q'.toNat - mid.toNat) ∧
          ds''.take lo.toNat = ds.take lo.toNat ∧
          List.Perm
            (slice32 ds'' lo.toNat ((o + 1).toNat - lo.toNat) ++
              slice32 ss p'.toNat (mid.toNat - p'.toNat) ++
              slice32 ss q'.toNat (hi.toNat - q'.toNat))
            (slice32 ss lo.toNat (hi.toNat - lo.toNat)) ∧
          (mid.toNat - p'.toNat) + (hi.toNat - q'.toNat) <
            (mid.toNat - p.toNat) + (hi.toNat - q.toNat) ∧
          (array (t := i32) src ss ⋆ array (t := i32) dst ds'' ⋆ R) m')
        · rintro ⟨p', q', ⟨⟩⟩ m'
            ⟨ds'', hdl', hlop', hpmid', hmidq', hqhi', hoEq', htk', hperm', hdec, hml'⟩
          c0_hsteps
          exact ih1 (p', q', o + 1, ()) m' hdec
            ⟨ds'', hdl', hlop', hpmid', hmidq', hqhi', hoEq', htk', hperm', hml'⟩
        · intro ⟨Jnx, ⟨⟩⟩ hJnx
          fbranch _hvpLe _hvpGt
          · c0_hstraight
            refine wp_store_array (t := i32) (i := o.toNat) i32_bytes_le_pow64
              (Common.addr_mul4 dst o) hoDs (by fperm hml) fun m1 hm1 => ?_
            dsimp only [Arg.val] at hm1
            c0_hsteps
            obtain ⟨htk', hperm'⟩ := listMerge_step_p hlop hpLt hmidq hqhi
              hhiss (hdl ▸ hhids) hoEq htkLo rfl hperm
            refine hJnx (p + 1, q, ()) m1 ⟨ds'.set o.toNat ss[p.toNat],
              by rw [List.length_set, hdl],
              hp1 ▸ Nat.le_succ_of_le hlop, hp1 ▸ hpLt, hmidq, hqhi,
              by rw [ho1, hp1]; omega, htk', ho1 ▸ hp1 ▸ hperm',
              by rw [hp1]; omega, by fperm hm1⟩
          · c0_hstraight
            refine wp_store_array (t := i32) (i := o.toNat) i32_bytes_le_pow64
              (Common.addr_mul4 dst o) hoDs (by fperm hml) fun m1 hm1 => ?_
            dsimp only [Arg.val] at hm1
            c0_hsteps
            obtain ⟨htk', hperm'⟩ := listMerge_step_q hlop hpmid hmidq hqLt
              hhiss (hdl ▸ hhids) hoEq htkLo rfl hperm
            refine hJnx (p, q + 1, ()) m1 ⟨ds'.set o.toNat ss[q.toNat],
              by rw [List.length_set, hdl],
              hlop, hpmid, hq1 ▸ Nat.le_succ_of_le hmidq, hq1 ▸ hqLt,
              by rw [ho1, hq1]; omega, htk', ho1 ▸ hq1 ▸ hperm',
              by rw [hq1]; omega, by fperm hm1⟩
      · c0_hsteps; exact hJt () ml rfl
    · c0_hsteps; exact hJt () ml rfl

/-- `ac_merge_pass` satisfies `mergePassSpec`. -/
public theorem ac_merge_pass_wp (Γ : Env) (hRun : Γ.Has "ac_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ ac_merge_pass_body xs m Q X := by
  rintro ⟨src, dst, n, width, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hw1, hwn, hnss, hnds, hfss, hfds, hQ⟩
  change BitVec 64 at src dst n width
  unfold Func.wp ac_merge_pass_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (lo, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧ lo.toNat ≤ n.toNat ∧
      List.Perm (ds'.take lo.toNat) (ss.take lo.toNat) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) ml)
    (fun (lo, ()) _ => n.toNat - lo.toNat)
    (fun J hJ => by
      c0_hsteps; exact hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, List.Perm.refl _, hm⟩)
    (fun J (lo, ()) ml hi ih => ?_)
  change BitVec 64 at lo
  rcases hi with ⟨ds', hdl, hlon, hperm, hml⟩
  fbranch hloLt hge
  · have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hnss hfss
    have hw60 : width.toNat < 2 ^ 60 := Nat.lt_trans hwn hn60
    c0_hstraight
    fjoin_tup (fun (mid, ()) m1 => m1 = ml ∧
      mid.toNat = min (lo.toNat + width.toNat) n.toNat ∧
      lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ n.toNat)
    · rintro ⟨mid, ⟨⟩⟩ m1 ⟨hm1, hmidMin, hlomid, hmidn⟩; subst m1
      change BitVec 64 at mid
      c0_hstraight
      fjoin_tup (fun (hi', ()) m2 => m2 = ml ∧
        hi'.toNat = min (lo.toNat + 2 * width.toNat) n.toNat ∧
        mid.toNat ≤ hi'.toNat ∧ hi'.toNat ≤ n.toNat)
      · rintro ⟨hi', ⟨⟩⟩ m2 ⟨hm2, hhiMin, hmidhi, hhin⟩; subst m2
        change BitVec 64 at hi'
        c0_hstraight
        apply wp_call_of_spec
        refine hRun _ ml _ X ⟨ss, ds', R, hml, hlomid, hmidhi,
          Nat.le_trans hhin hnss, Nat.le_trans hhin (hdl.symm ▸ hnds), hfss, hdl ▸ hfds,
          fun ds2 m3 hdl2 htk2 hperm2 hm3 => ?_⟩
        c0_hsteps
        have hltHi : lo.toNat < hi'.toNat := by
          rw [hhiMin]; exact Nat.lt_min.mpr ⟨by omega, hloLt⟩
        exact ih (hi', ()) m3 (by dsimp only; exact Nat.sub_lt_sub_left hloLt hltHi)
          ⟨ds2, hdl2.trans hdl, hhin,
            listMerge_pass_combine (Nat.le_of_lt hltHi) hperm htk2 hperm2, hm3⟩
      · intro ⟨Jhi, ⟨⟩⟩ hJhi
        fbranch _hremW2Lt _hremW2Ge
        · c0_hsteps
          exact hJhi (n, ()) ml ⟨rfl, (Nat.min_eq_right (by wnf_omega)).symm, hmidn, Nat.le_refl _⟩
        · c0_hsteps
          have hlo_w2 : (lo + (width + width)).toNat = lo.toNat + 2 * width.toNat := by wnf_omega
          refine hJhi (lo + (width + width), ()) ml ⟨rfl, ?_, ?_, by rw [hlo_w2]; wnf_omega⟩
          · rw [hlo_w2]; exact (Nat.min_eq_left (by wnf_omega)).symm
          · rw [hlo_w2, hmidMin]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
    · intro ⟨Jm, ⟨⟩⟩ hJm
      fbranch _hremWLt _hremWGe
      · c0_hsteps
        exact hJm (n, ()) ml ⟨rfl, (Nat.min_eq_right (by wnf_omega)).symm, hlon, Nat.le_refl _⟩
      · c0_hsteps
        have hlo_w : (lo + width).toNat = lo.toNat + width.toNat := by wnf_omega
        refine hJm (lo + width, ()) ml ⟨rfl, ?_, by rw [hlo_w]; omega, by rw [hlo_w]; wnf_omega⟩
        rw [hlo_w]; exact (Nat.min_eq_left (by wnf_omega)).symm
  · c0_hsteps
    have hloEq : lo.toNat = n.toNat := Nat.le_antisymm hlon hge
    exact hQ ds' ml hdl (hloEq ▸ hperm) hml

/-- `ac_sort_u32` satisfies `sortSpec`. -/
public theorem ac_sort_u32_wp (Γ : Env)
    (hPass : Γ.Has "ac_merge_pass" mergePassSpec)
    (hCopy : Γ.Has "ac_copy_u32" copySpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ ac_sort_u32_body xs m Q X := by
  rintro ⟨arr, tmp, n, ⟨⟩⟩ mem Q X ⟨as0, ts0, R, hm, hna, hnt, hfa, hft, hQ⟩
  unfold Func.wp ac_sort_u32_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (width, ()) ml => ∃ as' ts' : List (BitVec 32),
      as'.length = as0.length ∧ ts'.length = ts0.length ∧ 1 ≤ width.toNat ∧
      List.Perm (as'.take n.toNat) (as0.take n.toNat) ∧
      (array (t := i32) arr as' ⋆ array (t := i32) tmp ts' ⋆ R) ml)
    (fun (width, ()) _ => n.toNat - width.toNat)
    (fun J hJ => by
      c0_hsteps; exact hJ (1#64, ()) mem ⟨as0, ts0, rfl, rfl, by decide, List.Perm.refl _, hm⟩)
    (fun J (width, ()) ml hi ih => ?_)
  rcases hi with ⟨as', ts', hal, htl, hw1, hperm, hml⟩
  fbranch hwLtN hwGeN
  · have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hna hfa
    c0_hstraight
    apply wp_call_of_spec
    refine hPass _ ml _ X ⟨as', ts', R, hml, hw1, hwLtN,
      hal.symm ▸ hna, htl.symm ▸ hnt, hal ▸ hfa, htl ▸ hft,
      fun ts1 m1 htl1 hp1 hm1 => ?_⟩
    fbranch hw2LtN hw2GeN
    · c0_hstraight
      apply wp_call_of_spec
      refine hPass _ m1 _ X ⟨ts1, as', R, by fperm hm1,
        by dsimp only [Arg.val]; wnf_omega, hw2LtN,
        (htl1.trans htl).symm ▸ hnt, hal.symm ▸ hna, (htl1.trans htl) ▸ hft, hal ▸ hfa,
        fun as2 m2 hal2 hp2 hm2 => ?_⟩
      c0_hsteps
      exact ih ((width + width) + (width + width), ()) m2
        (by dsimp only; wnf_omega)
        ⟨as2, ts1, hal2.trans hal, htl1.trans htl, by wnf_omega,
          hp2.trans (hp1.trans hperm), by fperm hm2⟩
    · c0_hstraight
      apply wp_call_of_spec
      refine hCopy _ m1 _ X ⟨as', ts1, R, hm1, hal.symm ▸ hna, (htl1.trans htl).symm ▸ hnt,
        hal ▸ hfa, (htl1.trans htl) ▸ hft, fun as2 m2 hal2 htk2 hm2 => ?_⟩
      c0_hsteps
      exact hQ as2 ts1 m2 (hal2.trans hal) (htl1.trans htl) (htk2 ▸ hp1.trans hperm) hm2
  · c0_hsteps; exact hQ as' ts' ml hal htl hperm hml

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
  c0_hstraight
  fjoin_tup (fun (n1, ()) m1 => ∃ as1 : List (BitVec 32),
    as1.length = as0.length ∧ 1 ≤ n1.toNat ∧ n1.toNat ≤ n.toNat ∧
    as1.take n1.toNat =
      (if (flags &&& 4#32 != 0#32) then erase0Bv32 (as0.take n.toNat) else as0.take n.toNat) ∧
    (array (t := i32) arr as1 ⋆ array (t := i32) tmp ts0 ⋆ R) m1)
  · rintro ⟨n1, ⟨⟩⟩ m1 ⟨as1, hal1, hn1_ge, hn1_le, htk1, hm1⟩
    c0_hstraight
    fjoin_tup (fun (n2, ()) m2 => ∃ as2 ts2 : List (BitVec 32),
      n2 = n1 ∧ as2.length = as0.length ∧ ts2.length = ts0.length ∧
      (if (flags &&& 1#32 != 0#32) then List.Perm (as2.take n1.toNat) (as1.take n1.toNat)
        else as2.take n1.toNat = as1.take n1.toNat) ∧
      (array (t := i32) arr as2 ⋆ array (t := i32) tmp ts2 ⋆ R) m2)
    · rintro ⟨n2, ⟨⟩⟩ m2 ⟨as2, ts2, hn2, hal2, htl2, hp2, hm2⟩; subst n2
      c0_hstraight
      fjoin_tup (fun (n3, ()) m3 => ∃ as3 : List (BitVec 32),
        as3.length = as2.length ∧ 1 ≤ n3.toNat ∧ n3.toNat ≤ n1.toNat ∧
        as3.take n3.toNat = (if (flags &&& 2#32 != 0#32)
          then dedupBv32 (as2.take n1.toNat) else as2.take n1.toNat) ∧
        (array (t := i32) arr as3 ⋆ array (t := i32) tmp ts2 ⋆ R) m3)
      · rintro ⟨n3, ⟨⟩⟩ m3 ⟨as3, hal3, hn3_ge, hn3_le, htk3, hm3⟩
        c0_hsteps
        exact hQ n3 as3 ts2 m3 (hal3.trans hal2) htl2 hn3_ge
          (Nat.le_trans hn3_le hn1_le)
          ⟨as1.take n1.toNat, as2.take n1.toNat, htk1, hp2, htk3⟩ hm3
      · intro ⟨J3, ⟨⟩⟩ hJ3
        fbranch hfl2 hfl20
        · c0_hstraight
          apply wp_call_of_spec
          refine hDedup _ m2 _ X ⟨as2, array (t := i32) tmp ts2 ⋆ R, by fperm hm2,
            hn1_ge, Nat.le_trans hn1_le (hal2.symm ▸ hna), hal2 ▸ hfa,
            fun n3 as3 m3 hal3 hn3_ge hn3_le htk3 hm3 => ?_⟩
          c0_hsteps
          refine hJ3 (n3, ()) m3 ⟨as3, hal3, hn3_ge, hn3_le, ?_, by fperm hm3⟩
          rw [flag_bne_true (by decide) hfl2]; exact htk3
        · c0_hsteps
          refine hJ3 (n1, ()) m2 ⟨as2, rfl, hn1_ge, Nat.le_refl _, ?_, hm2⟩
          rw [flag_bne_false (by decide) hfl20]; rfl
    · intro ⟨J2, ⟨⟩⟩ hJ2
      fbranch hfl1 hfl10
      · c0_hstraight
        apply wp_call_of_spec
        refine hSort _ m1 _ X ⟨as1, ts0, R, hm1,
          Nat.le_trans hn1_le (hal1.symm ▸ hna), Nat.le_trans hn1_le hnt, hal1 ▸ hfa, hft,
          fun as2 ts2 m2 hal2 htl2 hp2 hm2 => ?_⟩
        c0_hsteps
        refine hJ2 (n1, ()) m2 ⟨as2, ts2, rfl, hal2.trans hal1, htl2, ?_, hm2⟩
        rw [flag_bne_true (by decide) hfl1]; exact hp2
      · c0_hsteps
        refine hJ2 (n1, ()) m1 ⟨as1, ts0, rfl, hal1, rfl, ?_, hm1⟩
        rw [flag_bne_false (by decide) hfl10]; rfl
  · intro ⟨J1, ⟨⟩⟩ hJ1
    fbranch hfl4 hfl40
    · c0_hstraight
      apply wp_call_of_spec
      refine hErase0 _ mem _ X ⟨as0, array (t := i32) tmp ts0 ⋆ R, by fperm hm, hn1, hna, hfa,
        fun n1 as1 m1 hal1 hn1_ge hn1_le htk1 hm1 => ?_⟩
      c0_hsteps
      refine hJ1 (n1, ()) m1 ⟨as1, hal1, hn1_ge, hn1_le, ?_, by fperm hm1⟩
      rw [flag_bne_true (by decide) hfl4]; exact htk1
    · c0_hsteps
      refine hJ1 (n, ()) mem ⟨as0, rfl, hn1, Nat.le_refl _, ?_, hm⟩
      rw [flag_bne_false (by decide) hfl40]; rfl

end LeanQbe.T.Examples.GrindCheckers.AC
