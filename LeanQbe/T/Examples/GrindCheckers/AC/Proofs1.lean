/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Program
import LeanQbe.T.Examples.GrindCheckers.Common.GrindMergeSortKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.AC.Proofs1`: Direct WP proofs for AC normalization & sorting primitives

Proves `Func.wp` (`<= std3`) for the 9 core C0 functions:
`ac_copy_u32`, `ac_flatten_rpn`, `ac_erase0`, `ac_merge_run`, `ac_merge_pass`, `ac_sort_u32`,
`ac_erase_dup`, `ac_norm_seq`, and `ac_seq_eq`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common

/-! ## 1. Pure List, BitVec & Slice32 Helpers -/

private theorem ac_i32_bytes : i32.bytes ≤ 2 ^ 64 := by decide

private theorem lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

private theorem lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat :=
  Nat.not_le.mp (by simpa only [BitVec.ule, decide_eq_false_iff_not] using h)

private theorem le_of_ule_true {a b : BitVec 64} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  simpa only [BitVec.ule, decide_eq_true_eq] using h

private theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.not_lt.mp (by simpa only [BitVec.ult, decide_eq_false_iff_not] using h)

private theorem lt_of_ult32_true {a b : BitVec 32} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

private theorem le_of_ult32_false {a b : BitVec 32} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.not_lt.mp (by simpa only [BitVec.ult, decide_eq_false_iff_not] using h)

private theorem bv64_add1_lt60 {a : BitVec 64} (h : a.toNat < 2 ^ 60) :
    (a + 1#64).toNat = a.toNat + 1 :=
  bv64_add1_toNat a (Nat.lt_trans (Nat.succ_lt_succ h) (by decide))

private theorem bv64_sub1_pos {a : BitVec 64} (h : 1 ≤ a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by simpa only [BitVec.le_def, BitVec.toNat_ofNat] using h),
    show (1#64 : BitVec 64).toNat = 1 from rfl]

private theorem addr_mul4 (a idx : BitVec 64) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mul_comm]

private theorem mem2_l {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (A ⋆ (B ⋆ R)) m := by rw [← sep_assoc]; exact h

private theorem mem2_r {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (B ⋆ (A ⋆ R)) m := by rw [← sep_assoc, sep_comm (p := B) (q := A)]; exact h

private theorem mem2_l_out {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) :
    (A ⋆ B ⋆ R) m := by rw [sep_assoc]; exact h

private theorem mem2_r_out {A B R : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ R)) m) :
    (A ⋆ B ⋆ R) m := by rw [sep_comm (p := A) (q := B), sep_assoc]; exact h

private theorem addr_add_mul4 (a off idx : BitVec 64)
    (h : off.toNat + idx.toNat < 2 ^ 60) :
    a + (off + idx) * 4#64 = a + BitVec.ofNat 64 (4 * (off.toNat + idx.toNat)) := by
  have hadd : (off + idx).toNat = off.toNat + idx.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  rw [addr_mul4, hadd]

private theorem load32_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {P : BitVec 32 → Prop}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i)) (hk : P xs[i]) :
    ∃ v, loadVal m i32 p = some v ∧ P v := by
  have h := loadVal_array (t := i32) ac_i32_bytes hi hm
  change loadVal m i32 (a + BitVec.ofNat 64 (4 * i)) = some xs[i] at h
  exact ⟨xs[i], heq ▸ h, hk⟩

private theorem store32_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} (v : BitVec 32) {R : Mem 64 → Prop} {P : Prop}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i))
    (hk : (array (t := i32) a (xs.set i v) ⋆ R) (storeMem m i32 p v) → P) :
    storeOk m i32 p ∧ P := by
  obtain ⟨h1, h2⟩ := store_array v (t := i32) ac_i32_bytes hi hm
  change storeOk m i32 (a + BitVec.ofNat 64 (4 * i)) at h1
  change (array (t := i32) a (xs.set i v) ⋆ R)
    (storeMem m i32 (a + BitVec.ofNat 64 (4 * i)) v) at h2
  exact ⟨heq ▸ h1, hk (heq ▸ h2)⟩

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
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧
      i.toNat ≤ n.toNat ∧
      ds'.take i.toNat = ss.take i.toNat ∧
      (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) ml)
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by wp_unfold; exact hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, rfl, hm⟩)
    (fun J (i, ()) ml hi ih => ?_)
  rcases hi with ⟨ds', hdl, hle, htk, hml⟩
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hiLt : i.toNat < n.toNat := lt_of_ult_true hlt
    have hiSs : i.toNat < ss.length := Nat.lt_of_lt_of_le hiLt hns
    have hiDs : i.toNat < ds'.length := hdl.symm ▸ Nat.lt_of_lt_of_le hiLt hnd
    have hi60 : i.toNat < 2 ^ 60 := Nat.lt_trans hiSs hfs
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 hi60
    refine load32_step hiSs (mem2_r hml) (addr_mul4 src i) ?_
    refine store32_step ss[i.toNat] hiDs (mem2_l hml) (addr_mul4 dst i) ?_
    intro hmem'
    refine ih (i + 1, ()) _ (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
      ⟨ds'.set i.toNat ss[i.toNat], by rw [List.length_set, hdl], by rw [hi1]; exact hiLt,
        ?_, mem2_l_out hmem'⟩
    rw [hi1, take_set_succ _ _ _ hiDs, htk, List.take_add_one,
      List.getElem?_eq_getElem hiSs, Option.toList_some]
  · exact hQ ds' ml hdl (Nat.le_antisymm hle (le_of_ult_false hge) ▸ htk) hml

/-- `ac_seq_eq` satisfies `seqEqSpec`. -/
public theorem ac_seq_eq_wp (Γ : Env) :
    ∀ xs m Q X, seqEqSpec xs m Q X → Func.wp Γ ac_seq_eq_body xs m Q X := by
  rintro ⟨a, na, b, nb, ⟨⟩⟩ mem Q X ⟨as0, bs0, R, hm, hna, hnb, hfa, hfb, hQ⟩
  unfold Func.wp ac_seq_eq_body
  wp_unfold
  refine ⟨fun _ => hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide)), fun heq => ?_⟩
  have hc : na = nb := heq
  have hlenNat : na.toNat = nb.toNat := congrArg BitVec.toNat hc
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ml = mem ∧ i.toNat ≤ na.toNat ∧ as0.take i.toNat = bs0.take i.toNat)
    (fun (i, ()) _ => na.toNat - i.toNat)
    (fun J hJ => by wp_unfold; exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, rfl⟩)
    (fun J (i, ()) ml hi ih => ?_)
  rcases hi with ⟨rfl, hle, htk⟩
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hiLt : i.toNat < na.toNat := lt_of_ult_true hlt
    have hiA : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
    have hiB : i.toNat < bs0.length := Nat.lt_of_lt_of_le (hlenNat ▸ hiLt) hnb
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiA hfa)
    refine load32_step hiA (mem2_l hm) (addr_mul4 a i) ?_
    refine load32_step hiB (mem2_r hm) (addr_mul4 b i) ?_
    refine ⟨fun _ => hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide)), fun hce => ?_⟩
    refine ih (i + 1, ()) ml (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
      ⟨rfl, by rw [hi1]; exact hiLt, ?_⟩
    rw [hi1, List.take_add_one, List.take_add_one, htk,
      List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
      Option.toList_some, Option.toList_some, (hce : as0[i.toNat] = bs0[i.toNat])]
  · have hiEq : i.toNat = na.toNat := Nat.le_antisymm hle (le_of_ult_false hge)
    refine hQ 1#64 (Or.inr rfl) (fun _ => ?_)
    rw [← hiEq, ← hlenNat, ← hiEq]; exact htk

/-- `ac_flatten_rpn` satisfies `flattenRpnSpec`. -/
public theorem ac_flatten_rpn_wp (Γ : Env) :
    ∀ xs m Q X, flattenRpnSpec xs m Q X → Func.wp Γ ac_flatten_rpn_body xs m Q X := by
  rintro ⟨prob, tokOff, nToks, out, outOff, outCap, ⟨⟩⟩ mem Q X
    ⟨ps, os, R, hm, htoks, hoffCap, hcapLen, hfp, hfo, hQ⟩
  unfold Func.wp ac_flatten_rpn_body
  wp_unfold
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
    (fun J hJ => by
      wp_unfold
      exact hJ (0#64, 0#64, outOff, ()) mem ⟨os, [], rfl, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, rfl, hoffCap, rfl, by simp only [List.append_nil], hm⟩)
    (fun J (i, depth, w, ()) ml hi ih => ?_)
  rcases hi with ⟨os', vars, hol, hile, hdvl, hdil, hwEq, hwCap, hfold, htk, hml⟩
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hiLt : i.toNat < nToks.toNat := lt_of_ult_true hlt
    have hidxLt : tokOff.toNat + i.toNat < ps.length := by
      have := Nat.add_lt_add_left hiLt tokOff.toNat; exact Nat.lt_of_lt_of_le this htoks
    have hidx60 : tokOff.toNat + i.toNat < 2 ^ 60 := Nat.lt_trans hidxLt hfp
    have hi1 : (i + 1).toNat = i.toNat + 1 :=
      bv64_add1_lt60 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hidx60)
    refine load32_step hidxLt (mem2_l hml) (addr_add_mul4 prob tokOff i hidx60) ?_
    let tok := ps[tokOff.toNat + i.toNat]
    refine wp_join_group (ts := [i64, i64])
      (fun (depth', w', ()) m' => ∃ os'' vars' : List (BitVec 32),
        os''.length = os.length ∧
        depth'.toNat ≤ vars'.length ∧ depth'.toNat ≤ i.toNat + 1 ∧
        w'.toNat = outOff.toNat + vars'.length ∧ w'.toNat ≤ outCap.toNat ∧
        (slice32 ps tokOff.toNat (i.toNat + 1)).foldl rpnFlatStep (some (0, [])) =
          some (depth'.toNat, vars') ∧
        os''.take w'.toNat = os.take outOff.toNat ++ vars' ∧
        (array (t := i32) prob ps ⋆ array (t := i32) out os'' ⋆ R) m')
      (by rintro _ ⟨depth', w', ⟨⟩⟩ m' ⟨os'', vars', hol', hdvl', hdil', hwEq', hwCap',
            hfold', htk', hml'⟩
          dsimp only [Blocks.get_here]; wp_unfold
          exact ih (i + 1, depth', w', ()) m'
            (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
            ⟨os'', vars', hol', by rw [hi1]; exact hiLt, hdvl', by rw [hi1]; exact hdil',
              hwEq', hwCap', by rw [hi1]; exact hfold', htk', hml'⟩)
      (fun Jnx hJnx => by
        wp_unfold
        refine ⟨fun htokLt => ?_, fun htokGe => ?_⟩
        · have hltTok : tok.toNat < 2147483648 := lt_of_ult32_true htokLt
          refine ⟨fun _ => hQ _ os' ml hol hml (fun h => absurd rfl h), fun hwOk => ?_⟩
          have hwLt : w.toNat < outCap.toNat := lt_of_ule_false hwOk
          have hwOs : w.toNat < os'.length := hol.symm ▸ Nat.lt_of_lt_of_le hwLt hcapLen
          have hw1 : (w + 1).toNat = w.toNat + 1 :=
            bv64_add1_lt60 (Nat.lt_trans hwOs (hol.symm ▸ hfo))
          have hd1 : (depth + 1).toNat = depth.toNat + 1 :=
            bv64_add1_lt60 (Nat.lt_of_le_of_lt
              (Nat.le_trans hdil (Nat.le_trans hile
                (Nat.le_trans (Nat.le_add_left _ _) htoks))) hfp)
          refine store32_step tok hwOs (mem2_r hml) (addr_mul4 out w) ?_
          intro hmem'
          refine hJnx (depth + 1, w + 1, ()) _ ⟨os'.set w.toNat tok, vars ++ [tok],
            by rw [List.length_set, hol],
            by rw [hd1, List.length_append, List.length_singleton]; exact Nat.succ_le_succ hdvl,
            by rw [hd1]; exact Nat.succ_le_succ hdil,
            by rw [hw1, hwEq, List.length_append, List.length_singleton, Nat.add_assoc],
            by rw [hw1]; exact hwLt,
            ?_, ?_, mem2_r_out hmem'⟩
          · rw [slice32_snoc _ _ _ hidxLt, List.foldl_append, hfold]
            dsimp only [List.foldl, rpnFlatStep, tok]
            split
            · exact hd1 ▸ rfl
            · contradiction
          · rw [hw1, take_set_succ _ _ _ hwOs, htk, List.append_assoc]
        · have hgeTok : ¬ tok.toNat < 2147483648 :=
            Nat.not_lt.mpr (le_of_ult32_false htokGe)
          refine ⟨fun _ => hQ _ os' ml hol hml (fun h => absurd rfl h), fun htokEq => ?_⟩
          refine ⟨fun _ => hQ _ os' ml hol hml (fun h => absurd rfl h), fun hd2 => ?_⟩
          have hdGe2 : 2 ≤ depth.toNat := le_of_ult_false hd2
          have hdSub : (depth - 1).toNat = depth.toNat - 1 :=
            bv64_sub1_pos (Nat.le_trans (by decide) hdGe2)
          refine hJnx (depth - 1, w, ()) ml ⟨os', vars, hol,
            by rw [hdSub]; exact Nat.le_trans (Nat.sub_le _ _) hdvl,
            by rw [hdSub]; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_succ_of_le hdil),
            hwEq, hwCap, ?_, htk, hml⟩
          rw [slice32_snoc _ _ _ hidxLt, List.foldl_append, hfold]
          dsimp only [List.foldl, rpnFlatStep]
          have htokB : (tok == 2147483648#32) = true := by
            dsimp only [tok]; rw [htokEq]; rfl
          dsimp only [tok] at hgeTok htokB
          simp only [hgeTok, ↓reduceIte, htokB, hdGe2, decide_true, Bool.true_and, hdSub])
  · have hiEq : i.toNat = nToks.toNat := Nat.le_antisymm hile (le_of_ult_false hge)
    refine ⟨fun _ => hQ _ os' ml hol hml (fun h => absurd rfl h), fun hd1 => ?_⟩
    have hdEq : depth.toNat = 1 := congrArg BitVec.toNat hd1
    refine hQ w os' ml hol hml fun _ =>
      ⟨vars, hwEq ▸ Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by rw [hdEq]; decide) hdvl),
        hwCap, ?_, htk⟩
    unfold rpnFlatRun
    rw [← hiEq, hfold, hdEq]

/-- `ac_erase0` satisfies `erase0Spec`. -/
public theorem ac_erase0_wp (Γ : Env) :
    ∀ xs m Q X, erase0Spec xs m Q X → Func.wp Γ ac_erase0_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn1, hna, hfa, hQ⟩
  unfold Func.wp ac_erase0_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64])
    (fun (w, i, ()) ml => ∃ as' : List (BitVec 32),
      as'.length = as0.length ∧
      w.toNat ≤ i.toNat ∧ i.toNat ≤ n.toNat ∧
      as'.take w.toNat = (as0.take i.toNat).filter (· != 0#32) ∧
      as'.drop i.toNat = as0.drop i.toNat ∧
      (array (t := i32) arr as' ⋆ R) ml)
    (fun (_, i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      wp_unfold
      exact hJ (0#64, 0#64, ()) mem ⟨as0, rfl, Nat.le_refl _, Nat.zero_le _, rfl, rfl, hm⟩)
    (fun J (w, i, ()) ml hi ih => ?_)
  rcases hi with ⟨as', hal, hwi, hin, htk, hdr, hml⟩
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hiLt : i.toNat < n.toNat := lt_of_ult_true hlt
    have hiAs' : i.toNat < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hiLt hna
    have hiAs0 : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
    have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiAs0 hfa)
    have hwAs' : w.toNat < as'.length := Nat.lt_of_le_of_lt hwi hiAs'
    have hw1 : (w + 1).toNat = w.toNat + 1 :=
      bv64_add1_lt60 (Nat.lt_trans (Nat.lt_of_le_of_lt hwi hiAs0) hfa)
    have helem : as'[i.toNat] = as0[i.toNat] := getElem_eq_of_drop_eq hdr hiAs' hiAs0
    refine load32_step hiAs' hml (addr_mul4 arr i) ?_
    refine wp_join_group (ts := [i64])
      (fun (w', ()) m' => ∃ as'' : List (BitVec 32),
        as''.length = as0.length ∧
        w'.toNat ≤ i.toNat + 1 ∧
        as''.take w'.toNat = (as0.take (i.toNat + 1)).filter (· != 0#32) ∧
        as''.drop (i.toNat + 1) = as0.drop (i.toNat + 1) ∧
        (array (t := i32) arr as'' ⋆ R) m')
      (by rintro _ ⟨w', ⟨⟩⟩ m' ⟨as'', hal', hwi', htk', hdr', hml'⟩
          dsimp only [Blocks.get_here]; wp_unfold
          exact ih (w', i + 1, ()) m'
            (by dsimp only; rw [hi1]; exact Nat.sub_succ_lt_self _ _ hiLt)
            ⟨as'', hal', by rw [hi1]; exact hwi', by rw [hi1]; exact hiLt,
              by rw [hi1]; exact htk', by rw [hi1]; exact hdr', hml'⟩)
      (fun Jnx hJnx => ?_)
    wp_unfold
    refine ⟨fun hnz => ?_, fun hz => ?_⟩
    · have hbne : (as0[i.toNat] != 0#32) = true := bne_iff_ne.mpr (helem ▸ hnz)
      refine store32_step as'[i.toNat] hwAs' hml (addr_mul4 arr w) ?_
      intro hmem'
      refine hJnx (w + 1, ()) _ ⟨as'.set w.toNat as'[i.toNat], by rw [List.length_set, hal],
        by rw [hw1]; exact Nat.succ_le_succ hwi, ?_, ?_, hmem'⟩
      · rw [hw1, take_set_succ _ _ _ hwAs', helem, htk,
          List.take_add_one, List.getElem?_eq_getElem hiAs0, Option.toList_some,
          List.filter_append, List.filter_cons, hbne]
        rfl
      · rw [drop_set_of_lt _ _ _ _ (Nat.lt_of_le_of_lt hwi (Nat.lt_succ_self _))]
        exact drop_succ_of_drop_eq hdr
    · have hz0 : as0[i.toNat] = 0#32 := helem.symm.trans hz
      refine hJnx (w, ()) ml ⟨as', hal, Nat.le_trans hwi (Nat.le_succ _), ?_,
        drop_succ_of_drop_eq hdr, hml⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hiAs0, Option.toList_some,
        List.filter_append, List.filter_cons, hz0]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.append_nil]
      exact htk
  · have hiEq : i.toNat = n.toNat := Nat.le_antisymm hin (le_of_ult_false hge)
    refine ⟨fun hw0 => ?_, fun hwNz => ?_⟩
    · have hwEq : w.toNat = 0 := congrArg BitVec.toNat hw0
      have h0len : 0 < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hn1 hna
      have hfEmpty : (as0.take n.toNat).filter (· != 0#32) = [] := by
        rw [← hiEq, ← htk, hwEq]; exact List.take_zero
      refine store32_step 0#32 h0len hml (addr_mul4 arr 0#64) ?_
      intro hmem'
      refine hQ 1#64 _ _ (by rw [List.length_set, hal]) (by decide) hn1 ?_ hmem'
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl, erase0Bv32, hfEmpty, List.isEmpty_nil]
      simp only [↓reduceIte]
      exact take_set_succ as' 0 0#32 h0len
    · have hwPos : 1 ≤ w.toNat :=
        Nat.pos_of_ne_zero (fun h => hwNz (BitVec.eq_of_toNat_eq h))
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
  unfold Func.wp ac_erase_dup_body
  wp_unfold
  refine ⟨fun hnle1 => ?_, fun hngt1 => ?_⟩
  · have hnEq1 : n.toNat = 1 := Nat.le_antisymm (le_of_ule_true hnle1) hn1
    refine hQ n as0 mem rfl hn1 (Nat.le_refl _) ?_ hm
    rw [hnEq1]
    rcases as0 with _ | ⟨x, rest⟩
    · exact absurd hna (Nat.not_le_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1))
    · rfl
  · have hn2 : 2 ≤ n.toNat := Nat.succ_le_of_lt (lt_of_ule_false hngt1)
    have h0len : 0 < as0.length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_trans hn2 hna)
    refine load32_step h0len hm (addr_mul4 arr 0#64) ?_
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
      (fun J hJ => by
        wp_unfold
        refine hJ (1#64, 1#64, as0[0], ()) mem
          ⟨as0, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
            Nat.le_trans (by decide) hn2, ?_, ?_, rfl, hm⟩ <;>
          (rcases as0 with _ | ⟨x, rest⟩; exact absurd h0len (Nat.lt_irrefl _); rfl))
      (fun J (w, i, prev, ()) ml hi ih => ?_)
    rcases hi with ⟨as', hal, hw1, hwi, hi1_ge, hin, hprev, htk, hdr, hml⟩
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hiLt : i.toNat < n.toNat := lt_of_ult_true hlt
      have hiAs' : i.toNat < as'.length := hal.symm ▸ Nat.lt_of_lt_of_le hiLt hna
      have hiAs0 : i.toNat < as0.length := Nat.lt_of_lt_of_le hiLt hna
      have hwAs' : w.toNat < as'.length := Nat.lt_of_le_of_lt hwi hiAs'
      have hiNext : (i + 1).toNat = i.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hiAs0 hfa)
      have hwNext : (w + 1).toNat = w.toNat + 1 :=
        bv64_add1_lt60 (Nat.lt_trans (Nat.lt_of_le_of_lt hwi hiAs0) hfa)
      have helem : as'[i.toNat] = as0[i.toNat] := getElem_eq_of_drop_eq hdr hiAs' hiAs0
      refine load32_step hiAs' hml (addr_mul4 arr i) ?_
      refine wp_join_group (ts := [i64, i32])
        (fun (w', prev', ()) m' => ∃ as'' : List (BitVec 32),
          as''.length = as0.length ∧
          1 ≤ w'.toNat ∧ w'.toNat ≤ i.toNat + 1 ∧
          prev' = (dedupBv32 (as0.take (i.toNat + 1))).getLastD 0#32 ∧
          as''.take w'.toNat = dedupBv32 (as0.take (i.toNat + 1)) ∧
          as''.drop (i.toNat + 1) = as0.drop (i.toNat + 1) ∧
          (array (t := i32) arr as'' ⋆ R) m')
        (by rintro _ ⟨w', prev', ⟨⟩⟩ m' ⟨as'', hal', hw1', hwi', hprev', htk', hdr', hml'⟩
            dsimp only [Blocks.get_here]; wp_unfold
            exact ih (w', i + 1, prev', ()) m'
              (by dsimp only; rw [hiNext]; exact Nat.sub_succ_lt_self _ _ hiLt)
              ⟨as'', hal', hw1', by rw [hiNext]; exact hwi',
                by rw [hiNext]; exact Nat.le_succ_of_le hi1_ge, by rw [hiNext]; exact hiLt,
                by rw [hiNext]; exact hprev', by rw [hiNext]; exact htk',
                by rw [hiNext]; exact hdr', hml'⟩)
        (fun Jnx hJnx => ?_)
      wp_unfold
      refine ⟨fun hne => ?_, fun heq => ?_⟩
      · have hbeqF : (as0[i.toNat] == prev) = false := beq_false_of_ne (helem ▸ hne)
        have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
            dedupBv32 (as0.take i.toNat) ++ [as0[i.toNat]] := by
          rw [dedupBv32_take_succ hi1_ge hiAs0 hprev, hbeqF]; rfl
        refine store32_step as'[i.toNat] hwAs' hml (addr_mul4 arr w) ?_
        intro hmem'
        refine hJnx (w + 1, as'[i.toNat], ()) _ ⟨as'.set w.toNat as'[i.toNat],
          by rw [List.length_set, hal], by rw [hwNext]; exact Nat.le_succ_of_le hw1,
          by rw [hwNext]; exact Nat.succ_le_succ hwi, ?_, ?_, ?_, hmem'⟩
        · rw [helem, hdedupStep, List.getLastD_concat]
        · rw [hwNext, take_set_succ _ _ _ hwAs', helem, htk, hdedupStep]
        · rw [drop_set_of_lt _ _ _ _ (Nat.lt_of_le_of_lt hwi (Nat.lt_succ_self _))]
          exact drop_succ_of_drop_eq hdr
      · have hdedupStep : dedupBv32 (as0.take (i.toNat + 1)) =
            dedupBv32 (as0.take i.toNat) := by
          rw [dedupBv32_take_succ hi1_ge hiAs0 hprev, ← helem, heq, beq_self_eq_true]; rfl
        refine hJnx (w, prev, ()) ml ⟨as', hal, hw1, Nat.le_trans hwi (Nat.le_succ _),
          by rw [hdedupStep]; exact hprev, by rw [hdedupStep]; exact htk,
          drop_succ_of_drop_eq hdr, hml⟩
    · have hiEq : i.toNat = n.toNat := Nat.le_antisymm hin (le_of_ult_false hge)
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
  unfold Func.wp ac_merge_run_body
  wp_unfold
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
    (fun J hJ => by
      wp_unfold
      exact hJ (lo, mid, lo, ()) mem ⟨ds, rfl, Nat.le_refl _, hlomid, Nat.le_refl _, hmidhi,
        by omega, rfl, listMerge_init_perm ss ds hlomid hmidhi hhiss, hm⟩)
    (fun J (p, q, o, ()) ml hi1 ih1 => ?_)
  rcases hi1 with ⟨ds', hdl, hlop, hpmid, hmidq, hqhi, hoEq, htkLo, hperm, hml⟩
  wp_unfold
  refine wp_join_group (ts := [])
    (fun _ ml' => ml' = ml)
    (fun _ _ ml' h => by
      subst ml'; wp_unfold
      exact ac_merge_run_tails Γ src dst lo mid hi p q o ss ds ds' R ml Q X
        hlomid hmidhi hlop hpmid hmidq hqhi hhiss hhids hfss hfds
        hdl hoEq htkLo hperm hml hQ)
    (fun Jt hJt => by
      wp_unfold
      refine ⟨fun hpLtB => ⟨fun hqLtB => ?_, fun _ => hJt () ml rfl⟩,
        fun _ => hJt () ml rfl⟩
      have hpLt : p.toNat < mid.toNat := lt_of_ult_true hpLtB
      have hqLt : q.toNat < hi.toNat := lt_of_ult_true hqLtB
      have hpSs : p.toNat < ss.length := Nat.lt_of_lt_of_le hpLt (Nat.le_trans hmidhi hhiss)
      have hqSs : q.toNat < ss.length := Nat.lt_of_lt_of_le hqLt hhiss
      have hoLtHi : o.toNat < hi.toNat := by omega
      have hoDs : o.toNat < ds'.length := hdl.symm ▸ Nat.lt_of_lt_of_le hoLtHi hhids
      have ho1 : (o + 1).toNat = o.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hoDs (hdl.symm ▸ hfds))
      have hp1 : (p + 1).toNat = p.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hpSs hfss)
      have hq1 : (q + 1).toNat = q.toNat + 1 := bv64_add1_lt60 (Nat.lt_trans hqSs hfss)
      refine load32_step hpSs (mem2_l hml) (addr_mul4 src p) ?_
      refine load32_step hqSs (mem2_l hml) (addr_mul4 src q) ?_
      refine wp_join_group (ts := [i64, i64])
        (fun (p', q', ()) m' => ∃ ds'' : List (BitVec 32),
          ds''.length = ds.length ∧
          lo.toNat ≤ p'.toNat ∧ p'.toNat ≤ mid.toNat ∧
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
        (by rintro _ ⟨p', q', ⟨⟩⟩ m' ⟨ds'', hdl', hlop', hpmid', hmidq', hqhi', hoEq',
              htk', hperm', hdec, hml'⟩
            dsimp only [Blocks.get_here]; wp_unfold
            exact ih1 (p', q', o + 1, ()) m' hdec
              ⟨ds'', hdl', hlop', hpmid', hmidq', hqhi', hoEq', htk', hperm', hml'⟩)
        (fun Jnx hJnx => by
          wp_unfold
          refine ⟨fun _ => ?_, fun _ => ?_⟩
          · refine store32_step ss[p.toNat] hoDs (mem2_r hml) (addr_mul4 dst o) ?_
            intro hmem'
            obtain ⟨htk', hperm'⟩ := listMerge_step_p hlop hpLt hmidq hqhi
              hhiss (hdl ▸ hhids) hoEq htkLo rfl hperm
            refine hJnx (p + 1, q, ()) _ ⟨ds'.set o.toNat ss[p.toNat],
              by rw [List.length_set, hdl], by rw [hp1]; exact Nat.le_succ_of_le hlop,
              by rw [hp1]; exact hpLt, hmidq, hqhi, by rw [ho1, hp1]; omega,
              htk', ho1 ▸ hp1 ▸ hperm', by rw [hp1]; omega, mem2_r_out hmem'⟩
          · refine store32_step ss[q.toNat] hoDs (mem2_r hml) (addr_mul4 dst o) ?_
            intro hmem'
            obtain ⟨htk', hperm'⟩ := listMerge_step_q hlop hpmid hmidq hqLt
              hhiss (hdl ▸ hhids) hoEq htkLo rfl hperm
            refine hJnx (p, q + 1, ()) _ ⟨ds'.set o.toNat ss[q.toNat],
              by rw [List.length_set, hdl], hlop, hpmid,
              by rw [hq1]; exact Nat.le_succ_of_le hmidq, by rw [hq1]; exact hqLt,
              by rw [ho1, hq1]; omega, htk', ho1 ▸ hq1 ▸ hperm', by rw [hq1]; omega,
              mem2_r_out hmem'⟩))

/-- `ac_merge_pass` satisfies `mergePassSpec`. -/
public theorem ac_merge_pass_wp (Γ : Env) (hRun : Γ.Has "ac_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ ac_merge_pass_body xs m Q X := by
  rintro ⟨src, dst, n, width, ⟨⟩⟩ mem Q X
    ⟨ss, ds, R, hm, hw1, hwn, hnss, hnds, hfss, hfds, hQ⟩
  unfold Func.wp ac_merge_pass_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (lo, ()) ml => ∃ ds' : List (BitVec 32),
      ds'.length = ds.length ∧
      lo.toNat ≤ n.toNat ∧
      List.Perm (ds'.take lo.toNat) (ss.take lo.toNat) ∧
      (array (t := i32) src ss ⋆ array (t := i32) dst ds' ⋆ R) ml)
    (fun (lo, ()) _ => n.toNat - lo.toNat)
    (fun J hJ => by
      wp_unfold; exact hJ (0#64, ()) mem ⟨ds, rfl, Nat.zero_le _, List.Perm.refl _, hm⟩)
    (fun J (lo, ()) ml hi ih => ?_)
  rcases hi with ⟨ds', hdl, hlon, hperm, hml⟩
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hloLt : lo.toNat < n.toNat := lt_of_ult_true hlt
    have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hnss hfss
    have hw60 : width.toNat < 2 ^ 60 := Nat.lt_trans hwn hn60
    have hrem : (n - lo).toNat = n.toNat - lo.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr hlon)
    have hlo_w : (lo + width).toNat = lo.toNat + width.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt
        (Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans hloLt hn60) hw60) (by decide))]
    have hw2 : (width + width).toNat = 2 * width.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt
        (Nat.lt_trans (Nat.add_lt_add hw60 hw60) (by decide)), Nat.two_mul]
    have hlo_w2 : (lo + (width + width)).toNat = lo.toNat + 2 * width.toNat := by
      rw [BitVec.toNat_add, hw2, Nat.mod_eq_of_lt
        (Nat.lt_trans (Nat.add_lt_add (Nat.lt_trans hloLt hn60)
          (Nat.mul_lt_mul_of_pos_left hw60 Nat.two_pos)) (by decide))]
    refine wp_join_group (ts := [i64])
      (fun (mid, ()) m1 => m1 = ml ∧
        mid.toNat = min (lo.toNat + width.toNat) n.toNat ∧
        lo.toNat ≤ mid.toNat ∧ mid.toNat ≤ n.toNat)
      (by rintro _ ⟨mid, ⟨⟩⟩ m1 ⟨hm1, hmidMin, hlomid, hmidn⟩
          subst m1; wp_unfold
          refine wp_join_group (ts := [i64])
            (fun (hi', ()) m2 => m2 = ml ∧
              hi'.toNat = min (lo.toNat + 2 * width.toNat) n.toNat ∧
              mid.toNat ≤ hi'.toNat ∧ hi'.toNat ≤ n.toNat)
            (by rintro _ ⟨hi', ⟨⟩⟩ m2 ⟨hm2, hhiMin, hmidhi, hhin⟩
                subst m2; wp_unfold
                refine ⟨fun _ m3 => ∃ ds2 : List (BitVec 32),
                    ds2.length = ds'.length ∧ ds2.take lo.toNat = ds'.take lo.toNat ∧
                    List.Perm (slice32 ds2 lo.toNat (hi'.toNat - lo.toNat))
                      (slice32 ss lo.toNat (hi'.toNat - lo.toNat)) ∧
                    (array (t := i32) src ss ⋆ array (t := i32) dst ds2 ⋆ R) m3,
                  X, ?_, ?_, fun _ _ _ _ h => h⟩
                · exact hRun _ ml _ X ⟨ss, ds', R, hml, hlomid, hmidhi,
                    Nat.le_trans hhin hnss, Nat.le_trans hhin (hdl.symm ▸ hnds),
                    hfss, hdl ▸ hfds, fun ds2 m3 hdl2 htk2 hperm2 hm3 =>
                      ⟨ds2, hdl2, htk2, hperm2, hm3⟩⟩
                · rintro ⟨_, ⟨⟩⟩ m3 ⟨ds2, hdl2, htk2, hperm2, hm3⟩
                  wp_unfold
                  have hltHi : lo.toNat < hi'.toNat := by
                    rw [hhiMin]; exact Nat.lt_min.mpr ⟨by omega, hloLt⟩
                  exact ih (hi', ()) m3 (by dsimp only; exact Nat.sub_lt_sub_left hloLt hltHi)
                    ⟨ds2, hdl2.trans hdl, hhin,
                      listMerge_pass_combine (Nat.le_of_lt hltHi) hperm htk2 hperm2, hm3⟩)
            (fun Jhi hJhi => by
              wp_unfold
              refine ⟨fun hlt2 => ?_, fun hge2 => ?_⟩
              · have hlt2' : n.toNat - lo.toNat < 2 * width.toNat := by
                  have h := lt_of_ult_true hlt2; rwa [hrem, hw2] at h
                exact hJhi (n, ()) ml
                  ⟨rfl, (Nat.min_eq_right (by omega)).symm, hmidn, Nat.le_refl _⟩
              · have hge2' : 2 * width.toNat ≤ n.toNat - lo.toNat := by
                  have h := le_of_ult_false hge2; rwa [hrem, hw2] at h
                refine hJhi (lo + (width + width), ()) ml ⟨rfl, ?_, ?_, by rw [hlo_w2]; omega⟩
                · rw [hlo_w2]; exact (Nat.min_eq_left (by omega)).symm
                · rw [hlo_w2, hmidMin]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)))
      (fun Jm hJm => by
        wp_unfold
        refine ⟨fun hlt1 => ?_, fun hge1 => ?_⟩
        · have hlt1' : n.toNat - lo.toNat < width.toNat := by
            have h := lt_of_ult_true hlt1; rwa [hrem] at h
          exact hJm (n, ()) ml ⟨rfl, (Nat.min_eq_right (by omega)).symm, hlon, Nat.le_refl _⟩
        · have hge1' : width.toNat ≤ n.toNat - lo.toNat := by
            have h := le_of_ult_false hge1; rwa [hrem] at h
          refine hJm (lo + width, ()) ml ⟨rfl, ?_, by rw [hlo_w]; omega, by rw [hlo_w]; omega⟩
          rw [hlo_w]; exact (Nat.min_eq_left (by omega)).symm)
  · have hloEq : lo.toNat = n.toNat := Nat.le_antisymm hlon (le_of_ult_false hge)
    exact hQ ds' ml hdl (hloEq ▸ hperm) hml

/-- `ac_sort_u32` satisfies `sortSpec`. -/
public theorem ac_sort_u32_wp (Γ : Env)
    (hPass : Γ.Has "ac_merge_pass" mergePassSpec)
    (hCopy : Γ.Has "ac_copy_u32" copySpec) :
    ∀ xs m Q X, sortSpec xs m Q X → Func.wp Γ ac_sort_u32_body xs m Q X := by
  rintro ⟨arr, tmp, n, ⟨⟩⟩ mem Q X ⟨as0, ts0, R, hm, hna, hnt, hfa, hft, hQ⟩
  unfold Func.wp ac_sort_u32_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (width, ()) ml => ∃ as' ts' : List (BitVec 32),
      as'.length = as0.length ∧ ts'.length = ts0.length ∧
      1 ≤ width.toNat ∧
      List.Perm (as'.take n.toNat) (as0.take n.toNat) ∧
      (array (t := i32) arr as' ⋆ array (t := i32) tmp ts' ⋆ R) ml)
    (fun (width, ()) _ => n.toNat - width.toNat)
    (fun J hJ => by
      wp_unfold; exact hJ (1#64, ()) mem ⟨as0, ts0, rfl, rfl, by decide, List.Perm.refl _, hm⟩)
    (fun J (width, ()) ml hi ih => ?_)
  rcases hi with ⟨as', ts', hal, htl, hw1, hperm, hml⟩
  wp_unfold
  refine ⟨fun hwLt => ?_, fun _ => hQ as' ts' ml hal htl hperm hml⟩
  have hwLtN : width.toNat < n.toNat := lt_of_ult_true hwLt
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hna hfa
  have hw2Eq : (width + width).toNat = 2 * width.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.two_mul]
  refine ⟨fun _ m1 => ∃ ts1 : List (BitVec 32),
      ts1.length = ts'.length ∧
      List.Perm (ts1.take n.toNat) (as'.take n.toNat) ∧
      (array (t := i32) arr as' ⋆ array (t := i32) tmp ts1 ⋆ R) m1,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · exact hPass _ ml _ X ⟨as', ts', R, hml, hw1, hwLtN,
      hal.symm ▸ hna, htl.symm ▸ hnt, hal ▸ hfa, htl ▸ hft,
      fun ts1 m1 htl1 hp1 hm1 => ⟨ts1, htl1, hp1, hm1⟩⟩
  · rintro ⟨_, ⟨⟩⟩ m1 ⟨ts1, htl1, hp1, hm1⟩
    wp_unfold
    refine ⟨fun hw2Lt => ?_, fun _ => ?_⟩
    · have hw2LtN : (width + width).toNat < n.toNat := lt_of_ult_true hw2Lt
      have hw4Eq : ((width + width) + (width + width)).toNat = 4 * width.toNat := by
        rw [BitVec.toNat_add, hw2Eq, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨fun _ m2 => ∃ as2 : List (BitVec 32),
          as2.length = as'.length ∧
          List.Perm (as2.take n.toNat) (ts1.take n.toNat) ∧
          (array (t := i32) tmp ts1 ⋆ array (t := i32) arr as2 ⋆ R) m2,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · exact hPass _ m1 _ X ⟨ts1, as', R, mem2_r_out (mem2_l hm1),
          by dsimp only [Arg.val]; rw [hw2Eq]; exact Nat.le_trans hw1 (by omega), hw2LtN,
          (htl1.trans htl).symm ▸ hnt, hal.symm ▸ hna, (htl1.trans htl) ▸ hft, hal ▸ hfa,
          fun as2 m2 hal2 hp2 hm2 => ⟨as2, hal2, hp2, hm2⟩⟩
      · rintro ⟨_, ⟨⟩⟩ m2 ⟨as2, hal2, hp2, hm2⟩
        wp_unfold
        refine ih ((width + width) + (width + width), ()) m2
          (by dsimp only; omega)
          ⟨as2, ts1, hal2.trans hal, htl1.trans htl, by omega,
            hp2.trans (hp1.trans hperm), mem2_r_out (mem2_l hm2)⟩
    · refine ⟨fun _ m2 => ∃ as2 : List (BitVec 32),
          as2.length = as'.length ∧
          as2.take n.toNat = ts1.take n.toNat ∧
          (array (t := i32) arr as2 ⋆ array (t := i32) tmp ts1 ⋆ R) m2,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · exact hCopy _ m1 _ X ⟨as', ts1, R, hm1, hal.symm ▸ hna, (htl1.trans htl).symm ▸ hnt,
          hal ▸ hfa, (htl1.trans htl) ▸ hft,
          fun as2 m2 hal2 htk2 hm2 => ⟨as2, hal2, htk2, hm2⟩⟩
      · rintro ⟨_, ⟨⟩⟩ m2 ⟨as2, hal2, htk2, hm2⟩
        wp_unfold
        exact hQ as2 ts1 m2 (hal2.trans hal) (htl1.trans htl) (htk2 ▸ hp1.trans hperm) hm2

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
  wp_unfold
  refine wp_join_group (ts := [i64])
    (fun (n1, ()) m1 => ∃ as1 : List (BitVec 32),
      as1.length = as0.length ∧ 1 ≤ n1.toNat ∧ n1.toNat ≤ n.toNat ∧
      as1.take n1.toNat =
        (if (flags &&& 4#32 != 0#32) then erase0Bv32 (as0.take n.toNat) else as0.take n.toNat) ∧
      (array (t := i32) arr as1 ⋆ array (t := i32) tmp ts0 ⋆ R) m1)
    (by rintro _ ⟨n1, ⟨⟩⟩ m1 ⟨as1, hal1, hn1_ge, hn1_le, htk1, hm1⟩
        wp_unfold
        refine wp_join_group (ts := [i64])
          (fun (n2, ()) m2 => ∃ as2 ts2 : List (BitVec 32),
            n2 = n1 ∧ as2.length = as0.length ∧ ts2.length = ts0.length ∧
            (if (flags &&& 1#32 != 0#32) then List.Perm (as2.take n1.toNat) (as1.take n1.toNat)
              else as2.take n1.toNat = as1.take n1.toNat) ∧
            (array (t := i32) arr as2 ⋆ array (t := i32) tmp ts2 ⋆ R) m2)
          (by rintro _ ⟨n2, ⟨⟩⟩ m2 ⟨as2, ts2, hn2eq, hal2, htl2, hp2, hm2⟩
              subst n2
              wp_unfold
              refine wp_join_group (ts := [i64])
                (fun (n3, ()) m3 => ∃ as3 : List (BitVec 32),
                  as3.length = as2.length ∧ 1 ≤ n3.toNat ∧ n3.toNat ≤ n1.toNat ∧
                  as3.take n3.toNat = (if (flags &&& 2#32 != 0#32)
                    then dedupBv32 (as2.take n1.toNat) else as2.take n1.toNat) ∧
                  (array (t := i32) arr as3 ⋆ array (t := i32) tmp ts2 ⋆ R) m3)
                (by rintro _ ⟨n3, ⟨⟩⟩ m3 ⟨as3, hal3, hn3_ge, hn3_le, htk3, hm3⟩
                    wp_unfold
                    exact hQ n3 as3 ts2 m3 (hal3.trans hal2) htl2 hn3_ge
                      (Nat.le_trans hn3_le hn1_le)
                      ⟨as1.take n1.toNat, as2.take n1.toNat, htk1, hp2, htk3⟩ hm3)
                (fun J3 hJ3 => by
                  wp_unfold
                  refine ⟨fun hfl2 => ?_, fun hfl20 => ?_⟩
                  · refine ⟨fun r m3 => ∃ as3,
                        as3.length = as2.length ∧ 1 ≤ r.1.toNat ∧ r.1.toNat ≤ n1.toNat ∧
                        as3.take r.1.toNat = dedupBv32 (as2.take n1.toNat) ∧
                        (array (t := i32) arr as3 ⋆ array (t := i32) tmp ts2 ⋆ R) m3,
                      X, ?_, ?_, fun _ _ _ _ h => h⟩
                    · exact hDedup _ m2 _ X ⟨as2, array (t := i32) tmp ts2 ⋆ R,
                        mem2_l hm2, hn1_ge, Nat.le_trans hn1_le (hal2.symm ▸ hna), hal2 ▸ hfa,
                        fun n3 as3 m3 hal3 hn3_ge hn3_le htk3 hm3 =>
                          ⟨as3, hal3, hn3_ge, hn3_le, htk3, mem2_l_out hm3⟩⟩
                    · rintro ⟨n3, ⟨⟩⟩ m3 ⟨as3, hal3, hn3_ge, hn3_le, htk3, hm3⟩
                      wp_unfold
                      refine hJ3 (n3, ()) m3 ⟨as3, hal3, hn3_ge, hn3_le, ?_, hm3⟩
                      rw [flag_bne_true (by decide) hfl2]; exact htk3
                  · refine hJ3 (n1, ()) m2 ⟨as2, rfl, hn1_ge, Nat.le_refl _, ?_, hm2⟩
                    rw [flag_bne_false (by decide) hfl20]; rfl))
          (fun J2 hJ2 => by
            wp_unfold
            refine ⟨fun hfl1 => ?_, fun hfl10 => ?_⟩
            · refine ⟨fun r m2 => ∃ as2 ts2 : List (BitVec 32),
                  r.1 = n1 ∧ as2.length = as1.length ∧ ts2.length = ts0.length ∧
                  List.Perm (as2.take n1.toNat) (as1.take n1.toNat) ∧
                  (array (t := i32) arr as2 ⋆ array (t := i32) tmp ts2 ⋆ R) m2,
                X, ?_, ?_, fun _ _ _ _ h => h⟩
              · exact hSort _ m1 _ X ⟨as1, ts0, R, hm1,
                  Nat.le_trans hn1_le (hal1.symm ▸ hna), Nat.le_trans hn1_le hnt,
                  hal1 ▸ hfa, hft,
                  fun as2 ts2 m2 hal2 htl2 hp2 hm2 => ⟨as2, ts2, rfl, hal2, htl2, hp2, hm2⟩⟩
              · rintro ⟨n2, ⟨⟩⟩ m2 ⟨as2, ts2, rfl, hal2, htl2, hp2, hm2⟩
                wp_unfold
                refine hJ2 (n2, ()) m2 ⟨as2, ts2, rfl, hal2.trans hal1, htl2, ?_, hm2⟩
                rw [flag_bne_true (by decide) hfl1]; exact hp2
            · refine hJ2 (n1, ()) m1 ⟨as1, ts0, rfl, hal1, rfl, ?_, hm1⟩
              rw [flag_bne_false (by decide) hfl10]; rfl))
    (fun J1 hJ1 => by
      wp_unfold
      refine ⟨fun hfl4 => ?_, fun hfl40 => ?_⟩
      · refine ⟨fun r m1 => ∃ as1,
            as1.length = as0.length ∧ 1 ≤ r.1.toNat ∧ r.1.toNat ≤ n.toNat ∧
            as1.take r.1.toNat = erase0Bv32 (as0.take n.toNat) ∧
            (array (t := i32) arr as1 ⋆ array (t := i32) tmp ts0 ⋆ R) m1,
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · exact hErase0 _ mem _ X ⟨as0, array (t := i32) tmp ts0 ⋆ R, mem2_l hm, hn1, hna, hfa,
            fun n1 as1 m1 hal1 hn1_ge hn1_le htk1 hm1 =>
              ⟨as1, hal1, hn1_ge, hn1_le, htk1, mem2_l_out hm1⟩⟩
        · rintro ⟨n1, ⟨⟩⟩ m1 ⟨as1, hal1, hn1_ge, hn1_le, htk1, hm1⟩
          wp_unfold
          refine hJ1 (n1, ()) m1 ⟨as1, hal1, hn1_ge, hn1_le, ?_, hm1⟩
          rw [flag_bne_true (by decide) hfl4]; exact htk1
      · refine hJ1 (n, ()) mem ⟨as0, rfl, hn1, Nat.le_refl _, ?_, hm⟩
        rw [flag_bne_false (by decide) hfl40]; rfl)

end LeanQbe.T.Examples.GrindCheckers.AC
