/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsPrim
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Bare.Vm.ProofsDupKeys`: FrameCalc WP Proofs for Duplicate-Key Merge Sort (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) all 6
wire-slice comparator, bottom-up merge-sort, and duplicate-key checker functions of
`barevm_module`:
* `bare_slice_le_wp`, `bare_slice_eq_wp`
* `bare_copy_pairs_wp`, `bare_merge_run_wp`, `bare_merge_pass_wp`
* `bare_check_no_dup_keys_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Wire-Slice & `pairsSlice` Helper Lemmas (`<= std3`) -/

theorem wireSlice_toList_eq {wbs : List UInt8} {off len : Nat}
    (hbd : off + len ≤ wbs.length) :
    (wireSlice (toBA wbs) (off, len)).data.toList = (wbs.drop off).take len := by
  unfold wireSlice
  simpa only [Nat.add_sub_cancel_left] using
    toBA_extract_toList wbs off (off + len) (by wnf_omega) hbd

theorem drop_take_cons_of_lt {α : Type} {xs : List α} {off len : Nat}
    (hlt : 0 < len) (hbd : off + len ≤ xs.length) :
    (xs.drop off).take len = xs[off]'(by wnf_omega) :: (xs.drop (off + 1)).take (len - 1) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_cons]
    rw [Nat.min_eq_left (by wnf_omega), Nat.min_eq_left (by wnf_omega)]; wnf_omega
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
    | succ i' =>
      simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
      congr 1; wnf_omega

theorem lexBytesLe_step {wbs : List UInt8} {off1 off2 len i : Nat}
    (hlt : i < len) (h1 : off1 + len ≤ wbs.length) (h2 : off2 + len ≤ wbs.length) :
    lexBytesLe ((wbs.drop (off1 + i)).take (len - i)) ((wbs.drop (off2 + i)).take (len - i)) =
      let a := (wbs[off1 + i]'(by wnf_omega)).toNat
      let b := (wbs[off2 + i]'(by wnf_omega)).toNat
      if a < b then true
      else if a > b then false
      else lexBytesLe ((wbs.drop (off1 + (i + 1))).take (len - (i + 1)))
        ((wbs.drop (off2 + (i + 1))).take (len - (i + 1))) := by
  have hd1 := drop_take_cons_of_lt (xs := wbs) (off := off1 + i) (len := len - i)
    (by wnf_omega) (by wnf_omega)
  have hd2 := drop_take_cons_of_lt (xs := wbs) (off := off2 + i) (len := len - i)
    (by wnf_omega) (by wnf_omega)
  rw [hd1, hd2]
  simp only [lexBytesLe, show off1 + i + 1 = off1 + (i + 1) by wnf_omega,
    show off2 + i + 1 = off2 + (i + 1) by wnf_omega, show len - i - 1 = len - (i + 1) by wnf_omega]

theorem wireSlice_eq_iff_forall {wbs : List UInt8} {off1 len1 off2 len2 : Nat}
    (h1 : off1 + len1 ≤ wbs.length) (h2 : off2 + len2 ≤ wbs.length) :
    wireSlice (toBA wbs) (off1, len1) = wireSlice (toBA wbs) (off2, len2) ↔
      ∃ hlen : len1 = len2, ∀ j, (hj : j < len1) →
        wbs[off1 + j]'(by wnf_omega) = wbs[off2 + j]'(by wnf_omega) := by
  constructor
  · intro heq
    have htl := congrArg (fun ba : ByteArray => ba.data.toList) heq
    rw [wireSlice_toList_eq h1, wireSlice_toList_eq h2] at htl
    have hlen : len1 = len2 := by
      have hl := congrArg List.length htl
      simp only [List.length_take, List.length_drop,
        Nat.min_eq_left (by wnf_omega : len1 ≤ wbs.length - off1),
        Nat.min_eq_left (by wnf_omega : len2 ≤ wbs.length - off2)] at hl
      exact hl
    refine ⟨hlen, fun j hj => ?_⟩
    have hg := congrArg (fun l : List UInt8 => l[j]?) htl
    have hlt1 : j < ((wbs.drop off1).take len1).length := by
      simp only [List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by wnf_omega)]; exact hj
    have hlt2 : j < ((wbs.drop off2).take len2).length := by
      simp only [List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by wnf_omega)]; exact hlen ▸ hj
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hg
    simp only [Option.some.injEq, List.getElem_take, List.getElem_drop] at hg
    exact hg
  · rintro ⟨rfl, hall⟩
    apply ByteArray.ext
    apply Array.ext'
    rw [wireSlice_toList_eq h1, wireSlice_toList_eq h2]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop,
        Nat.min_eq_left (by wnf_omega : len1 ≤ wbs.length - off1),
        Nat.min_eq_left (by wnf_omega : len1 ≤ wbs.length - off2)]
    · intro j hj1 hj2
      simp only [List.length_take, List.length_drop] at hj1
      simp only [List.getElem_take, List.getElem_drop]
      exact hall j (by wnf_omega)

theorem pairsSlice_length (ws : List (BitVec 64)) (lo len : Nat) :
    (pairsSlice ws lo len).length = len := by
  simp only [pairsSlice, List.length_map, List.length_range]

theorem pairsSlice_getElem (ws : List (BitVec 64)) (lo len k : Nat)
    (hk : k < (pairsSlice ws lo len).length) :
    (pairsSlice ws lo len)[k]'hk = pairAt ws (lo + k) := by
  simp only [pairsSlice, List.getElem_map, List.getElem_range]

theorem pairsSlice_zero (ws : List (BitVec 64)) (lo : Nat) :
    pairsSlice ws lo 0 = [] := rfl

theorem pairsSlice_one (ws : List (BitVec 64)) (lo : Nat) :
    pairsSlice ws lo 1 = [pairAt ws lo] := by
  simp only [pairsSlice, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]

theorem pairsSlice_succ (ws : List (BitVec 64)) (lo len : Nat) :
    pairsSlice ws lo (len + 1) = pairsSlice ws lo len ++ [pairAt ws (lo + len)] := by
  simp only [pairsSlice, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem pairsSlice_cons (ws : List (BitVec 64)) (lo len : Nat) :
    pairsSlice ws lo (len + 1) = pairAt ws lo :: pairsSlice ws (lo + 1) len := by
  apply List.ext_getElem
  · simp only [pairsSlice, List.length_map, List.length_range, List.length_cons]
  · intro i hi1 hi2
    cases i with
    | zero => simp only [pairsSlice, List.getElem_map, List.getElem_range, Nat.add_zero,
        List.getElem_cons_zero]
    | succ i' =>
      simp only [pairsSlice, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
      congr 1; wnf_omega

theorem pairsSlice_append (ws : List (BitVec 64)) (lo a b : Nat) :
    pairsSlice ws lo (a + b) = pairsSlice ws lo a ++ pairsSlice ws (lo + a) b := by
  apply List.ext_getElem
  · simp only [pairsSlice, List.length_map, List.length_range, List.length_append]
  · intro i hi1 hi2
    simp only [pairsSlice, List.length_map, List.length_range] at hi1
    by_cases h : i < a
    · rw [List.getElem_append_left (by rw [pairsSlice_length]; exact h)]
      simp only [pairsSlice, List.getElem_map, List.getElem_range]
    · rw [List.getElem_append_right (by rw [pairsSlice_length]; exact Nat.le_of_not_lt h)]
      simp only [pairsSlice, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range]
      congr 1; wnf_omega

theorem pairsSlice_ext {ws1 ws2 : List (BitVec 64)} {lo1 lo2 len : Nat}
    (h : ∀ k, k < len → pairAt ws1 (lo1 + k) = pairAt ws2 (lo2 + k)) :
    pairsSlice ws1 lo1 len = pairsSlice ws2 lo2 len := by
  apply List.ext_getElem
  · simp only [pairsSlice, List.length_map, List.length_range]
  · intro k hk1 _
    simp only [pairsSlice, List.length_map, List.length_range] at hk1
    simp only [pairsSlice, List.getElem_map, List.getElem_range]
    exact h k hk1

theorem pairsSlice_subrange_eq {ws1 ws2 : List (BitVec 64)} {lo1 len1 lo2 len2 : Nat}
    (heq : pairsSlice ws1 lo1 len1 = pairsSlice ws2 lo1 len1)
    (hlo : lo1 ≤ lo2) (hhi : lo2 + len2 ≤ lo1 + len1) :
    pairsSlice ws1 lo2 len2 = pairsSlice ws2 lo2 len2 := by
  apply pairsSlice_ext
  intro k hk
  have hk' : lo2 - lo1 + k < len1 := by wnf_omega
  have hg := congrArg (fun l => l[lo2 - lo1 + k]?) heq
  rw [List.getElem?_eq_getElem (by rw [pairsSlice_length]; exact hk'),
      List.getElem?_eq_getElem (by rw [pairsSlice_length]; exact hk')] at hg
  simp only [Option.some.injEq, pairsSlice_getElem,
    show lo1 + (lo2 - lo1 + k) = lo2 + k by wnf_omega] at hg
  exact hg

theorem mem_pairsSlice_iff {ws : List (BitVec 64)} {lo len : Nat} {d : Nat × Nat} :
    d ∈ pairsSlice ws lo len ↔ ∃ k, k < len ∧ pairAt ws (lo + k) = d := by
  simp only [pairsSlice, List.mem_map, List.mem_range]

theorem pairAt_set_two_eq {ds : List (BitVec 64)} {d : Nat} {v0 v1 : BitVec 64}
    (hd : 2 * d + 1 < ds.length) :
    pairAt ((ds.set (2 * d) v0).set (2 * d + 1) v1) d = (v0.toNat, v1.toNat) := by
  unfold pairAt
  rw [getD0_set_ne (ds.set (2 * d) v0) (2 * d + 1) (2 * d) v1 (by wnf_omega),
      getD0_set_self ds (2 * d) v0 (by wnf_omega),
      getD0_set_self (ds.set (2 * d) v0) (2 * d + 1) v1 (by rw [List.length_set]; exact hd)]

theorem pairAt_set_two_ne {ds : List (BitVec 64)} {d j : Nat} {v0 v1 : BitVec 64}
    (hne : j ≠ d) :
    pairAt ((ds.set (2 * d) v0).set (2 * d + 1) v1) j = pairAt ds j := by
  unfold pairAt
  rw [getD0_set_ne (ds.set (2 * d) v0) (2 * d + 1) (2 * j) v1 (by wnf_omega),
      getD0_set_ne ds (2 * d) (2 * j) v0 (by wnf_omega),
      getD0_set_ne (ds.set (2 * d) v0) (2 * d + 1) (2 * j + 1) v1 (by wnf_omega),
      getD0_set_ne ds (2 * d) (2 * j + 1) v0 (by wnf_omega)]

theorem pairsInBounds_perm {w : Nat} {xs ys : List (Nat × Nat)}
    (hp : List.Perm xs ys) (h : PairsInBounds w xs) : PairsInBounds w ys :=
  fun d hd => h d (hp.mem_iff.mpr hd)

theorem pairsInBounds_subslice {w : Nat} {ws : List (BitVec 64)} {lo1 len1 lo2 len2 : Nat}
    (h : PairsInBounds w (pairsSlice ws lo1 len1))
    (hlo : lo1 ≤ lo2) (hhi : lo2 + len2 ≤ lo1 + len1) :
    PairsInBounds w (pairsSlice ws lo2 len2) := by
  intro d hd
  rcases mem_pairsSlice_iff.mp hd with ⟨k, hk, rfl⟩
  apply h
  exact mem_pairsSlice_iff.mpr ⟨lo2 - lo1 + k, by wnf_omega, by congr 1; wnf_omega⟩

theorem noAdjDupSlices_step {wire : ByteArray} {ws : List (BitVec 64)} {i n : Nat}
    (hi : i + 1 < n) :
    noAdjDupSlices wire (pairsSlice ws i (n - i)) =
      ((wireSlice wire (pairAt ws i) != wireSlice wire (pairAt ws (i + 1))) &&
        noAdjDupSlices wire (pairsSlice ws (i + 1) (n - (i + 1)))) := by
  have h1 : n - i = (n - (i + 1)) + 1 := by wnf_omega
  have h2 : n - (i + 1) = (n - (i + 2)) + 1 := by wnf_omega
  rw [h1, pairsSlice_cons]
  conv => lhs; rw [h2, pairsSlice_cons]
  simp only [noAdjDupSlices]
  rw [← pairsSlice_cons, ← h2]

theorem hasNoDupsB_of_length_le_one {α : Type} [BEq α] :
    ∀ (xs : List α), xs.length ≤ 1 → hasNoDupsB xs = true
  | [], _ => rfl
  | [_], _ => by simp only [hasNoDupsB, List.contains_nil, Bool.not_false, Bool.and_self]
  | _ :: _ :: _, h => by simp only [List.length_cons] at h; wnf_omega

/-! ## 2. Call Helpers for DupKeys Functions (`<= std3`) -/

private theorem call_slice_le {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {wire off1 len1 off2 len2 : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {wbs : List UInt8} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_slice_le" sliceLeSpec)
    (hm : (bytes wire wbs ⋆ R) m) (hfit : wbs.length < 2 ^ 60)
    (h1 : off1.toNat + len1.toNat ≤ wbs.length)
    (h2 : off2.toNat + len2.toNat ≤ wbs.length)
    (hcont : wp Γ Q X (k (if sliceLe (toBA wbs) (off1.toNat, len1.toNat)
      (off2.toNat, len2.toNat) then 1#64 else 0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_slice_le"
      (Arg.var wire, Arg.var off1, Arg.var len1, Arg.var off2, Arg.var len2, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (wire, off1, len1, off2, len2, ()) m _ _ ⟨wbs, R, hm, hfit, h1, h2, hcont⟩

private theorem call_slice_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {wire off1 len1 off2 len2 : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {wbs : List UInt8} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_slice_eq" sliceEqSpec)
    (hm : (bytes wire wbs ⋆ R) m) (hfit : wbs.length < 2 ^ 60)
    (h1 : off1.toNat + len1.toNat ≤ wbs.length)
    (h2 : off2.toNat + len2.toNat ≤ wbs.length)
    (hcont : wp Γ Q X (k (if wireSlice (toBA wbs) (off1.toNat, len1.toNat) ==
      wireSlice (toBA wbs) (off2.toNat, len2.toNat) then 1#64 else 0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_slice_eq"
      (Arg.var wire, Arg.var off1, Arg.var len1, Arg.var off2, Arg.var len2, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (wire, off1, len1, off2, len2, ()) m _ _ ⟨wbs, R, hm, hfit, h1, h2, hcont⟩

private theorem call_copy_pairs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {src dst srcI srcEnd dstI : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {ss ds : List (BitVec 64)} {cap : Nat} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_copy_pairs" copyPairsSpec)
    (hm : (array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m)
    (hss : ss.length = 2 * cap) (hds : ds.length = 2 * cap)
    (hle : srcI.toNat ≤ srcEnd.toNat) (hend : srcEnd.toNat ≤ cap)
    (hdst : dstI.toNat + (srcEnd.toNat - srcI.toNat) ≤ cap) (hcap : cap < 2 ^ 30)
    (hcont : ∀ ds' m', ds'.length = ds.length →
      pairsSlice ds' 0 dstI.toNat = pairsSlice ds 0 dstI.toNat →
      pairsSlice ds' dstI.toNat (srcEnd.toNat - srcI.toNat) =
        pairsSlice ss srcI.toNat (srcEnd.toNat - srcI.toNat) →
      (array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
      wp Γ Q X (k (dstI + (srcEnd - srcI), ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_copy_pairs"
      (Arg.var src, Arg.var dst, Arg.var srcI, Arg.var srcEnd, Arg.var dstI, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (src, dst, srcI, srcEnd, dstI, ()) m _ _
    ⟨ss, ds, cap, R, hm, hss, hds, hle, hend, hdst, hcap, hcont⟩

private theorem call_merge_run {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {wire src dst lo mid hi : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {wbs : List UInt8} {ss ds : List (BitVec 64)} {cap : Nat} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_merge_run" mergeRunSpec)
    (hm : (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m)
    (hfit : wbs.length < 2 ^ 60) (hss : ss.length = 2 * cap) (hds : ds.length = 2 * cap)
    (h1 : lo.toNat ≤ mid.toNat) (h2 : mid.toNat ≤ hi.toNat) (h3 : hi.toNat ≤ cap)
    (hcap : cap < 2 ^ 30)
    (hbd : PairsInBounds wbs.length (pairsSlice ss lo.toNat (hi.toNat - lo.toNat)))
    (hpw1 : (pairsSlice ss lo.toNat (mid.toNat - lo.toNat)).Pairwise
      (fun a b => sliceLe (toBA wbs) a b = true))
    (hpw2 : (pairsSlice ss mid.toNat (hi.toNat - mid.toNat)).Pairwise
      (fun a b => sliceLe (toBA wbs) a b = true))
    (hcont : ∀ ds' m', ds'.length = ds.length →
      pairsSlice ds' 0 lo.toNat = pairsSlice ds 0 lo.toNat →
      List.Perm (pairsSlice ds' lo.toNat (hi.toNat - lo.toNat))
        (pairsSlice ss lo.toNat (hi.toNat - lo.toNat)) →
      (pairsSlice ds' lo.toNat (hi.toNat - lo.toNat)).Pairwise
        (fun a b => sliceLe (toBA wbs) a b = true) →
      (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
      wp Γ Q X (k (hi, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_merge_run"
      (Arg.var wire, Arg.var src, Arg.var dst, Arg.var lo, Arg.var mid, Arg.var hi, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (wire, src, dst, lo, mid, hi, ()) m _ _
    ⟨wbs, ss, ds, cap, R, hm, hfit, hss, hds, h1, h2, h3, hcap, hbd, hpw1, hpw2, hcont⟩

private theorem call_merge_pass {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {wire src dst n width : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {wbs : List UInt8} {ss ds : List (BitVec 64)} {cap : Nat} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_merge_pass" mergePassSpec)
    (hm : (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds ⋆ R) m)
    (hfit : wbs.length < 2 ^ 60) (hss : ss.length = 2 * cap) (hds : ds.length = 2 * cap)
    (hn : n.toNat ≤ cap) (hw0 : 0 < width.toNat) (hw : width.toNat < 2 ^ 30) (hcap : cap < 2 ^ 30)
    (hbd : PairsInBounds wbs.length (pairsSlice ss 0 n.toNat))
    (hpw : ∀ j, j * width.toNat < n.toNat →
      (pairsSlice ss (j * width.toNat)
        (min width.toNat (n.toNat - j * width.toNat))).Pairwise
        (fun a b => sliceLe (toBA wbs) a b = true))
    (hcont : ∀ ds' m', ds'.length = ds.length →
      List.Perm (pairsSlice ds' 0 n.toNat) (pairsSlice ss 0 n.toNat) →
      (∀ j, j * (2 * width.toNat) < n.toNat →
        (pairsSlice ds' (j * (2 * width.toNat))
          (min (2 * width.toNat) (n.toNat - j * (2 * width.toNat)))).Pairwise
          (fun a b => sliceLe (toBA wbs) a b = true)) →
      (bytes wire wbs ⋆ array (t := i64) src ss ⋆ array (t := i64) dst ds' ⋆ R) m' →
      wp Γ Q X (k (n, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_merge_pass"
      (Arg.var wire, Arg.var src, Arg.var dst, Arg.var n, Arg.var width, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (wire, src, dst, n, width, ()) m _ _
    ⟨wbs, ss, ds, cap, R, hm, hfit, hss, hds, hn, hw0, hw, hcap, hbd, hpw, hcont⟩

/-! ## 3. BitVec & Bounds Micro-Helpers + WP Proofs for `bare_slice_{le,eq}` (`<= std3`) -/

private theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem bv64_ult_true {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := of_decide_eq_true h

private theorem bv64_ult_false {a b : BitVec 64} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := Nat.le_of_not_lt (of_decide_eq_false h)

private theorem bv64_ule_true {a b : BitVec 64} (h : BitVec.ule a b = true) :
    a.toNat ≤ b.toNat := of_decide_eq_true h

private theorem bv64_ule_false {a b : BitVec 64} (h : BitVec.ule a b = false) :
    b.toNat < a.toNat := Nat.lt_of_not_le (of_decide_eq_false h)

private theorem bv64_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_add1_toNat {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1).toNat = a.toNat + 1 := bv64_add_toNat_of_lt h

private theorem bv64_sub_toNat_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le h

private theorem bv64_sub1_toNat {a : BitVec 64} (h : 1 ≤ a.toNat) :
    (a - 1).toNat = a.toNat - 1 := bv64_sub_toNat_of_le h

private theorem bv64_add_ofNat_eq (base a b : BitVec 64) :
    base + (a + b) = base + BitVec.ofNat 64 (a.toNat + b.toNat) :=
  congrArg (base + ·) (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]))

private theorem nat_add_lt_of_lt_add_le {a b len tot : Nat} (hi : a < len) (hle : b + len ≤ tot) :
    b + a < tot :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hle

private theorem nat_le_add_of_sub_lt {a b c : Nat} (h : a - b < c) : a ≤ b + c := by
  by_cases hba : b ≤ a
  · rw [← Nat.add_sub_of_le hba]; exact Nat.add_le_add_left (Nat.le_of_lt h) b
  · exact Nat.le_trans (Nat.le_of_not_le hba) (Nat.le_add_right _ _)

private theorem nat_add_le_of_not_sub_lt {a b c : Nat} (h1 : b ≤ a) (h2 : ¬ (a - b < c)) :
    b + c ≤ a := by
  rw [← Nat.add_sub_of_le h1]; exact Nat.add_le_add_left (Nat.le_of_not_lt h2) b

private theorem nat_sub_eq_of_eq_add_sub {a b c d : Nat} (hle : a ≤ b) (h : b + c = d) :
    d - a = (b - a) + c := by
  rw [← h, Nat.sub_add_comm hle]

private theorem nat_two_mul_next_lt {i n cap len : Nat} (hi1 : i + 1 < n) (hn : n ≤ cap)
    (hlen : len = 2 * cap) :
    2 * i < len ∧ 2 * i + 1 < len ∧ 2 * i + 2 < len ∧ 2 * i + 3 < len ∧
    2 * (i + 1) < len ∧ 2 * (i + 1) + 1 < len := by
  have hlt : 2 * i + 3 < len := by
    rw [hlen]
    have hmul : 2 * (i + 2) ≤ 2 * cap := Nat.mul_le_mul_left 2 (Nat.le_trans hi1 hn)
    rw [Nat.mul_add] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hmul
  have h1' : 2 * (i + 1) = 2 * i + 2 := by rw [Nat.mul_add, Nat.mul_one]
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hlt,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hlt,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hlt, hlt,
    h1' ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hlt,
    h1' ▸ hlt⟩

private theorem nat_add_lt_2_64_of_lt30 {a b : Nat} (ha : a < 2 ^ 30) (hb : b < 2 ^ 31) :
    a + b < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)

private theorem nat_sub_mul4_lt {n w : Nat} (hwn : w < n) (hw0 : 0 < w) :
    n - 4 * w < n - w := by
  have h4w : w < 4 * w := by
    have h := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 4) hw0
    rw [Nat.one_mul] at h; exact h
  exact Nat.sub_lt_sub_left hwn h4w

private theorem bv64_zext_u8_toNat (b : UInt8) :
    (BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  have hlt8 := b.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8,
    Nat.mod_eq_of_lt (Nat.lt_trans hlt8 (by decide))]

private theorem bv32_zext_u8_toNat (b : UInt8) :
    (BitVec.setWidth 32 (BitVec.ofNat 8 b.toNat)).toNat = b.toNat := by
  have hlt8 := b.toNat_lt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8,
    Nat.mod_eq_of_lt (Nat.lt_trans hlt8 (by decide))]

private theorem pairAt_eq_getElem (xs : List (BitVec 64)) {i : Nat}
    (h0 : 2 * i < xs.length) (h1 : 2 * i + 1 < xs.length) :
    ((xs[2 * i]'h0).toNat, (xs[2 * i + 1]'h1).toNat) = pairAt xs i := by
  unfold pairAt
  rw [getD0_eq_getElem xs (2 * i) h0, getD0_eq_getElem xs (2 * i + 1) h1]

theorem bare_slice_le_wp (Γ : Env) :
    ∀ xs m Q X, sliceLeSpec xs m Q X → Func.wp Γ bare_slice_le_body xs m Q X := by
  rintro ⟨wire, off1, len1, off2, len2, ⟨⟩⟩ mem Q X ⟨wbs, R, hm, hfit, h1, h2, hQ⟩
  unfold Func.wp bare_slice_le_body
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hlt' := bv64_ult_true hlt
    have hs : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) = true := by
      simp only [sliceLe, hlt', ↓reduceIte]
    rw [hs] at hQ; exact hQ
  · have hge' : ¬ (len1.toNat < len2.toNat) := of_decide_eq_false hge
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · have hgt' := bv64_ult_true hgt
      have hs : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) = false := by
        simp only [sliceLe, hge', ↓reduceIte, show len1.toNat > len2.toNat from hgt']
      rw [hs] at hQ; exact hQ
    · have hle' : ¬ (len2.toNat < len1.toNat) := of_decide_eq_false hle
      have hlenEq : len1.toNat = len2.toNat := by wnf_omega
      have h1' : off1.toNat + len2.toNat ≤ wbs.length := hlenEq ▸ h1
      have hSliceEq : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
          lexBytesLe ((wbs.drop off1.toNat).take len1.toNat)
            ((wbs.drop off2.toNat).take len1.toNat) := by
        unfold sliceLe
        dsimp only
        rw [hlenEq]
        simp only [Nat.lt_irrefl, gt_iff_lt, ↓reduceIte, wireSlice_toList_eq h1',
          wireSlice_toList_eq h2]
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ len1.toNat ∧
          sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
            lexBytesLe ((wbs.drop (off1.toNat + i.toNat)).take (len1.toNat - i.toNat))
              ((wbs.drop (off2.toNat + i.toNat)).take (len1.toNat - i.toNat)))
        (fun (i, ()) _ => len1.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
      · exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, by
          change _ = lexBytesLe ((wbs.drop (off1.toNat + 0)).take (len1.toNat - 0))
            ((wbs.drop (off2.toNat + 0)).take (len1.toNat - 0))
          rw [Nat.add_zero, Nat.sub_zero]; exact hSliceEq⟩
      · rcases hinv with ⟨rfl, hiLe, hEq⟩
        wp_unfold
        refine ⟨fun hlt => ?_, fun hge2 => ?_⟩
        · have hiLt := bv64_ult_true hlt
          have h1i : off1.toNat + i.toNat < wbs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hiLt _) h1
          have h2i : off2.toNat + i.toNat < wbs.length :=
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hlenEq ▸ hiLt) _) h2
          have h64 : wbs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hfit (by decide))
          refine load_bytes_step wire (off1.toNat + i.toNat) h1i h64
            (by framecalc using hm) (bv64_add_ofNat_eq wire off1 i) ?_
          refine load_bytes_step wire (off2.toNat + i.toNat) h2i h64
            (by framecalc using hm) (bv64_add_ofNat_eq wire off2 i) ?_
          have haNat := bv64_zext_u8_toNat (wbs[off1.toNat + i.toNat]'h1i)
          have hbNat := bv64_zext_u8_toNat (wbs[off2.toNat + i.toNat]'h2i)
          have hstep := lexBytesLe_step (wbs := wbs) (off1 := off1.toNat) (off2 := off2.toNat)
            hiLt h1 (hlenEq ▸ h2)
          refine ⟨fun hab => ?_, fun hnab => ?_⟩
          · have hab' : (wbs[off1.toNat + i.toNat]'h1i).toNat <
                (wbs[off2.toNat + i.toNat]'h2i).toNat := by
              rw [BitVec.ult, haNat, hbNat] at hab; exact of_decide_eq_true hab
            have ht : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
                true := by rw [hEq, hstep]; simp only [hab', ↓reduceIte]
            rw [ht] at hQ; exact hQ
          · have hnab' : ¬ ((wbs[off1.toNat + i.toNat]'h1i).toNat <
                (wbs[off2.toNat + i.toNat]'h2i).toNat) := by
              rw [BitVec.ult, haNat, hbNat] at hnab; exact of_decide_eq_false hnab
            refine ⟨fun hba => ?_, fun hnba => ?_⟩
            · have hba' : (wbs[off2.toNat + i.toNat]'h2i).toNat <
                  (wbs[off1.toNat + i.toNat]'h1i).toNat := by
                rw [BitVec.ult, haNat, hbNat] at hba; exact of_decide_eq_true hba
              have hf : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
                  false := by
                rw [hEq, hstep]
                simp only [hnab', ↓reduceIte, show _ > _ from hba']
              rw [hf] at hQ; exact hQ
            · have hnba' : ¬ ((wbs[off2.toNat + i.toNat]'h2i).toNat <
                  (wbs[off1.toNat + i.toNat]'h1i).toNat) := by
                rw [BitVec.ult, haNat, hbNat] at hnba; exact of_decide_eq_false hnba
              have hi1 := bv64_add1_toNat (a := i) (Nat.lt_of_le_of_lt
                (Nat.le_trans (Nat.le_trans hiLt (Nat.le_add_left _ _)) h1)
                (Nat.lt_trans hfit (by decide)))
              refine ih (i + 1, ()) ml (by dsimp only; rw [hi1]; wnf_omega)
                ⟨rfl, by rw [hi1]; exact hiLt, ?_⟩
              rw [hEq, hstep, hi1]
              simp only [hnab', show ¬ ((wbs[off1.toNat + i.toNat]'h1i).toNat >
                (wbs[off2.toNat + i.toNat]'h2i).toNat) by wnf_omega, ↓reduceIte]
        · have hiGe := bv64_ult_false hge2
          have hiEq : i.toNat = len1.toNat := Nat.le_antisymm hiLe hiGe
          have ht : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
              true := by rw [hEq, hiEq, Nat.sub_self]; rfl
          rw [ht] at hQ; exact hQ

theorem bare_slice_eq_wp (Γ : Env) :
    ∀ xs m Q X, sliceEqSpec xs m Q X → Func.wp Γ bare_slice_eq_body xs m Q X := by
  rintro ⟨wire, off1, len1, off2, len2, ⟨⟩⟩ mem Q X ⟨wbs, R, hm, hfit, h1, h2, hQ⟩
  unfold Func.wp bare_slice_eq_body
  wp_unfold
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hne' : len1.toNat ≠ len2.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    have hf : (wireSlice (toBA wbs) (off1.toNat, len1.toNat) ==
        wireSlice (toBA wbs) (off2.toNat, len2.toNat)) = false := by
      apply beq_false_of_ne
      intro hws
      exact hne' ((wireSlice_eq_iff_forall h1 h2).mp hws).1
    rw [hf] at hQ; exact hQ
  · subst heq
    refine wp_loop_inv (ts := [i64])
      (fun (i, ()) ml =>
        ml = mem ∧ ∃ hiLe : i.toNat ≤ len1.toNat,
        ∀ j, (hj : j < i.toNat) →
          wbs[off1.toNat + j]'(nat_add_lt_of_lt_add_le (Nat.lt_of_lt_of_le hj hiLe) h1) =
          wbs[off2.toNat + j]'(nat_add_lt_of_lt_add_le (Nat.lt_of_lt_of_le hj hiLe) h2))
      (fun (i, ()) _ => len1.toNat - i.toNat)
      (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
    · exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
    · rcases hinv with ⟨rfl, hiLe, hpref⟩
      wp_unfold
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hiLt := bv64_ult_true hlt
        have h1i : off1.toNat + i.toNat < wbs.length := nat_add_lt_of_lt_add_le hiLt h1
        have h2i : off2.toNat + i.toNat < wbs.length := nat_add_lt_of_lt_add_le hiLt h2
        have h64 : wbs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hfit (by decide))
        refine load_bytes_step wire (off1.toNat + i.toNat) h1i h64
          (by framecalc using hm) (bv64_add_ofNat_eq wire off1 i) ?_
        refine load_bytes_step wire (off2.toNat + i.toNat) h2i h64
          (by framecalc using hm) (bv64_add_ofNat_eq wire off2 i) ?_
        refine ⟨fun hne => ?_, fun heq => ?_⟩
        · have hbne : wbs[off1.toNat + i.toNat]'h1i ≠ wbs[off2.toNat + i.toNat]'h2i :=
            fun h => hne (by rw [h])
          have hf : (wireSlice (toBA wbs) (off1.toNat, len1.toNat) ==
              wireSlice (toBA wbs) (off2.toNat, len1.toNat)) = false := by
            apply beq_false_of_ne
            intro hws
            exact hbne (((wireSlice_eq_iff_forall h1 h2).mp hws).2 i.toNat hiLt)
          rw [hf] at hQ; exact hQ
        · have hbeq : wbs[off1.toNat + i.toNat]'h1i = wbs[off2.toNat + i.toNat]'h2i := by
            apply UInt8.toNat.inj
            have htn := congrArg BitVec.toNat heq
            rw [bv32_zext_u8_toNat, bv32_zext_u8_toNat] at htn
            exact htn
          have hi1 := bv64_add1_toNat (a := i) (Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.le_trans hiLt (Nat.le_add_left _ _)) h1)
            (Nat.lt_trans hfit (by decide)))
          refine ih (i + 1, ()) ml
            (by dsimp only; rw [hi1]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _))
            ⟨rfl, by rw [hi1]; exact hiLt, fun j hj => ?_⟩
          rw [hi1] at hj
          by_cases hji : j < i.toNat
          · exact hpref j hji
          · have hje : j = i.toNat := Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.le_of_not_lt hji)
            subst hje; exact hbeq
      · have hiGe := bv64_ult_false hge
        have hiEq : i.toNat = len1.toNat := Nat.le_antisymm hiLe hiGe
        have ht : (wireSlice (toBA wbs) (off1.toNat, len1.toNat) ==
            wireSlice (toBA wbs) (off2.toNat, len1.toNat)) = true := by
          apply beq_iff_eq.mpr
          exact (wireSlice_eq_iff_forall h1 h2).mpr ⟨rfl, fun j hj => hpref j (hiEq ▸ hj)⟩
        rw [ht] at hQ; exact hQ

/-! ## 4. WP Proof for `bare_copy_pairs` (`<= std3`) -/

private theorem bv64_mul8_double (x : BitVec 64) :
    (x + x) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat)) := by
  have hx := bv64_ofNat_toNat x
  conv => lhs; rw [← hx, ← BitVec.ofNat_add,
    show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul]
  congr 1; rw [Nat.mul_comm, Nat.two_mul]

private theorem bv64_mul8_double_add (x : BitVec 64) (k : Nat) :
    (x + x + BitVec.ofNat 64 k) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + k)) := by
  have hx := bv64_ofNat_toNat x
  conv => lhs; rw [← hx, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul]
  congr 1; rw [Nat.mul_comm, Nat.two_mul]

private theorem bv64_mul8_double_add1 (x : BitVec 64) :
    (x + x + 1) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 1)) :=
  bv64_mul8_double_add x 1

private theorem bv64_mul8_double_add2 (x : BitVec 64) :
    (x + x + 2) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 2)) :=
  bv64_mul8_double_add x 2

private theorem bv64_mul8_double_add3 (x : BitVec 64) :
    (x + x + 3) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 3)) :=
  bv64_mul8_double_add x 3

private theorem two_mul_add1_lt {x cap len : Nat} (hx : x < cap) (hlen : len = 2 * cap) :
    2 * x < len ∧ 2 * x + 1 < len := by
  have h1 : 2 * x + 1 < len := by
    rw [hlen]
    have hmul : 2 * (x + 1) ≤ 2 * cap := Nat.mul_le_mul_left 2 hx
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hmul
  exact ⟨Nat.lt_trans (Nat.lt_succ_self _) h1, h1⟩

private theorem copy_pairs_step_bounds {srcI s rem srcEnd dstI d cap ssl dsl : Nat}
    (hsi : srcI ≤ s) (hsrem : s + rem = srcEnd) (hend : srcEnd ≤ cap)
    (hdst : dstI + (srcEnd - srcI) ≤ cap) (hcap : cap < 2 ^ 30)
    (hdEq : d = dstI + (s - srcI)) (hremPos : 0 < rem)
    (hss : ssl = 2 * cap) (hds' : dsl = 2 * cap) :
    2 * s < ssl ∧ 2 * s + 1 < ssl ∧ 2 * d < dsl ∧ 2 * d + 1 < dsl ∧
    s + 1 < 2 ^ 64 ∧ d + 1 < 2 ^ 64 ∧
    srcI ≤ s + 1 ∧ (s + 1) + (rem - 1) = srcEnd ∧
    d + 1 = dstI + (s + 1 - srcI) ∧ s + 1 - srcI = (s - srcI) + 1 ∧
    dstI + (s - srcI) = d ∧ srcI + (s - srcI) = s ∧ rem - 1 < rem := by
  have hsEnd : s < srcEnd := hsrem ▸ Nat.lt_add_of_pos_right hremPos
  have hscap : s < cap := Nat.lt_of_lt_of_le hsEnd hend
  have hdcap : d < cap := by
    rw [hdEq]; exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.sub_lt_sub_right hsi hsEnd) dstI) hdst
  have h2s : 2 * s + 1 < ssl := by
    rw [hss]
    have hmul : 2 * (s + 1) ≤ 2 * cap := Nat.mul_le_mul_left 2 hscap
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hmul
  have h2d : 2 * d + 1 < dsl := by
    rw [hds']
    have hmul : 2 * (d + 1) ≤ 2 * cap := Nat.mul_le_mul_left 2 hdcap
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) hmul
  have hs64 : s + 1 < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hscap hcap) (by decide)
  have hd64 : d + 1 < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hdcap hcap) (by decide)
  have hs1sub : s + 1 - srcI = (s - srcI) + 1 := Nat.sub_add_comm hsi
  have hsr : (s + 1) + (rem - 1) = srcEnd := by
    rw [Nat.add_assoc, Nat.add_comm 1 (rem - 1), Nat.sub_add_cancel hremPos, hsrem]
  refine ⟨Nat.lt_trans (Nat.lt_succ_self _) h2s, h2s, Nat.lt_trans (Nat.lt_succ_self _) h2d, h2d,
    hs64, hd64, Nat.le_succ_of_le hsi, hsr, ?_, hs1sub, hdEq.symm, Nat.add_sub_of_le hsi,
    Nat.sub_lt hremPos (Nat.zero_lt_one)⟩
  rw [hdEq, hs1sub, Nat.add_assoc]

theorem bare_copy_pairs_wp (Γ : Env) :
    ∀ xs m Q X, copyPairsSpec xs m Q X → Func.wp Γ bare_copy_pairs_body xs m Q X := by
  rintro ⟨src, dst, srcI, srcEnd, dstI, ⟨⟩⟩ mem Q X
    ⟨ss, ds, cap, R, hm, hss, hds, hle, hend, hdst, hcap, hQ⟩
  unfold Func.wp bare_copy_pairs_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (s, d, rem, ()) ml =>
      ∃ ds',
        (array64 src ss ⋆ array64 dst ds' ⋆ R) ml ∧
        ds'.length = ds.length ∧
        srcI.toNat ≤ s.toNat ∧ s.toNat + rem.toNat = srcEnd.toNat ∧
        d.toNat = dstI.toNat + (s.toNat - srcI.toNat) ∧
        pairsSlice ds' 0 dstI.toNat = pairsSlice ds 0 dstI.toNat ∧
        pairsSlice ds' dstI.toNat (s.toNat - srcI.toNat) =
          pairsSlice ss srcI.toNat (s.toNat - srcI.toNat))
    (fun (_, _, rem, ()) _ => rem.toNat)
    (fun J hJ => ?_) (fun J (s, d, rem, ()) ml hinv ih => ?_)
  · have hrem := bv64_sub_toNat_of_le hle
    exact hJ (srcI, dstI, srcEnd - srcI, ()) mem
      ⟨ds, by framecalc using hm, rfl, Nat.le_refl _,
       by rw [hrem, Nat.add_sub_of_le hle],
       by rw [Nat.sub_self, Nat.add_zero], rfl,
       by simp only [Nat.sub_self, pairsSlice_zero]⟩
  · rcases hinv with ⟨ds', hml, hds'Len, hsi, hsrem, hdEq, hpref, hcop⟩
    wp_unfold
    refine ⟨fun hgt => ?_, fun hle0 => ?_⟩
    · have hremPos := bv64_ult_true hgt
      obtain ⟨hs2, hs21, hd2, hd21, hs64, hd64, hsi1, hsrem1, hd1Eq, hs1sub, hdsd, hsis,
          hrDec⟩ := copy_pairs_step_bounds hsi hsrem hend hdst hcap hdEq hremPos hss
            (hds'Len.trans hds)
      have hmlD : (array64 dst ds' ⋆ (array64 src ss ⋆ R)) ml := by framecalc using hml
      have haddrD0 : dst + (d + d) * 8 = dst + BitVec.ofNat 64 (8 * (2 * d.toNat)) := by
        rw [bv64_mul8_double]
      have haddrD1 : dst + (d + d + 1) * 8 = dst + BitVec.ofNat 64 (8 * (2 * d.toNat + 1)) := by
        rw [bv64_mul8_double_add1]
      refine load_array64_step src (2 * s.toNat) hs2 (by framecalc using hml)
        (by rw [bv64_mul8_double]) ?_
      obtain ⟨hok0, hml1⟩ := store_array64 (ss[2 * s.toNat]'hs2) hd2 hmlD
      rw [← haddrD0] at hok0 hml1
      refine ⟨hok0, ?_⟩
      have hml1S : (array64 src ss ⋆
            (array64 dst (ds'.set (2 * d.toNat) (ss[2 * s.toNat]'hs2)) ⋆ R))
          (storeMem ml i64 (dst + (d + d) * 8) (ss[2 * s.toNat]'hs2)) := by framecalc using hml1
      refine load_array64_step src (2 * s.toNat + 1) hs21 hml1S
        (by rw [bv64_mul8_double_add1]) ?_
      obtain ⟨hok1, hml2⟩ := store_array64 (ss[2 * s.toNat + 1]'hs21)
        (by rw [List.length_set]; exact hd21) hml1
      rw [← haddrD1] at hok1 hml2
      refine ⟨hok1, ?_⟩
      let ml2 := storeMem (storeMem ml i64 (dst + (d + d) * 8) (ss[2 * s.toNat]'hs2))
        i64 (dst + (d + d + 1) * 8) (ss[2 * s.toNat + 1]'hs21)
      have hs1 := bv64_add1_toNat hs64
      have hd1 := bv64_add1_toNat hd64
      have hr1 := bv64_sub1_toNat hremPos
      let ds'' := (ds'.set (2 * d.toNat) (ss[2 * s.toNat]'hs2)).set
        (2 * d.toNat + 1) (ss[2 * s.toNat + 1]'hs21)
      have hds''Len : ds''.length = ds.length := by
        simp only [ds'', List.length_set, hds'Len]
      refine ih (s + 1, d + 1, rem - 1, ()) ml2 (by dsimp only; rw [hr1]; exact hrDec)
        ⟨ds'', by dsimp only [ml2]; framecalc using hml2, hds''Len, hs1 ▸ hsi1,
         hs1 ▸ hr1 ▸ hsrem1, hd1 ▸ hs1 ▸ hd1Eq, ?_, ?_⟩
      · rw [← hpref]
        apply pairsSlice_ext
        intro k hk
        exact pairAt_set_two_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_add _ ▸ hk)
          (hdEq ▸ Nat.le_add_right _ _)))
      · rw [hs1, hs1sub, pairsSlice_succ, pairsSlice_succ]
        congr 1
        · rw [← hcop]
          apply pairsSlice_ext
          intro k hk
          exact pairAt_set_two_ne (Nat.ne_of_lt (hdEq ▸ Nat.add_lt_add_left hk _))
        · congr 1
          rw [hdsd, hsis, pairAt_set_two_eq hd21, pairAt_eq_getElem ss hs2 hs21]
    · have hremGe := bv64_ult_false hle0
      have hrem0 : rem.toNat = 0 := Nat.le_antisymm hremGe (Nat.zero_le _)
      have hsEnd : s.toNat = srcEnd.toNat := by rw [← hsrem, hrem0, Nat.add_zero]
      have hdRes : d = dstI + (srcEnd - srcI) := by
        apply BitVec.eq_of_toNat_eq
        have hsub := bv64_sub_toNat_of_le hle
        rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hdst
          (Nat.lt_trans hcap (by decide)))]
        rw [hdEq, hsEnd]
      rw [hsEnd] at hcop
      rw [hdRes]
      exact hQ ds' ml hds'Len hpref hcop (by framecalc using hml)

/-! ## 5. WP Proof for `bare_merge_run` (`<= std3`) -/

private theorem pairwise_pairsSlice_lt_next {wbs : List UInt8} {ss : List (BitVec 64)}
    {base idx hi : Nat} (hbase : base ≤ idx) (hidx : idx < hi)
    (hpw : (pairsSlice ss base (hi - base)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true)) :
    ∀ y ∈ pairsSlice ss (idx + 1) (hi - (idx + 1)),
      sliceLe (toBA wbs) (pairAt ss idx) y = true := by
  intro y hy
  rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
  have hI : idx - base < (pairsSlice ss base (hi - base)).length := by
    rw [pairsSlice_length]; wnf_omega
  have hY : idx + 1 + k - base < (pairsSlice ss base (hi - base)).length := by
    rw [pairsSlice_length]; wnf_omega
  have hlt := List.pairwise_iff_getElem.mp hpw (idx - base) (idx + 1 + k - base) hI hY
    (by wnf_omega)
  simpa only [pairsSlice_getElem, show base + (idx - base) = idx by wnf_omega,
    show base + (idx + 1 + k - base) = idx + 1 + k by wnf_omega] using hlt

private theorem pairwise_pairsSlice_trans_le {wbs : List UInt8} {ss : List (BitVec 64)}
    {lo base idx hi : Nat} (hlo : lo ≤ base) (hbase : base ≤ idx) (hidx : idx < hi)
    (hbd : PairsInBounds wbs.length (pairsSlice ss lo (hi - lo)))
    (hpw : (pairsSlice ss base (hi - base)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    {x : Nat × Nat} (hxMem : x ∈ pairsSlice ss lo (hi - lo))
    (hcmp : sliceLe (toBA wbs) x (pairAt ss idx) = true) :
    ∀ y ∈ pairsSlice ss idx (hi - idx), sliceLe (toBA wbs) x y = true := by
  intro y hy
  rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
  cases k with
  | zero => simpa only [Nat.add_zero] using hcmp
  | succ k' =>
    have hIdx : idx - base < (pairsSlice ss base (hi - base)).length := by
      rw [pairsSlice_length]; wnf_omega
    have hyIdx : idx + (k' + 1) - base < (pairsSlice ss base (hi - base)).length := by
      rw [pairsSlice_length]; wnf_omega
    have hxy := List.pairwise_iff_getElem.mp hpw (idx - base) (idx + (k' + 1) - base)
      hIdx hyIdx (by wnf_omega)
    simp only [pairsSlice_getElem, show base + (idx - base) = idx by wnf_omega,
      show base + (idx + (k' + 1) - base) = idx + (k' + 1) by wnf_omega] at hxy
    have hbdX := hbd x hxMem
    have hbdI := hbd (pairAt ss idx)
      (mem_pairsSlice_iff.mpr ⟨idx - lo, by wnf_omega, by congr 1; wnf_omega⟩)
    have hbdY := hbd (pairAt ss (idx + (k' + 1)))
      (mem_pairsSlice_iff.mpr ⟨idx + (k' + 1) - lo, by wnf_omega, by congr 1; wnf_omega⟩)
    exact sliceLe_trans (wire := toBA wbs) hbdX hbdI hbdY hcmp hxy

private theorem pairwise_pairsSlice_tail {wbs : List UInt8} {ss : List (BitVec 64)}
    {lo p hi : Nat} (hlp : lo ≤ p) (hph : p ≤ hi)
    (hpw : (pairsSlice ss lo (hi - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true)) :
    (pairsSlice ss p (hi - p)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true) := by
  rw [show hi - lo = (p - lo) + (hi - p) by wnf_omega, pairsSlice_append,
    show lo + (p - lo) = p by wnf_omega, List.pairwise_append] at hpw
  exact hpw.2.1

private theorem merge_step_left {wbs : List UInt8} {ss ds' : List (BitVec 64)}
    {lo mid hi p q o : Nat}
    (hlo : lo ≤ p) (hp : p < mid) (hmid : mid ≤ q) (hq : q < hi)
    (ho : o = lo + (p - lo) + (q - mid))
    (hbd : PairsInBounds wbs.length (pairsSlice ss lo (hi - lo)))
    (hpw1 : (pairsSlice ss lo (mid - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hpw2 : (pairsSlice ss mid (hi - mid)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hperm : List.Perm (pairsSlice ds' lo (o - lo))
      (pairsSlice ss lo (p - lo) ++ pairsSlice ss mid (q - mid)))
    (hpwO : (pairsSlice ds' lo (o - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hleP : ∀ x ∈ pairsSlice ds' lo (o - lo), ∀ y ∈ pairsSlice ss p (mid - p),
      sliceLe (toBA wbs) x y = true)
    (hleQ : ∀ x ∈ pairsSlice ds' lo (o - lo), ∀ y ∈ pairsSlice ss q (hi - q),
      sliceLe (toBA wbs) x y = true)
    (hcmp : sliceLe (toBA wbs) (pairAt ss p) (pairAt ss q) = true)
    {ds'' : List (BitVec 64)}
    (hprefO : pairsSlice ds'' lo (o - lo) = pairsSlice ds' lo (o - lo))
    (hsetO : pairAt ds'' o = pairAt ss p) :
    List.Perm (pairsSlice ds'' lo (o + 1 - lo))
      (pairsSlice ss lo (p + 1 - lo) ++ pairsSlice ss mid (q - mid)) ∧
    (pairsSlice ds'' lo (o + 1 - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true) ∧
    (∀ x ∈ pairsSlice ds'' lo (o + 1 - lo), ∀ y ∈ pairsSlice ss (p + 1) (mid - (p + 1)),
      sliceLe (toBA wbs) x y = true) ∧
    (∀ x ∈ pairsSlice ds'' lo (o + 1 - lo), ∀ y ∈ pairsSlice ss q (hi - q),
      sliceLe (toBA wbs) x y = true) := by
  have hOeq : pairsSlice ds'' lo (o + 1 - lo) = pairsSlice ds' lo (o - lo) ++ [pairAt ss p] := by
    rw [show o + 1 - lo = (o - lo) + 1 by wnf_omega, pairsSlice_succ, hprefO,
      show lo + (o - lo) = o by wnf_omega, hsetO]
  have hPeq : pairsSlice ss lo (p + 1 - lo) = pairsSlice ss lo (p - lo) ++ [pairAt ss p] := by
    rw [show p + 1 - lo = (p - lo) + 1 by wnf_omega, pairsSlice_succ,
      show lo + (p - lo) = p by wnf_omega]
  have hpMem : pairAt ss p ∈ pairsSlice ss p (mid - p) :=
    mem_pairsSlice_iff.mpr ⟨0, by wnf_omega, by simp only [Nat.add_zero]⟩
  have hpLeNext := pairwise_pairsSlice_lt_next hlo hp hpw1
  have hpAllMem : pairAt ss p ∈ pairsSlice ss lo (hi - lo) :=
    mem_pairsSlice_iff.mpr ⟨p - lo, by wnf_omega, by congr 1; wnf_omega⟩
  have hqLeRest := pairwise_pairsSlice_trans_le (by wnf_omega) hmid hq hbd hpw2 hpAllMem hcmp
  rw [hOeq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPeq, List.append_assoc]
    have h1 := hperm.append_right [pairAt ss p]
    have h2 : List.Perm ((pairsSlice ss lo (p - lo) ++ pairsSlice ss mid (q - mid)) ++
        [pairAt ss p])
        (pairsSlice ss lo (p - lo) ++ ([pairAt ss p] ++ pairsSlice ss mid (q - mid))) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    exact h1.trans h2
  · rw [List.pairwise_append]
    exact ⟨hpwO, List.pairwise_singleton _ _, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact hleP x hx _ hpMem⟩
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hleP x hx1 y (by
        rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
        exact mem_pairsSlice_iff.mpr ⟨k + 1, by wnf_omega, by congr 1; wnf_omega⟩)
    · simp only [List.mem_singleton] at hx2; subst hx2; exact hpLeNext y hy
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hleQ x hx1 y hy
    · simp only [List.mem_singleton] at hx2; subst hx2; exact hqLeRest y hy

private theorem merge_step_right {wbs : List UInt8} {ss ds' : List (BitVec 64)}
    {lo mid hi p q o : Nat}
    (hlo : lo ≤ p) (hp : p < mid) (hmid : mid ≤ q) (hq : q < hi)
    (ho : o = lo + (p - lo) + (q - mid))
    (hbd : PairsInBounds wbs.length (pairsSlice ss lo (hi - lo)))
    (hpw1 : (pairsSlice ss lo (mid - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hpw2 : (pairsSlice ss mid (hi - mid)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hperm : List.Perm (pairsSlice ds' lo (o - lo))
      (pairsSlice ss lo (p - lo) ++ pairsSlice ss mid (q - mid)))
    (hpwO : (pairsSlice ds' lo (o - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hleP : ∀ x ∈ pairsSlice ds' lo (o - lo), ∀ y ∈ pairsSlice ss p (mid - p),
      sliceLe (toBA wbs) x y = true)
    (hleQ : ∀ x ∈ pairsSlice ds' lo (o - lo), ∀ y ∈ pairsSlice ss q (hi - q),
      sliceLe (toBA wbs) x y = true)
    (hcmp : sliceLe (toBA wbs) (pairAt ss p) (pairAt ss q) = false)
    {ds'' : List (BitVec 64)}
    (hprefO : pairsSlice ds'' lo (o - lo) = pairsSlice ds' lo (o - lo))
    (hsetO : pairAt ds'' o = pairAt ss q) :
    List.Perm (pairsSlice ds'' lo (o + 1 - lo))
      (pairsSlice ss lo (p - lo) ++ pairsSlice ss mid (q + 1 - mid)) ∧
    (pairsSlice ds'' lo (o + 1 - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true) ∧
    (∀ x ∈ pairsSlice ds'' lo (o + 1 - lo), ∀ y ∈ pairsSlice ss p (mid - p),
      sliceLe (toBA wbs) x y = true) ∧
    (∀ x ∈ pairsSlice ds'' lo (o + 1 - lo), ∀ y ∈ pairsSlice ss (q + 1) (hi - (q + 1)),
      sliceLe (toBA wbs) x y = true) := by
  have hbdP := hbd (pairAt ss p)
    (mem_pairsSlice_iff.mpr ⟨p - lo, by wnf_omega, by congr 1; wnf_omega⟩)
  have hqAllMem : pairAt ss q ∈ pairsSlice ss lo (hi - lo) :=
    mem_pairsSlice_iff.mpr ⟨q - lo, by wnf_omega, by congr 1; wnf_omega⟩
  have hbdQ := hbd (pairAt ss q) hqAllMem
  have hqp : sliceLe (toBA wbs) (pairAt ss q) (pairAt ss p) = true := by
    rcases sliceLe_total (wire := toBA wbs) hbdP hbdQ with h | h
    · rw [h] at hcmp; cases hcmp
    · exact h
  have hOeq : pairsSlice ds'' lo (o + 1 - lo) = pairsSlice ds' lo (o - lo) ++ [pairAt ss q] := by
    rw [show o + 1 - lo = (o - lo) + 1 by wnf_omega, pairsSlice_succ, hprefO,
      show lo + (o - lo) = o by wnf_omega, hsetO]
  have hQeq : pairsSlice ss mid (q + 1 - mid) = pairsSlice ss mid (q - mid) ++ [pairAt ss q] := by
    rw [show q + 1 - mid = (q - mid) + 1 by wnf_omega, pairsSlice_succ,
      show mid + (q - mid) = q by wnf_omega]
  have hqMem : pairAt ss q ∈ pairsSlice ss q (hi - q) :=
    mem_pairsSlice_iff.mpr ⟨0, by wnf_omega, by simp only [Nat.add_zero]⟩
  have hqLeNext := pairwise_pairsSlice_lt_next hmid hq hpw2
  have hqLeP : ∀ y ∈ pairsSlice ss p (mid - p), sliceLe (toBA wbs) (pairAt ss q) y = true := by
    intro y hy
    rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
    cases k with
    | zero => simpa only [Nat.add_zero] using hqp
    | succ k' =>
      have hpIdx : p - lo < (pairsSlice ss lo (mid - lo)).length := by
        rw [pairsSlice_length]; wnf_omega
      have hyIdx : p + (k' + 1) - lo < (pairsSlice ss lo (mid - lo)).length := by
        rw [pairsSlice_length]; wnf_omega
      have hpy := List.pairwise_iff_getElem.mp hpw1 (p - lo) (p + (k' + 1) - lo)
        hpIdx hyIdx (by wnf_omega)
      simp only [pairsSlice_getElem, show lo + (p - lo) = p by wnf_omega,
        show lo + (p + (k' + 1) - lo) = p + (k' + 1) by wnf_omega] at hpy
      have hbdY := hbd (pairAt ss (p + (k' + 1)))
        (mem_pairsSlice_iff.mpr ⟨p + (k' + 1) - lo, by wnf_omega, by congr 1; wnf_omega⟩)
      exact sliceLe_trans (wire := toBA wbs) hbdQ hbdP hbdY hqp hpy
  rw [hOeq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQeq, ← List.append_assoc]
    exact hperm.append_right [pairAt ss q]
  · rw [List.pairwise_append]
    exact ⟨hpwO, List.pairwise_singleton _ _, fun x hx y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact hleQ x hx _ hqMem⟩
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hleP x hx1 y hy
    · simp only [List.mem_singleton] at hx2; subst hx2; exact hqLeP y hy
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hleQ x hx1 y (by
        rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
        exact mem_pairsSlice_iff.mpr ⟨k + 1, by wnf_omega, by congr 1; wnf_omega⟩)
    · simp only [List.mem_singleton] at hx2; subst hx2; exact hqLeNext y hy

private theorem merge_finish {wbs : List UInt8} {ss ds' ds1 ds2 : List (BitVec 64)}
    {lo mid hi p q o o1 : Nat}
    (hlo : lo ≤ p) (hp : p ≤ mid) (hmid : mid ≤ q) (hq : q ≤ hi)
    (hdone : p = mid ∨ q = hi)
    (ho : o = lo + (p - lo) + (q - mid)) (ho1 : o1 = o + (mid - p))
    (hpw1 : (pairsSlice ss lo (mid - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hpw2 : (pairsSlice ss mid (hi - mid)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hperm : List.Perm (pairsSlice ds' lo (o - lo))
      (pairsSlice ss lo (p - lo) ++ pairsSlice ss mid (q - mid)))
    (hpwO : (pairsSlice ds' lo (o - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true))
    (hleP : ∀ x ∈ pairsSlice ds' lo (o - lo), ∀ y ∈ pairsSlice ss p (mid - p),
      sliceLe (toBA wbs) x y = true)
    (hleQ : ∀ x ∈ pairsSlice ds' lo (o - lo), ∀ y ∈ pairsSlice ss q (hi - q),
      sliceLe (toBA wbs) x y = true)
    (hpref1 : pairsSlice ds1 0 o = pairsSlice ds' 0 o)
    (hcop1 : pairsSlice ds1 o (mid - p) = pairsSlice ss p (mid - p))
    (hpref2 : pairsSlice ds2 0 o1 = pairsSlice ds1 0 o1)
    (hcop2 : pairsSlice ds2 o1 (hi - q) = pairsSlice ss q (hi - q)) :
    pairsSlice ds2 0 lo = pairsSlice ds' 0 lo ∧
    List.Perm (pairsSlice ds2 lo (hi - lo)) (pairsSlice ss lo (hi - lo)) ∧
    (pairsSlice ds2 lo (hi - lo)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true) := by
  have hpreLo : pairsSlice ds2 0 lo = pairsSlice ds' 0 lo := by
    have h1 := pairsSlice_subrange_eq hpref2 (lo2 := 0) (len2 := lo) (Nat.zero_le _) (by wnf_omega)
    have h2 := pairsSlice_subrange_eq hpref1 (lo2 := 0) (len2 := lo) (Nat.zero_le _) (by wnf_omega)
    exact h1.trans h2
  have hseg0 : pairsSlice ds2 lo (o - lo) = pairsSlice ds' lo (o - lo) := by
    have h1 := pairsSlice_subrange_eq hpref2 (lo2 := lo) (len2 := o - lo)
      (Nat.zero_le _) (by wnf_omega)
    have h2 := pairsSlice_subrange_eq hpref1 (lo2 := lo) (len2 := o - lo)
      (Nat.zero_le _) (by wnf_omega)
    exact h1.trans h2
  have hseg1 : pairsSlice ds2 o (mid - p) = pairsSlice ss p (mid - p) := by
    have h1 := pairsSlice_subrange_eq hpref2 (lo2 := o) (len2 := mid - p)
      (Nat.zero_le _) (by wnf_omega)
    exact h1.trans hcop1
  have hsplit : pairsSlice ds2 lo (hi - lo) =
      (pairsSlice ds' lo (o - lo) ++ pairsSlice ss p (mid - p)) ++ pairsSlice ss q (hi - q) := by
    rw [show hi - lo = ((o - lo) + (mid - p)) + (hi - q) by wnf_omega,
        pairsSlice_append, pairsSlice_append,
        show lo + (o - lo) = o by wnf_omega,
        show lo + ((o - lo) + (mid - p)) = o1 by wnf_omega,
        hseg0, hseg1, hcop2]
  have hssSplit : pairsSlice ss lo (hi - lo) =
      (pairsSlice ss lo (p - lo) ++ pairsSlice ss p (mid - p)) ++
      (pairsSlice ss mid (q - mid) ++ pairsSlice ss q (hi - q)) := by
    rw [show hi - lo = (mid - lo) + (hi - mid) by wnf_omega, pairsSlice_append,
        show lo + (mid - lo) = mid by wnf_omega,
        show mid - lo = (p - lo) + (mid - p) by wnf_omega, pairsSlice_append,
        show lo + (p - lo) = p by wnf_omega,
        show hi - mid = (q - mid) + (hi - q) by wnf_omega, pairsSlice_append,
        show mid + (q - mid) = q by wnf_omega]
  have hpwP := pairwise_pairsSlice_tail hlo hp hpw1
  have hpwQ := pairwise_pairsSlice_tail hmid hq hpw2
  refine ⟨hpreLo, ?_, ?_⟩
  · rw [hsplit, hssSplit]
    have ha : List.Perm ((pairsSlice ds' lo (o - lo) ++ pairsSlice ss p (mid - p)) ++
        pairsSlice ss q (hi - q))
        (((pairsSlice ss lo (p - lo) ++ pairsSlice ss mid (q - mid)) ++
          pairsSlice ss p (mid - p)) ++ pairsSlice ss q (hi - q)) :=
      (hperm.append_right _).append_right _
    refine ha.trans ?_
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  · rw [hsplit]
    rcases hdone with rfl | rfl
    · simp only [Nat.sub_self, pairsSlice_zero, List.append_nil, List.pairwise_append]
      exact ⟨hpwO, hpwQ, hleQ⟩
    · simp only [Nat.sub_self, pairsSlice_zero, List.append_nil, List.pairwise_append]
      exact ⟨hpwO, hpwP, hleP⟩

private theorem merge_run_write_pair {wire src dst : Val i64} {wbs : List UInt8}
    {ss ds ds' : List (BitVec 64)} {R : Mem 64 → Prop} {ml : Mem 64}
    {lo : Nat} {o : Val i64} (v0 v1 : BitVec 64) {Q : Prop}
    (hml : (bytes wire wbs ⋆ array64 src ss ⋆ array64 dst ds' ⋆ R) ml)
    (hds'Len : ds'.length = ds.length) (hloO : lo ≤ o.toNat) (ho21 : 2 * o.toNat + 1 < ds'.length)
    (hpreLo : pairsSlice ds' 0 lo = pairsSlice ds 0 lo)
    (hk : ∀ ds'' : List (BitVec 64),
      let ml2 := storeMem (storeMem ml i64 (dst + (o + o) * 8) v0) i64 (dst + (o + o + 1) * 8) v1
      (bytes wire wbs ⋆ array64 src ss ⋆ array64 dst ds'' ⋆ R) ml2 →
      ds''.length = ds.length →
      pairsSlice ds'' 0 lo = pairsSlice ds 0 lo →
      pairsSlice ds'' lo (o.toNat - lo) = pairsSlice ds' lo (o.toNat - lo) →
      pairAt ds'' o.toNat = (v0.toNat, v1.toNat) → Q) :
    storeOk ml i64 (dst + (o + o) * 8) ∧
    (let ml1 := storeMem ml i64 (dst + (o + o) * 8) v0
     storeOk ml1 i64 (dst + (o + o + 1) * 8) ∧ Q) := by
  have hmlD : (array64 dst ds' ⋆ (bytes wire wbs ⋆ array64 src ss ⋆ R)) ml := by framecalc using hml
  have haddrO0 : dst + (o + o) * 8 = dst + BitVec.ofNat 64 (8 * (2 * o.toNat)) := by
    rw [bv64_mul8_double]
  have haddrO1 : dst + (o + o + 1) * 8 = dst + BitVec.ofNat 64 (8 * (2 * o.toNat + 1)) := by
    rw [bv64_mul8_double_add1]
  obtain ⟨hok0, hml1⟩ := store_array64 v0 (Nat.lt_of_succ_lt ho21) hmlD
  rw [← haddrO0] at hok0 hml1
  obtain ⟨hok1, hml2⟩ := store_array64 v1 (by rw [List.length_set]; exact ho21) hml1
  rw [← haddrO1] at hok1 hml2
  refine ⟨hok0, hok1, ?_⟩
  let ds'' := (ds'.set (2 * o.toNat) v0).set (2 * o.toNat + 1) v1
  have hds''Len : ds''.length = ds.length := by simp only [ds'', List.length_set, hds'Len]
  have hpreLo' : pairsSlice ds'' 0 lo = pairsSlice ds 0 lo := by
    rw [← hpreLo]; apply pairsSlice_ext; intro k hk0
    exact pairAt_set_two_ne (by wnf_omega)
  have hpreO' : pairsSlice ds'' lo (o.toNat - lo) = pairsSlice ds' lo (o.toNat - lo) := by
    apply pairsSlice_ext; intro k hk0
    exact pairAt_set_two_ne (by wnf_omega)
  have hsetO' : pairAt ds'' o.toNat = (v0.toNat, v1.toNat) := pairAt_set_two_eq ho21
  exact hk ds'' (by framecalc using hml2) hds''Len hpreLo' hpreO' hsetO'

private theorem merge_run_exit_bounds {lo p mid q hi o cap : Nat}
    (hloP : lo ≤ p) (hpMid : p ≤ mid) (hmidQ : mid ≤ q) (hqHi : q ≤ hi)
    (hhi : hi ≤ cap) (hcap : cap < 2 ^ 30) (hoEq : o = lo + (p - lo) + (q - mid)) :
    o + (mid - p) ≤ cap ∧ o + (mid - p) < 2 ^ 64 ∧
    o + (mid - p) + (hi - q) ≤ cap := by
  have hom : o + (mid - p) = q := by
    rw [hoEq, Nat.add_sub_of_le hloP, Nat.add_right_comm p (q - mid) (mid - p),
      Nat.add_sub_of_le hpMid, Nat.add_sub_of_le hmidQ]
  have h1 : o + (mid - p) + (hi - q) = hi := by rw [hom, Nat.add_sub_of_le hqHi]
  have h2 : o + (mid - p) ≤ cap := by rw [hom]; exact Nat.le_trans hqHi hhi
  exact ⟨h2, Nat.lt_trans (Nat.lt_of_le_of_lt h2 hcap) (by decide), by rw [h1]; exact hhi⟩

private theorem merge_run_step_bounds {lo p mid q hi o cap ssl dsl : Nat}
    (hloP : lo ≤ p) (hpLt : p < mid) (hmidQ : mid ≤ q) (hqLt : q < hi)
    (hhi : hi ≤ cap) (hcap : cap < 2 ^ 30) (hoEq : o = lo + (p - lo) + (q - mid))
    (hss : ssl = 2 * cap) (hdsl : dsl = 2 * cap) :
    2 * p < ssl ∧ 2 * p + 1 < ssl ∧ 2 * q < ssl ∧ 2 * q + 1 < ssl ∧ 2 * o + 1 < dsl ∧
    p - lo < hi - lo ∧ lo + (p - lo) = p ∧ q - lo < hi - lo ∧ lo + (q - lo) = q ∧
    lo ≤ o ∧ o + 1 < 2 ^ 64 ∧ p + 1 < 2 ^ 64 ∧ q + 1 < 2 ^ 64 ∧
    o + 1 = lo + (p + 1 - lo) + (q - mid) ∧ o + 1 = lo + (p - lo) + (q + 1 - mid) ∧
    (mid - (p + 1)) + (hi - q) < (mid - p) + (hi - q) ∧
    (mid - p) + (hi - (q + 1)) < (mid - p) + (hi - q) := by
  have hpHi : p < hi := Nat.lt_trans hpLt (Nat.lt_of_le_of_lt hmidQ hqLt)
  have hloQ : lo ≤ q := Nat.le_trans hloP (Nat.le_trans (Nat.le_of_lt hpLt) hmidQ)
  have hqCap : q < cap := Nat.lt_of_lt_of_le hqLt hhi
  have hpCap : p < cap := Nat.lt_of_lt_of_le hpHi hhi
  have hoQ : o < q := by
    rw [hoEq, Nat.add_sub_of_le hloP]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hpLt _)
      (by rw [Nat.add_sub_of_le hmidQ]; exact Nat.le_refl q)
  have hoCap : o < cap := Nat.lt_trans hoQ hqCap
  obtain ⟨hp2, hp21⟩ := two_mul_add1_lt hpCap hss
  obtain ⟨hq2, hq21⟩ := two_mul_add1_lt hqCap hss
  obtain ⟨_, ho21⟩ := two_mul_add1_lt hoCap hdsl
  have hpSub : mid - (p + 1) < mid - p := by
    rw [Nat.sub_succ]; exact Nat.pred_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt hpLt))
  have hqSub : hi - (q + 1) < hi - q := by
    rw [Nat.sub_succ]; exact Nat.pred_lt (Nat.ne_of_gt (Nat.sub_pos_of_lt hqLt))
  refine ⟨hp2, hp21, hq2, hq21, ho21, Nat.sub_lt_sub_right hloP hpHi, Nat.add_sub_of_le hloP,
    Nat.sub_lt_sub_right hloQ hqLt, Nat.add_sub_of_le hloQ,
    hoEq ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    Nat.lt_trans (Nat.lt_of_le_of_lt hoCap hcap) (by decide),
    Nat.lt_trans (Nat.lt_of_le_of_lt hpCap hcap) (by decide),
    Nat.lt_trans (Nat.lt_of_le_of_lt hqCap hcap) (by decide), ?_, ?_,
    Nat.add_lt_add_right hpSub _, Nat.add_lt_add_left hqSub _⟩
  · rw [Nat.sub_add_comm hloP, ← Nat.add_assoc lo (p - lo) 1,
      Nat.add_right_comm (lo + (p - lo)) 1 (q - mid), ← hoEq]
  · rw [Nat.sub_add_comm hmidQ, ← Nat.add_assoc, ← hoEq]

theorem bare_merge_run_wp (Γ : Env)
    (hSLE : Γ.Has "bare_slice_le" sliceLeSpec)
    (hCPY : Γ.Has "bare_copy_pairs" copyPairsSpec) :
    ∀ xs m Q X, mergeRunSpec xs m Q X → Func.wp Γ bare_merge_run_body xs m Q X := by
  rintro ⟨wire, src, dst, lo, mid, hi, ⟨⟩⟩ mem Q X
    ⟨wbs, ss, ds, cap, R, hm, hfit, hss, hds, h1, h2, h3, hcap, hbd, hpw1, hpw2, hQ⟩
  unfold Func.wp bare_merge_run_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (p, q, o, ()) ml =>
      ∃ ds',
        (bytes wire wbs ⋆ array64 src ss ⋆ array64 dst ds' ⋆ R) ml ∧
        ds'.length = ds.length ∧
        lo.toNat ≤ p.toNat ∧ p.toNat ≤ mid.toNat ∧
        mid.toNat ≤ q.toNat ∧ q.toNat ≤ hi.toNat ∧
        o.toNat = lo.toNat + (p.toNat - lo.toNat) + (q.toNat - mid.toNat) ∧
        pairsSlice ds' 0 lo.toNat = pairsSlice ds 0 lo.toNat ∧
        List.Perm (pairsSlice ds' lo.toNat (o.toNat - lo.toNat))
          (pairsSlice ss lo.toNat (p.toNat - lo.toNat) ++
           pairsSlice ss mid.toNat (q.toNat - mid.toNat)) ∧
        (pairsSlice ds' lo.toNat (o.toNat - lo.toNat)).Pairwise
          (fun a b => sliceLe (toBA wbs) a b = true) ∧
        (∀ x ∈ pairsSlice ds' lo.toNat (o.toNat - lo.toNat),
          ∀ y ∈ pairsSlice ss p.toNat (mid.toNat - p.toNat),
          sliceLe (toBA wbs) x y = true) ∧
        (∀ x ∈ pairsSlice ds' lo.toNat (o.toNat - lo.toNat),
          ∀ y ∈ pairsSlice ss q.toNat (hi.toNat - q.toNat),
          sliceLe (toBA wbs) x y = true))
    (fun (p, q, _, ()) _ => (mid.toNat - p.toNat) + (hi.toNat - q.toNat))
    (fun J hJ => ?_) (fun J (p, q, o, ()) ml hinv ih => ?_)
  · refine hJ (lo, mid, lo, ()) mem ⟨ds, by framecalc using hm, rfl, Nat.le_refl _, h1,
      Nat.le_refl _, h2, by simp only [Nat.sub_self, Nat.add_zero], rfl, ?_⟩
    simp only [Nat.sub_self, pairsSlice_zero, List.append_nil, List.Pairwise.nil,
      List.not_mem_nil, List.Perm.refl, true_and]
    exact ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
  · rcases hinv with ⟨ds', hml, hds'Len, hloP, hpMid, hmidQ, hqHi, hoEq, hpreLo,
      hperm, hpwO, hleP, hleQ⟩
    wp_unfold
    rintro ⟨Jexit, ⟨⟩⟩ ⟨hJexit, ⟨⟩⟩
    have hexit : p.toNat = mid.toNat ∨ q.toNat = hi.toNat → Jexit () ml := by
      intro hdone
      obtain ⟨hcap1, hlt1, hcap2⟩ := merge_run_exit_bounds hloP hpMid hmidQ hqHi h3 hcap hoEq
      refine hJexit () ml ?_
      wp_unfold
      refine call_copy_pairs hCPY (R := bytes wire wbs ⋆ R) (by framecalc using hml)
        hss (hds'Len.trans hds) hpMid (Nat.le_trans h2 h3) hcap1 hcap ?_
      intro ds1 m1 hds1Len hpref1 hcop1 hm1
      wp_unfold
      have ho1Eq : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by
        rw [BitVec.toNat_add, bv64_sub_toNat_of_le hpMid, Nat.mod_eq_of_lt hlt1]
      refine call_copy_pairs hCPY (R := bytes wire wbs ⋆ R) (by framecalc using hm1)
        hss (hds1Len.trans (hds'Len.trans hds)) hqHi h3 (ho1Eq ▸ hcap2) hcap ?_
      intro ds2 m2 hds2Len hpref2 hcop2 hm2
      wp_unfold
      obtain ⟨hfinPre, hfinPerm, hfinPw⟩ := merge_finish hloP hpMid hmidQ hqHi hdone hoEq ho1Eq
        hpw1 hpw2 hperm hpwO hleP hleQ hpref1 hcop1 hpref2 hcop2
      exact hQ ds2 m2 (hds2Len.trans (hds1Len.trans hds'Len)) (hfinPre.trans hpreLo)
        hfinPerm hfinPw (by framecalc using hm2)
    wp_unfold
    refine ⟨fun hpLt => ?_, fun hpGe => ?_⟩
    · have hpLt' := bv64_ult_true hpLt
      refine ⟨fun hqLt => ?_, fun hqGe => ?_⟩
      · have hqLt' := bv64_ult_true hqLt
        obtain ⟨hp2, hp21, hq2, hq21, ho21, hpSub, hpAdd, hqSub, hqAdd, hloO, ho64, hp64,
            hq64, hoEqP, hoEqQ, hdecP, hdecQ⟩ :=
          merge_run_step_bounds hloP hpLt' hmidQ hqLt' h3 hcap hoEq hss (hds'Len.trans hds)
        have hmlS : (array64 src ss ⋆ (bytes wire wbs ⋆ array64 dst ds' ⋆ R)) ml := by
          framecalc using hml
        refine load_array64_step src (2 * p.toNat) hp2 hmlS (by rw [bv64_mul8_double]) ?_
        refine load_array64_step src (2 * p.toNat + 1) hp21 hmlS (by rw [bv64_mul8_double_add1]) ?_
        refine load_array64_step src (2 * q.toNat) hq2 hmlS (by rw [bv64_mul8_double]) ?_
        refine load_array64_step src (2 * q.toNat + 1) hq21 hmlS (by rw [bv64_mul8_double_add1]) ?_
        have hpAt := pairAt_eq_getElem ss hp2 hp21
        have hqAt := pairAt_eq_getElem ss hq2 hq21
        have hbdP : (ss[2 * p.toNat]'hp2).toNat + (ss[2 * p.toNat + 1]'hp21).toNat ≤
            wbs.length := by
          have h := hbd (pairAt ss p.toNat)
            (mem_pairsSlice_iff.mpr ⟨p.toNat - lo.toNat, hpSub, congrArg (pairAt ss) hpAdd⟩)
          rw [← hpAt] at h; exact h
        have hbdQ : (ss[2 * q.toNat]'hq2).toNat + (ss[2 * q.toNat + 1]'hq21).toNat ≤
            wbs.length := by
          have h := hbd (pairAt ss q.toNat)
            (mem_pairsSlice_iff.mpr ⟨q.toNat - lo.toNat, hqSub, congrArg (pairAt ss) hqAdd⟩)
          rw [← hqAt] at h; exact h
        rintro ⟨Jjoin, ⟨⟩⟩ ⟨hJjoin, ⟨⟩⟩
        refine call_slice_le hSLE (R := array64 src ss ⋆ array64 dst ds' ⋆ R)
          (by framecalc using hml) hfit hbdP hbdQ ?_
        wp_unfold
        have ho1 := bv64_add1_toNat ho64
        cases hcmp : sliceLe (toBA wbs) (pairAt ss p.toNat) (pairAt ss q.toNat)
        · rw [hpAt, hqAt, hcmp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
          refine merge_run_write_pair (ss[2 * q.toNat]'hq2) (ss[2 * q.toNat + 1]'hq21)
            hml hds'Len hloO ho21 hpreLo
            fun ds'' hml2 hds''Len hpreLo' hpreO' hsetO' => ?_
          have hq1 := bv64_add1_toNat hq64
          refine hJjoin (p, q + 1, ()) _ ?_; wp_unfold
          rw [hqAt] at hsetO'
          obtain ⟨hperm', hpwO', hleP', hleQ'⟩ := merge_step_right hloP hpLt' hmidQ hqLt' hoEq
            hbd hpw1 hpw2 hperm hpwO hleP hleQ hcmp hpreO' hsetO'
          exact ih (p, q + 1, o + 1, ()) _ (by dsimp only; rw [hq1]; exact hdecQ)
            ⟨ds'', hml2, hds''Len, hloP, hpMid, hq1 ▸ Nat.le_succ_of_le hmidQ,
             hq1 ▸ hqLt', ho1 ▸ hq1 ▸ hoEqQ, hpreLo',
             ho1 ▸ hq1 ▸ hperm', ho1 ▸ hpwO', ho1 ▸ hleP', ho1 ▸ hq1 ▸ hleQ'⟩
        · rw [hpAt, hqAt, hcmp]
          simp only [↓reduceIte]
          refine ⟨fun _ => ?_, fun heq => by cases heq⟩
          refine merge_run_write_pair (ss[2 * p.toNat]'hp2) (ss[2 * p.toNat + 1]'hp21)
            hml hds'Len hloO ho21 hpreLo
            fun ds'' hml2 hds''Len hpreLo' hpreO' hsetO' => ?_
          have hp1 := bv64_add1_toNat hp64
          refine hJjoin (p + 1, q, ()) _ ?_; wp_unfold
          rw [hpAt] at hsetO'
          obtain ⟨hperm', hpwO', hleP', hleQ'⟩ := merge_step_left hloP hpLt' hmidQ hqLt' hoEq
            hbd hpw1 hpw2 hperm hpwO hleP hleQ hcmp hpreO' hsetO'
          exact ih (p + 1, q, o + 1, ()) _ (by dsimp only; rw [hp1]; exact hdecP)
            ⟨ds'', hml2, hds''Len, hp1 ▸ Nat.le_succ_of_le hloP, hp1 ▸ hpLt',
             hmidQ, hqHi, ho1 ▸ hp1 ▸ hoEqP, hpreLo',
             ho1 ▸ hp1 ▸ hperm', ho1 ▸ hpwO', ho1 ▸ hp1 ▸ hleP', ho1 ▸ hleQ'⟩
      · have hqGe' := bv64_ult_false hqGe
        exact hexit (Or.inr (Nat.le_antisymm hqHi hqGe'))
    · have hpGe' := bv64_ult_false hpGe
      exact hexit (Or.inl (Nat.le_antisymm hpMid hpGe'))

/-! ## 6. WP Proof for `bare_merge_pass` (`<= std3`) -/

private theorem eq_of_eq_min_lt {a b c : Nat} (h : a = min b c) (hlt : a < b) : a = c := by
  by_cases hbc : b ≤ c
  · rw [Nat.min_eq_left hbc] at h; exact absurd h (Nat.ne_of_lt hlt)
  · rw [Nat.min_eq_right (Nat.le_of_not_le hbc)] at h; exact h

private theorem merge_pass_bounds {n lo mid hi w j : Nat}
    (hw0 : 0 < w) (hlo : lo = j * (2 * w)) (hloN : lo < n)
    (hmid : mid = min n (lo + w)) (hhi : hi = min n (lo + 2 * w)) :
    lo ≤ mid ∧ mid ≤ hi ∧ hi ≤ n ∧ lo < hi ∧
    min w (n - lo) = mid - lo ∧
    (mid < n → min w (n - mid) = hi - mid ∧ mid = (2 * j + 1) * w) ∧
    min (2 * w) (n - lo) = hi - lo := by
  subst hlo hmid hhi
  have hw2 : w ≤ 2 * w := Nat.le_mul_of_pos_left w (by decide : 0 < 2)
  have h2w' : j * (2 * w) + 2 * w = j * (2 * w) + w + w := by
    rw [Nat.two_mul, ← Nat.add_assoc]
  by_cases h1 : n ≤ j * (2 * w) + w <;> by_cases h2 : n ≤ j * (2 * w) + 2 * w
  · simp only [Nat.min_eq_left h1, Nat.min_eq_left h2]
    refine ⟨Nat.le_of_lt hloN, Nat.le_refl _, Nat.le_refl _, hloN,
      Nat.min_eq_right (Nat.sub_le_iff_le_add'.mpr h1),
      fun hmn => absurd hmn (Nat.lt_irrefl _),
      Nat.min_eq_right (Nat.sub_le_iff_le_add'.mpr h2)⟩
  · exact absurd (Nat.le_trans h1 (Nat.add_le_add_left hw2 _)) h2
  · have h1' : j * (2 * w) + w < n := Nat.lt_of_not_le h1
    simp only [Nat.min_eq_right (Nat.le_of_lt h1'), Nat.min_eq_left h2, Nat.add_sub_cancel_left]
    refine ⟨Nat.le_add_right _ _, Nat.le_of_lt h1', Nat.le_refl _, hloN,
      Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.le_of_lt h1')), fun _ =>
        ⟨Nat.min_eq_right (Nat.sub_le_iff_le_add'.mpr (h2w' ▸ h2)), ?_⟩,
      Nat.min_eq_right (Nat.sub_le_iff_le_add'.mpr h2)⟩
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 j, Nat.mul_assoc]
  · have h1' : j * (2 * w) + w < n := Nat.lt_of_not_le h1
    have h2' : j * (2 * w) + 2 * w < n := Nat.lt_of_not_le h2
    simp only [Nat.min_eq_right (Nat.le_of_lt h1'), Nat.min_eq_right (Nat.le_of_lt h2'),
      Nat.add_sub_cancel_left]
    refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left hw2 _, Nat.le_of_lt h2',
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw0) (Nat.add_le_add_left hw2 _),
      Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.le_of_lt h1')), fun _ => ⟨?_, ?_⟩,
      Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.le_of_lt h2'))⟩
    · rw [Nat.min_eq_left (Nat.le_sub_of_add_le' (h2w' ▸ Nat.le_of_lt h2')), h2w',
        Nat.add_sub_cancel_left]
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 2 j, Nat.mul_assoc]

private theorem merge_pass_sub_lt64 {lo w n cap : Nat}
    (hlo : lo < n) (hn : n ≤ cap) (hw : w < 2 ^ 30) (hcap : cap < 2 ^ 30) :
    w + w < 2 ^ 64 ∧ lo + w < 2 ^ 64 ∧ lo + 2 * w < 2 ^ 64 := by
  have hlo30 : lo < 2 ^ 30 := Nat.lt_trans (Nat.lt_of_lt_of_le hlo hn) hcap
  have h2w : 2 * w < 2 * 2 ^ 30 := Nat.mul_lt_mul_of_pos_left hw (by decide)
  exact ⟨Nat.lt_trans (Nat.add_lt_add hw hw) (by decide),
    Nat.lt_trans (Nat.add_lt_add hlo30 hw) (by decide),
    Nat.lt_trans (Nat.add_lt_add hlo30 h2w) (by decide)⟩

theorem bare_merge_pass_wp (Γ : Env)
    (hMR : Γ.Has "bare_merge_run" mergeRunSpec) :
    ∀ xs m Q X, mergePassSpec xs m Q X → Func.wp Γ bare_merge_pass_body xs m Q X := by
  rintro ⟨wire, src, dst, n, width, ⟨⟩⟩ mem Q X
    ⟨wbs, ss, ds, cap, R, hm, hfit, hss, hds, hn, hw0, hw, hcap, hbd, hpw, hQ⟩
  unfold Func.wp bare_merge_pass_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (lo, ()) ml =>
      ∃ (ds' : List (BitVec 64)) (j : Nat),
        (bytes wire wbs ⋆ array64 src ss ⋆ array64 dst ds' ⋆ R) ml ∧
        ds'.length = ds.length ∧
        lo.toNat = min n.toNat (j * (2 * width.toNat)) ∧
        List.Perm (pairsSlice ds' 0 lo.toNat) (pairsSlice ss 0 lo.toNat) ∧
        ∀ k, k < j → k * (2 * width.toNat) < n.toNat →
          (pairsSlice ds' (k * (2 * width.toNat))
            (min (2 * width.toNat) (n.toNat - k * (2 * width.toNat)))).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true))
    (fun (lo, ()) _ => n.toNat - lo.toNat)
    (fun J hJ => ?_) (fun J (lo, ()) ml hinv ih => ?_)
  · exact hJ (0#64, ()) mem ⟨ds, 0, by framecalc using hm, rfl,
      by simp only [Nat.zero_mul, Nat.min_zero]; rfl,
      by simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, pairsSlice_zero, List.Perm.refl],
      fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  · rcases hinv with ⟨ds', j, hml, hds'Len, hloMin, hpermLo, hpwPrev⟩
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hloLt := bv64_ult_true hlt
      have hloEq := eq_of_eq_min_lt hloMin hloLt
      have hremEq := bv64_sub_toNat_of_le (Nat.le_of_lt hloLt)
      obtain ⟨hww64, hlow64, hlo2w64⟩ := merge_pass_sub_lt64 hloLt hn hw hcap
      have hw2Eq : (width + width).toNat = 2 * width.toNat := by
        rw [bv64_add_toNat_of_lt hww64, Nat.two_mul]
      have hmidGoal : ∀ mid : BitVec 64,
          mid.toNat = min n.toNat (lo.toNat + width.toNat) →
          ∀ hi : BitVec 64,
          hi.toNat = min n.toNat (lo.toNat + 2 * width.toNat) →
          wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
            "bare_merge_run"
            (Arg.var wire, Arg.var src, Arg.var dst, Arg.var lo, Arg.var mid, Arg.var hi, ())
            (fun _ => Expr.jump J (Arg.var hi, ()))) ml := by
        intro mid hmidEq hi hhiEq
        obtain ⟨hloMid, hmidHi, hhiN, hloHi, hmin1, hmin2, hmin12⟩ :=
          merge_pass_bounds hw0 hloEq hloLt hmidEq hhiEq
        have hbdRun : PairsInBounds wbs.length (pairsSlice ss lo.toNat (hi.toNat - lo.toNat)) :=
          pairsInBounds_subslice hbd (Nat.zero_le _)
            (by rw [Nat.zero_add, Nat.add_sub_of_le (Nat.le_of_lt hloHi)]; exact hhiN)
        have hk1 : (2 * j) * width.toNat = lo.toNat := by
          rw [hloEq, Nat.mul_comm 2 j, Nat.mul_assoc]
        have hpw1 : (pairsSlice ss lo.toNat (mid.toNat - lo.toNat)).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true) := by
          have h := hpw (2 * j) (hk1 ▸ hloLt)
          rw [hk1, hmin1] at h; exact h
        have hpw2 : (pairsSlice ss mid.toNat (hi.toNat - mid.toNat)).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true) := by
          by_cases hmn : mid.toNat < n.toNat
          · obtain ⟨hm2, hmidEx⟩ := hmin2 hmn
            have h := hpw (2 * j + 1) (hmidEx ▸ hmn)
            rw [← hmidEx, hm2] at h; exact h
          · have hmidGe : n.toNat ≤ mid.toNat := Nat.le_of_not_lt hmn
            have hmidN : mid.toNat = n.toNat :=
              Nat.le_antisymm (hmidEq ▸ Nat.min_le_left _ _) hmidGe
            rw [Nat.sub_eq_zero_of_le (hmidN ▸ hhiN), pairsSlice_zero]
            exact List.Pairwise.nil
        refine call_merge_run hMR (R := R) (by framecalc using hml) hfit hss (hds'Len.trans hds)
          hloMid hmidHi (Nat.le_trans hhiN hn) hcap hbdRun hpw1 hpw2 ?_
        intro ds'' m' hds''Len hpreLo hpermRun hpwRun hm'
        wp_unfold
        refine ih (hi, ()) m' (by dsimp only; exact Nat.sub_lt_sub_left hloLt hloHi)
          ⟨ds'', j + 1, by framecalc using hm', hds''Len.trans hds'Len,
           by rw [hhiEq, hloEq, Nat.add_mul, Nat.one_mul], ?_, ?_⟩
        · rw [← Nat.add_sub_of_le (Nat.le_of_lt hloHi),
              pairsSlice_append, pairsSlice_append, Nat.zero_add, hpreLo]
          exact hpermLo.append hpermRun
        · intro k hk hkn
          by_cases hkj : k < j
          · have hmul : (k + 1) * (2 * width.toNat) ≤ j * (2 * width.toNat) :=
              Nat.mul_le_mul_right _ hkj
            rw [Nat.succ_mul] at hmul
            have hsub := pairsSlice_subrange_eq hpreLo (lo2 := k * (2 * width.toNat))
              (len2 := min (2 * width.toNat) (n.toNat - k * (2 * width.toNat)))
              (Nat.zero_le _) (Nat.zero_add _ ▸ Nat.le_trans
                (Nat.add_le_add_left (Nat.min_le_left _ _) _) (hloEq ▸ hmul))
            rw [hsub]; exact hpwPrev k hkj hkn
          · have hke : k = j := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.le_of_not_lt hkj)
            subst hke; rw [← hloEq, hmin12]; exact hpwRun
      rintro ⟨Jmid, ⟨⟩⟩ ⟨hJmid, ⟨⟩⟩
      wp_unfold
      have hafterMid : ∀ mid : BitVec 64,
          mid.toNat = min n.toNat (lo.toNat + width.toNat) →
          Jmid (mid, ()) ml := by
        intro mid hmidEq
        refine hJmid (mid, ()) ml ?_
        wp_unfold
        rintro ⟨Jhi, ⟨⟩⟩ ⟨hJhi, ⟨⟩⟩
        wp_unfold
        refine ⟨fun hlt2 => ?_, fun hge2 => ?_⟩
        · have hlt2' : n.toNat - lo.toNat < 2 * width.toNat := by
            rw [BitVec.ult, hremEq, hw2Eq] at hlt2; exact of_decide_eq_true hlt2
          refine hJhi (n, ()) ml ?_; wp_unfold
          exact hmidGoal mid hmidEq n (Nat.min_eq_left (nat_le_add_of_sub_lt hlt2')).symm
        · have hge2' : ¬ (n.toNat - lo.toNat < 2 * width.toNat) := by
            rw [BitVec.ult, hremEq, hw2Eq] at hge2; exact of_decide_eq_false hge2
          refine hJhi (lo + (width + width), ()) ml ?_; wp_unfold
          have hadd : (lo + (width + width)).toNat = lo.toNat + 2 * width.toNat := by
            rw [bv64_add_toNat_of_lt (hw2Eq ▸ hlo2w64), hw2Eq]
          exact hmidGoal mid hmidEq (lo + (width + width))
            (by rw [hadd, Nat.min_eq_right (nat_add_le_of_not_sub_lt (Nat.le_of_lt hloLt) hge2')])
      refine ⟨fun hlt1 => ?_, fun hge1 => ?_⟩
      · have hlt1' : n.toNat - lo.toNat < width.toNat := by
          rw [BitVec.ult, hremEq] at hlt1; exact of_decide_eq_true hlt1
        exact hafterMid n (Nat.min_eq_left (nat_le_add_of_sub_lt hlt1')).symm
      · have hge1' : ¬ (n.toNat - lo.toNat < width.toNat) := by
          rw [BitVec.ult, hremEq] at hge1; exact of_decide_eq_false hge1
        have hadd := bv64_add_toNat_of_lt hlow64
        exact hafterMid (lo + width)
          (by rw [hadd, Nat.min_eq_right (nat_add_le_of_not_sub_lt (Nat.le_of_lt hloLt) hge1')])
    · have hloGe := bv64_ult_false hge
      have hloEq : lo.toNat = n.toNat := by
        have hleN : lo.toNat ≤ n.toNat := hloMin ▸ Nat.min_le_left _ _
        exact Nat.le_antisymm hleN hloGe
      rw [hloEq] at hpermLo
      refine hQ ds' ml hds'Len hpermLo (fun k hkn => ?_) (by framecalc using hml)
      by_cases hkj : k < j
      · exact hpwPrev k hkj hkn
      · exfalso
        have hjk : j ≤ k := Nat.le_of_not_lt hkj
        have hmul : j * (2 * width.toNat) ≤ k * (2 * width.toNat) :=
          Nat.mul_le_mul_right _ hjk
        have hleJ : n.toNat ≤ j * (2 * width.toNat) := by
          by_cases hjn : n.toNat ≤ j * (2 * width.toNat)
          · exact hjn
          · exfalso
            have hltJ : j * (2 * width.toNat) < n.toNat := Nat.lt_of_not_le hjn
            rw [Nat.min_eq_right (Nat.le_of_lt hltJ)] at hloMin
            exact Nat.ne_of_lt (hloMin ▸ hltJ) hloEq
        exact Nat.not_lt_of_ge (Nat.le_trans hleJ hmul) hkn

/-! ## 7. WP Proof for `bare_check_no_dup_keys` (`<= std3`) -/

theorem bare_check_no_dup_keys_wp (Γ : Env)
    (hMP : Γ.Has "bare_merge_pass" mergePassSpec)
    (hCPY : Γ.Has "bare_copy_pairs" copyPairsSpec)
    (hSEQ : Γ.Has "bare_slice_eq" sliceEqSpec) :
    ∀ xs m Q X, checkNoDupKeysSpec xs m Q X → Func.wp Γ bare_check_no_dup_keys_body xs m Q X := by
  rintro ⟨wire, descs, tmp, n, ⟨⟩⟩ mem Q X
    ⟨wbs, ds, ts, cap, R, hm, hfit, hds, hts, hn, hcap, hbd, hQ⟩
  unfold Func.wp bare_check_no_dup_keys_body
  wp_unfold
  refine ⟨fun hle1 => ?_, fun hgt1 => ?_⟩
  · have hnLe1 := bv64_ule_true hle1
    have ht : hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs))) = true :=
      hasNoDupsB_of_length_le_one _ (by simp only [List.length_map, pairsSlice_length]; exact hnLe1)
    rw [ht] at hQ; exact hQ ds ts mem rfl rfl hm
  · have hnGt1 := bv64_ule_false hgt1
    refine wp_loop_inv (ts := [i64])
      (fun (width, ()) ml =>
        ∃ ds' ts',
          (bytes wire wbs ⋆ array64 descs ds' ⋆ array64 tmp ts' ⋆ R) ml ∧
          ds'.length = ds.length ∧ ts'.length = ts.length ∧
          0 < width.toNat ∧ width.toNat < 2 ^ 31 ∧
          List.Perm (pairsSlice ds' 0 n.toNat) (pairsSlice ds 0 n.toNat) ∧
          ∀ k, k * width.toNat < n.toNat →
            (pairsSlice ds' (k * width.toNat)
              (min width.toNat (n.toNat - k * width.toNat))).Pairwise
              (fun a b => sliceLe (toBA wbs) a b = true))
      (fun (width, ()) _ => n.toNat - width.toNat)
      (fun J hJ => ?_) (fun J (width, ()) ml hinv ih => ?_)
    · refine hJ (1#64, ()) mem ⟨ds, ts, by framecalc using hm, rfl, rfl, by decide, by decide,
        List.Perm.refl _, fun k hk => ?_⟩
      have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [h1] at hk ⊢
      have hmin : min 1 (n.toNat - k * 1) = 1 := by
        rw [Nat.mul_one] at hk ⊢; exact Nat.min_eq_left (Nat.sub_pos_of_lt hk)
      rw [hmin, pairsSlice_one]
      exact List.pairwise_singleton _ _
    · rcases hinv with ⟨ds', ts', hml, hds'Len, hts'Len, hw0, hwBound, hperm, hpw⟩
      wp_unfold
      refine ⟨fun hwLt => ?_, fun hwGe => ?_⟩
      · have hwLt' := bv64_ult_true hwLt
        have hbd' : PairsInBounds wbs.length (pairsSlice ds' 0 n.toNat) :=
          pairsInBounds_perm hperm.symm hbd
        have hw30 : width.toNat < 2 ^ 30 :=
          Nat.lt_of_lt_of_le hwLt' (Nat.le_of_lt (Nat.lt_of_le_of_lt hn hcap))
        refine call_merge_pass hMP (R := R) (by framecalc using hml) hfit
          (hds'Len.trans hds) (hts'Len.trans hts) hn hw0 hw30 hcap hbd' hpw ?_
        intro ts1 m1 hts1Len hperm1 hpw1 hm1
        wp_unfold
        have hw2Lt64 : width.toNat + width.toNat < 2 ^ 64 :=
          Nat.lt_trans (Nat.add_lt_add hwBound hwBound) (by decide)
        have hw2Eq : (width + width).toNat = 2 * width.toNat := by
          rw [bv64_add_toNat_of_lt hw2Lt64, Nat.two_mul]
        rintro ⟨Jjoin, ⟨⟩⟩ ⟨hJjoin, ⟨⟩⟩
        wp_unfold
        refine ⟨fun hw2Lt => ?_, fun hw2Ge => ?_⟩
        · have hw2Lt' : 2 * width.toNat < n.toNat := by
            rw [BitVec.ult, hw2Eq] at hw2Lt; exact of_decide_eq_true hw2Lt
          have hbd1 : PairsInBounds wbs.length (pairsSlice ts1 0 n.toNat) :=
            pairsInBounds_perm (hperm1.trans hperm).symm hbd
          have hpw1' : ∀ k, k * (width + width).toNat < n.toNat →
              (pairsSlice ts1 (k * (width + width).toNat)
                (min (width + width).toNat (n.toNat - k * (width + width).toNat))).Pairwise
                (fun a b => sliceLe (toBA wbs) a b = true) := by
            rw [hw2Eq]; exact hpw1
          have hw2_pos : 0 < (width + width).toNat := hw2Eq ▸ Nat.mul_pos (by decide) hw0
          have hw2_30 : (width + width).toNat < 2 ^ 30 :=
            hw2Eq ▸ Nat.lt_of_lt_of_le hw2Lt' (Nat.le_of_lt (Nat.lt_of_le_of_lt hn hcap))
          refine call_merge_pass hMP (R := R) (by framecalc using hm1) hfit
            (hts1Len.trans (hts'Len.trans hts)) (hds'Len.trans hds)
            hn hw2_pos hw2_30 hcap hbd1 hpw1' ?_
          intro ds2 m2 hds2Len hperm2 hpw2 hm2
          wp_unfold
          have hw4Lt64 : (width + width).toNat + (width + width).toNat < 2 ^ 64 := by
            rw [hw2Eq]
            exact Nat.lt_trans (Nat.add_lt_add (hw2Eq ▸ hw2_30) (hw2Eq ▸ hw2_30)) (by decide)
          have hw4Eq : ((width + width) + (width + width)).toNat = 4 * width.toNat := by
            rw [bv64_add_toNat_of_lt hw4Lt64, hw2Eq, ← Nat.two_mul, ← Nat.mul_assoc]
          have hw4Pos : 0 < 4 * width.toNat := Nat.mul_pos (by decide) hw0
          have hw4_31 : 4 * width.toNat < 2 ^ 31 := by
            have := Nat.mul_lt_mul_of_pos_left (hw2Eq ▸ hw2_30) (by decide : 0 < 2)
            rw [← Nat.mul_assoc] at this
            exact Nat.lt_of_lt_of_le this (by decide)
          refine hJjoin ((width + width) + (width + width), ()) m2 ?_; wp_unfold
          refine ih ((width + width) + (width + width), ()) m2
            (by dsimp only; rw [hw4Eq]; exact nat_sub_mul4_lt hwLt' hw0)
            ⟨ds2, ts1, by framecalc using hm2, hds2Len.trans hds'Len, hts1Len.trans hts'Len,
             hw4Eq ▸ hw4Pos, hw4Eq ▸ hw4_31,
             hperm2.trans (hperm1.trans hperm), ?_⟩
          rw [hw4Eq]
          simpa only [hw2Eq,
            show 2 * (2 * width.toNat) = 4 * width.toNat from (Nat.mul_assoc 2 2 _).symm]
            using hpw2
        · have hw2Ge' : n.toNat ≤ 2 * width.toNat := by
            rw [BitVec.ult, hw2Eq] at hw2Ge; exact Nat.le_of_not_lt (of_decide_eq_false hw2Ge)
          refine call_copy_pairs hCPY (R := bytes wire wbs ⋆ R) (by framecalc using hm1)
            (hts1Len.trans (hts'Len.trans hts)) (hds'Len.trans hds) (Nat.zero_le _) hn
            (by rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_add, Nat.sub_zero]; exact hn)
            hcap ?_
          intro ds2 m2 hds2Len _ hcop2 hm2
          wp_unfold
          refine hJjoin (n, ()) m2 ?_; wp_unfold
          have heqSlice : pairsSlice ds2 0 n.toNat = pairsSlice ts1 0 n.toNat := by
            simpa only [show (0 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero] using hcop2
          refine ih (n, ()) m2
            (by dsimp only; rw [Nat.sub_self]; exact Nat.sub_pos_of_lt hwLt')
            ⟨ds2, ts1, by framecalc using hm2, hds2Len.trans hds'Len, hts1Len.trans hts'Len,
             Nat.lt_trans Nat.zero_lt_one hnGt1,
             Nat.lt_of_le_of_lt hn (Nat.lt_trans hcap (by decide)),
             by rw [heqSlice]; exact hperm1.trans hperm, fun k hk => ?_⟩
          have hk0 : k = 0 := by
            cases k with
            | zero => rfl
            | succ k' =>
              exact False.elim (Nat.not_lt_of_ge (Nat.le_mul_of_pos_left n.toNat
                (Nat.succ_pos k')) hk)
          subst hk0
          have h0 := hpw1 0 (by rw [Nat.zero_mul]; exact Nat.lt_trans Nat.zero_lt_one hnGt1)
          simp only [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_right hw2Ge'] at h0
          rw [Nat.zero_mul, Nat.sub_zero, Nat.min_self, heqSlice]
          exact h0
      · have hwGe' := bv64_ult_false hwGe
        have hpwAll : (pairsSlice ds' 0 n.toNat).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true) := by
          have h0 := hpw 0 (by rw [Nat.zero_mul]; exact Nat.lt_trans Nat.zero_lt_one hnGt1)
          simpa only [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_right hwGe'] using h0
        have hbd' : PairsInBounds wbs.length (pairsSlice ds' 0 n.toNat) :=
          pairsInBounds_perm hperm.symm hbd
        have hnodupEq : noAdjDupSlices (toBA wbs) (pairsSlice ds' 0 n.toNat) =
            hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs))) :=
          noAdjDupSlices_perm_iff (wire := toBA wbs) hperm.symm hbd hpwAll
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml2 =>
            ml2 = ml ∧ i.toNat < n.toNat ∧
            noAdjDupSlices (toBA wbs) (pairsSlice ds' 0 n.toNat) =
              noAdjDupSlices (toBA wbs) (pairsSlice ds' i.toNat (n.toNat - i.toNat)))
          (fun (i, ()) _ => n.toNat - i.toNat)
          (fun J2 hJ2 => ?_) (fun J2 (i, ()) ml2 hinv2 ih2 => ?_)
        · refine hJ2 (0#64, ()) ml ⟨rfl, ?_, by
            simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.sub_zero]⟩
          exact Nat.lt_trans Nat.zero_lt_one hnGt1
        · rcases hinv2 with ⟨hmlEq, hiLt, hnoAdj⟩
          rw [hmlEq] at *
          wp_unfold
          have hi1Eq := bv64_add1_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt
            (Nat.le_trans hiLt hn) hcap) (by decide))
          refine ⟨fun hlt => ?_, fun hge => ?_⟩
          · have hi1Lt : i.toNat + 1 < n.toNat := by
              have := bv64_ult_true hlt
              rw [hi1Eq] at this; exact this
            obtain ⟨h0, h1, h2, h3, h2', h3'⟩ :=
              nat_two_mul_next_lt hi1Lt hn (hds'Len.trans hds)
            have hmlD : (array64 descs ds' ⋆ (bytes wire wbs ⋆ array64 tmp ts' ⋆ R)) ml := by
              framecalc using hml
            refine load_array64_step descs (2 * i.toNat) h0 hmlD (by rw [bv64_mul8_double]) ?_
            refine load_array64_step descs (2 * i.toNat + 1) h1 hmlD
              (by rw [bv64_mul8_double_add1]) ?_
            refine load_array64_step descs (2 * i.toNat + 2) h2 hmlD
              (by rw [bv64_mul8_double_add2]) ?_
            refine load_array64_step descs (2 * i.toNat + 3) h3 hmlD
              (by rw [bv64_mul8_double_add3]) ?_
            have hp0 := pairAt_eq_getElem ds' h0 h1
            have hp1 : ((ds'[2 * i.toNat + 2]'h2).toNat, (ds'[2 * i.toNat + 3]'h3).toNat) =
                pairAt ds' (i.toNat + 1) := by
              simpa only [show 2 * (i.toNat + 1) = 2 * i.toNat + 2 from Nat.mul_succ 2 i.toNat]
                using pairAt_eq_getElem ds' h2' h3'
            have hbd0 : (ds'[2 * i.toNat]'h0).toNat + (ds'[2 * i.toNat + 1]'h1).toNat ≤
                wbs.length := by
              have h := hbd' (pairAt ds' i.toNat)
                (mem_pairsSlice_iff.mpr ⟨i.toNat, hiLt, by simp only [Nat.zero_add]⟩)
              rw [← hp0] at h; exact h
            have hbd1 : (ds'[2 * i.toNat + 2]'h2).toNat + (ds'[2 * i.toNat + 3]'h3).toNat ≤
                wbs.length := by
              have h := hbd' (pairAt ds' (i.toNat + 1))
                (mem_pairsSlice_iff.mpr ⟨i.toNat + 1, hi1Lt, by simp only [Nat.zero_add]⟩)
              rw [← hp1] at h; exact h
            refine call_slice_eq hSEQ (R := array64 descs ds' ⋆ array64 tmp ts' ⋆ R)
              (by framecalc using hml) hfit hbd0 hbd1 ?_
            wp_unfold
            have hstep := noAdjDupSlices_step (wire := toBA wbs) (ws := ds') hi1Lt
            by_cases heqW : wireSlice (toBA wbs) (pairAt ds' i.toNat) =
                wireSlice (toBA wbs) (pairAt ds' (i.toNat + 1))
            · rw [hp0, hp1]
              simp only [heqW, ↓reduceIte]
              refine ⟨fun _ => ?_, fun h => by cases h⟩
              have hf : hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs))) =
                  false := by
                rw [← hnodupEq, hnoAdj, hstep, heqW, bne_self_eq_false, Bool.false_and]
              rw [hf] at hQ; exact hQ ds' ts' ml hds'Len hts'Len (by framecalc using hml)
            · rw [hp0, hp1]
              simp only [heqW, ↓reduceIte]
              refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
              refine ih2 (i + 1, ()) ml
                (by dsimp only; rw [hi1Eq]; exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _))
                ⟨rfl, by rw [hi1Eq]; exact hi1Lt, ?_⟩
              rw [hnoAdj, hstep, hi1Eq, bne_iff_ne.mpr heqW, Bool.true_and]
          · have hi1Ge := bv64_ult_false hge
            rw [hi1Eq] at hi1Ge
            have hiEnd : n.toNat - i.toNat = 1 :=
              Nat.le_antisymm (Nat.sub_le_of_le_add (Nat.add_comm i.toNat 1 ▸ hi1Ge))
                (Nat.sub_pos_of_lt hiLt)
            have ht : hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs))) =
                true := by
              rw [← hnodupEq, hnoAdj, hiEnd, pairsSlice_one]; rfl
            rw [ht] at hQ; exact hQ ds' ts' ml hds'Len hts'Len (by framecalc using hml)

end

end LeanQbe.T.Frontend.Bare.Vm
