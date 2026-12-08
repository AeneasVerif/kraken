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
    toBA_extract_toList wbs off (off + len) (by omega) hbd

theorem drop_take_cons_of_lt {α : Type} {xs : List α} {off len : Nat}
    (hlt : 0 < len) (hbd : off + len ≤ xs.length) :
    (xs.drop off).take len = xs[off]'(by omega) :: (xs.drop (off + 1)).take (len - 1) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_cons]; omega
  · intro i hi1 hi2
    cases i with
    | zero =>
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, List.getElem_cons_zero]
    | succ i' =>
      simp only [List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
      congr 1; omega

theorem lexBytesLe_step {wbs : List UInt8} {off1 off2 len i : Nat}
    (hlt : i < len) (h1 : off1 + len ≤ wbs.length) (h2 : off2 + len ≤ wbs.length) :
    lexBytesLe ((wbs.drop (off1 + i)).take (len - i)) ((wbs.drop (off2 + i)).take (len - i)) =
      let a := (wbs[off1 + i]'(by omega)).toNat
      let b := (wbs[off2 + i]'(by omega)).toNat
      if a < b then true
      else if a > b then false
      else lexBytesLe ((wbs.drop (off1 + (i + 1))).take (len - (i + 1)))
        ((wbs.drop (off2 + (i + 1))).take (len - (i + 1))) := by
  have hd1 := drop_take_cons_of_lt (xs := wbs) (off := off1 + i) (len := len - i)
    (by omega) (by omega)
  have hd2 := drop_take_cons_of_lt (xs := wbs) (off := off2 + i) (len := len - i)
    (by omega) (by omega)
  rw [hd1, hd2]
  simp only [lexBytesLe, show off1 + i + 1 = off1 + (i + 1) by omega,
    show off2 + i + 1 = off2 + (i + 1) by omega, show len - i - 1 = len - (i + 1) by omega]

theorem wireSlice_eq_iff_forall {wbs : List UInt8} {off1 len1 off2 len2 : Nat}
    (h1 : off1 + len1 ≤ wbs.length) (h2 : off2 + len2 ≤ wbs.length) :
    wireSlice (toBA wbs) (off1, len1) = wireSlice (toBA wbs) (off2, len2) ↔
      ∃ hlen : len1 = len2, ∀ j, (hj : j < len1) →
        wbs[off1 + j]'(by omega) = wbs[off2 + j]'(by omega) := by
  constructor
  · intro heq
    have htl := congrArg (fun ba : ByteArray => ba.data.toList) heq
    rw [wireSlice_toList_eq h1, wireSlice_toList_eq h2] at htl
    have hlen : len1 = len2 := by
      have hl := congrArg List.length htl
      simp only [List.length_take, List.length_drop] at hl; omega
    refine ⟨hlen, fun j hj => ?_⟩
    have hg := congrArg (fun l : List UInt8 => l[j]?) htl
    have hlt1 : j < ((wbs.drop off1).take len1).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hlt2 : j < ((wbs.drop off2).take len2).length := by
      simp only [List.length_take, List.length_drop]; omega
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hg
    simp only [Option.some.injEq, List.getElem_take, List.getElem_drop] at hg
    exact hg
  · rintro ⟨rfl, hall⟩
    apply ByteArray.ext
    apply Array.ext'
    rw [wireSlice_toList_eq h1, wireSlice_toList_eq h2]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j hj1 hj2
      simp only [List.length_take, List.length_drop] at hj1
      simp only [List.getElem_take, List.getElem_drop]
      exact hall j (by omega)

theorem pairsSlice_length (ws : List (BitVec 64)) (lo len : Nat) :
    (pairsSlice ws lo len).length = len := by
  simp [pairsSlice]

theorem pairsSlice_getElem (ws : List (BitVec 64)) (lo len k : Nat)
    (hk : k < (pairsSlice ws lo len).length) :
    (pairsSlice ws lo len)[k]'hk = pairAt ws (lo + k) := by
  simp [pairsSlice]

theorem pairsSlice_zero (ws : List (BitVec 64)) (lo : Nat) :
    pairsSlice ws lo 0 = [] := rfl

theorem pairsSlice_one (ws : List (BitVec 64)) (lo : Nat) :
    pairsSlice ws lo 1 = [pairAt ws lo] := by
  simp [pairsSlice]

theorem pairsSlice_succ (ws : List (BitVec 64)) (lo len : Nat) :
    pairsSlice ws lo (len + 1) = pairsSlice ws lo len ++ [pairAt ws (lo + len)] := by
  simp [pairsSlice, List.range_succ]

theorem pairsSlice_cons (ws : List (BitVec 64)) (lo len : Nat) :
    pairsSlice ws lo (len + 1) = pairAt ws lo :: pairsSlice ws (lo + 1) len := by
  apply List.ext_getElem
  · simp [pairsSlice]
  · intro i hi1 hi2
    cases i with
    | zero => simp [pairsSlice]
    | succ i' =>
      simp only [pairsSlice, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
      congr 1; omega

theorem pairsSlice_append (ws : List (BitVec 64)) (lo a b : Nat) :
    pairsSlice ws lo (a + b) = pairsSlice ws lo a ++ pairsSlice ws (lo + a) b := by
  apply List.ext_getElem
  · simp [pairsSlice]
  · intro i hi1 hi2
    simp only [pairsSlice, List.length_map, List.length_range] at hi1
    by_cases h : i < a
    · rw [List.getElem_append_left (by simp [pairsSlice]; exact h)]
      simp [pairsSlice]
    · rw [List.getElem_append_right (by simp [pairsSlice]; omega)]
      simp only [pairsSlice, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range]
      congr 1; omega

theorem pairsSlice_ext {ws1 ws2 : List (BitVec 64)} {lo1 lo2 len : Nat}
    (h : ∀ k, k < len → pairAt ws1 (lo1 + k) = pairAt ws2 (lo2 + k)) :
    pairsSlice ws1 lo1 len = pairsSlice ws2 lo2 len := by
  apply List.ext_getElem
  · simp [pairsSlice]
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
  have hk' : lo2 - lo1 + k < len1 := by omega
  have hg := congrArg (fun l => l[lo2 - lo1 + k]?) heq
  rw [List.getElem?_eq_getElem (by rw [pairsSlice_length]; exact hk'),
      List.getElem?_eq_getElem (by rw [pairsSlice_length]; exact hk')] at hg
  simp only [Option.some.injEq, pairsSlice_getElem,
    show lo1 + (lo2 - lo1 + k) = lo2 + k by omega] at hg
  exact hg

theorem mem_pairsSlice_iff {ws : List (BitVec 64)} {lo len : Nat} {d : Nat × Nat} :
    d ∈ pairsSlice ws lo len ↔ ∃ k, k < len ∧ pairAt ws (lo + k) = d := by
  simp [pairsSlice]

theorem pairAt_set_two_eq {ds : List (BitVec 64)} {d : Nat} {v0 v1 : BitVec 64}
    (hd : 2 * d + 1 < ds.length) :
    pairAt ((ds.set (2 * d) v0).set (2 * d + 1) v1) d = (v0.toNat, v1.toNat) := by
  unfold pairAt
  rw [getD0_set_ne (ds.set (2 * d) v0) (2 * d + 1) (2 * d) v1 (by omega),
      getD0_set_self ds (2 * d) v0 (by omega),
      getD0_set_self (ds.set (2 * d) v0) (2 * d + 1) v1 (by rw [List.length_set]; omega)]

theorem pairAt_set_two_ne {ds : List (BitVec 64)} {d j : Nat} {v0 v1 : BitVec 64}
    (hne : j ≠ d) :
    pairAt ((ds.set (2 * d) v0).set (2 * d + 1) v1) j = pairAt ds j := by
  unfold pairAt
  rw [getD0_set_ne (ds.set (2 * d) v0) (2 * d + 1) (2 * j) v1 (by omega),
      getD0_set_ne ds (2 * d) (2 * j) v0 (by omega),
      getD0_set_ne (ds.set (2 * d) v0) (2 * d + 1) (2 * j + 1) v1 (by omega),
      getD0_set_ne ds (2 * d) (2 * j + 1) v0 (by omega)]

theorem pairsInBounds_append {w : Nat} {xs ys : List (Nat × Nat)} :
    PairsInBounds w (xs ++ ys) ↔ PairsInBounds w xs ∧ PairsInBounds w ys := by
  unfold PairsInBounds
  constructor
  · intro h; exact ⟨fun d hd => h d (List.mem_append_left _ hd),
      fun d hd => h d (List.mem_append_right _ hd)⟩
  · rintro ⟨h1, h2⟩ d hd
    rcases List.mem_append.mp hd with hm | hm
    · exact h1 d hm
    · exact h2 d hm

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
  exact mem_pairsSlice_iff.mpr ⟨lo2 - lo1 + k, by omega, by congr 1; omega⟩

theorem noAdjDupSlices_step {wire : ByteArray} {ws : List (BitVec 64)} {i n : Nat}
    (hi : i + 1 < n) :
    noAdjDupSlices wire (pairsSlice ws i (n - i)) =
      ((wireSlice wire (pairAt ws i) != wireSlice wire (pairAt ws (i + 1))) &&
        noAdjDupSlices wire (pairsSlice ws (i + 1) (n - (i + 1)))) := by
  have h1 : n - i = (n - (i + 1)) + 1 := by omega
  have h2 : n - (i + 1) = (n - (i + 2)) + 1 := by omega
  rw [h1, pairsSlice_cons]
  conv => lhs; rw [h2, pairsSlice_cons]
  simp only [noAdjDupSlices]
  rw [← pairsSlice_cons, ← h2]

theorem hasNoDupsB_of_length_le_one {α : Type} [BEq α] :
    ∀ (xs : List α), xs.length ≤ 1 → hasNoDupsB xs = true
  | [], _ => rfl
  | [_], _ => by simp [hasNoDupsB]
  | _ :: _ :: _, h => by simp at h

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

/-! ## 3. WP Proofs for `bare_slice_le` and `bare_slice_eq` (`<= std3`) -/

theorem bare_slice_le_wp (Γ : Env) :
    ∀ xs m Q X, sliceLeSpec xs m Q X → Func.wp Γ bare_slice_le_body xs m Q X := by
  rintro ⟨wire, off1, len1, off2, len2, ⟨⟩⟩ mem Q X ⟨wbs, R, hm, hfit, h1, h2, hQ⟩
  unfold Func.wp bare_slice_le_body
  wp_unfold
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hlt' : len1.toNat < len2.toNat := by
      simp only [BitVec.ult] at hlt; exact of_decide_eq_true hlt
    have hs : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) = true := by
      simp [sliceLe, hlt']
    simpa [hs] using hQ
  · have hge' : ¬ (len1.toNat < len2.toNat) := by
      simp only [BitVec.ult] at hge; exact of_decide_eq_false hge
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · have hgt' : len1.toNat > len2.toNat := by
        simp only [BitVec.ult] at hgt; exact of_decide_eq_true hgt
      have hs : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) = false := by
        simp [sliceLe, hge', hgt']
      simpa [hs] using hQ
    · have hle' : ¬ (len2.toNat < len1.toNat) := by
        simp only [BitVec.ult] at hle; exact of_decide_eq_false hle
      have hlenEq : len1.toNat = len2.toNat := by omega
      have hSliceEq : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
          lexBytesLe ((wbs.drop off1.toNat).take len1.toNat)
            ((wbs.drop off2.toNat).take len1.toNat) := by
        unfold sliceLe
        dsimp only
        rw [hlenEq]
        simp only [Nat.lt_irrefl, gt_iff_lt, ↓reduceIte,
          wireSlice_toList_eq (by omega : off1.toNat + len2.toNat ≤ wbs.length),
          wireSlice_toList_eq h2]
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ len1.toNat ∧
          sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
            lexBytesLe ((wbs.drop (off1.toNat + i.toNat)).take (len1.toNat - i.toNat))
              ((wbs.drop (off2.toNat + i.toNat)).take (len1.toNat - i.toNat)))
        (fun (i, ()) _ => len1.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
      · exact hJ _ mem ⟨rfl, Nat.zero_le _, by simpa using hSliceEq⟩
      · rcases hinv with ⟨rfl, hiLe, hEq⟩
        wp_unfold
        refine ⟨fun hlt => ?_, fun hge2 => ?_⟩
        · have hiLt : i.toNat < len1.toNat := by
            simp only [BitVec.ult] at hlt; exact of_decide_eq_true hlt
          have haIdx : (off1 + i).toNat = off1.toNat + i.toNat := by bv_omega
          have hbIdx : (off2 + i).toNat = off2.toNat + i.toNat := by bv_omega
          have h64 : wbs.length ≤ 2 ^ 64 := by omega
          refine load_bytes_step wire (off1.toNat + i.toNat) (by omega) h64
            (by framecalc using hm) (by bv_omega) ?_
          refine load_bytes_step wire (off2.toNat + i.toNat) (by omega) h64
            (by framecalc using hm) (by bv_omega) ?_
          have haNat : (BitVec.setWidth 64 (BitVec.ofNat 8
              (wbs[off1.toNat + i.toNat]'(by omega)).toNat)).toNat =
              (wbs[off1.toNat + i.toNat]'(by omega)).toNat := by
            have hlt8 := (wbs[off1.toNat + i.toNat]'(by omega)).toNat_lt
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8,
              Nat.mod_eq_of_lt (by omega)]
          have hbNat : (BitVec.setWidth 64 (BitVec.ofNat 8
              (wbs[off2.toNat + i.toNat]'(by omega)).toNat)).toNat =
              (wbs[off2.toNat + i.toNat]'(by omega)).toNat := by
            have hlt8 := (wbs[off2.toNat + i.toNat]'(by omega)).toNat_lt
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8,
              Nat.mod_eq_of_lt (by omega)]
          have hstep := lexBytesLe_step (wbs := wbs) (off1 := off1.toNat) (off2 := off2.toNat)
            hiLt h1 (by omega)
          refine ⟨fun hab => ?_, fun hnab => ?_⟩
          · have hab' : (wbs[off1.toNat + i.toNat]'(by omega)).toNat <
                (wbs[off2.toNat + i.toNat]'(by omega)).toNat := by
              simp only [BitVec.ult, haNat, hbNat] at hab; exact of_decide_eq_true hab
            have ht : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
                true := by rw [hEq, hstep]; simp [hab']
            simpa [ht] using hQ
          · have hnab' : ¬ ((wbs[off1.toNat + i.toNat]'(by omega)).toNat <
                (wbs[off2.toNat + i.toNat]'(by omega)).toNat) := by
              simp only [BitVec.ult, haNat, hbNat] at hnab; exact of_decide_eq_false hnab
            refine ⟨fun hba => ?_, fun hnba => ?_⟩
            · have hba' : (wbs[off2.toNat + i.toNat]'(by omega)).toNat <
                  (wbs[off1.toNat + i.toNat]'(by omega)).toNat := by
                simp only [BitVec.ult, haNat, hbNat] at hba; exact of_decide_eq_true hba
              have hf : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
                  false := by rw [hEq, hstep]; simp [hnab', show _ > _ from hba']
              simpa [hf] using hQ
            · have hnba' : ¬ ((wbs[off2.toNat + i.toNat]'(by omega)).toNat <
                  (wbs[off1.toNat + i.toNat]'(by omega)).toNat) := by
                simp only [BitVec.ult, haNat, hbNat] at hnba; exact of_decide_eq_false hnba
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
              refine ih (i + 1#64, ()) ml (by dsimp only; rw [hi1]; omega)
                ⟨rfl, by rw [hi1]; omega, ?_⟩
              rw [hEq, hstep, hi1]
              simp only [hnab', show ¬ ((wbs[off1.toNat + i.toNat]'(by omega)).toNat >
                (wbs[off2.toNat + i.toNat]'(by omega)).toNat) by omega, ↓reduceIte]
        · have hiEq : i.toNat = len1.toNat := by
            simp only [BitVec.ult] at hge2; have := of_decide_eq_false hge2; omega
          have ht : sliceLe (toBA wbs) (off1.toNat, len1.toNat) (off2.toNat, len2.toNat) =
              true := by rw [hEq, hiEq, Nat.sub_self]; rfl
          simpa [ht] using hQ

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
    simpa [hf] using hQ
  · subst heq
    refine wp_loop_inv (ts := [i64])
      (fun (i, ()) ml =>
        ml = mem ∧ ∃ hiLe : i.toNat ≤ len1.toNat,
        ∀ j, (hj : j < i.toNat) → wbs[off1.toNat + j]'(by omega) = wbs[off2.toNat + j]'(by omega))
      (fun (i, ()) _ => len1.toNat - i.toNat)
      (fun J hJ => ?_) (fun J (i, ()) ml hinv ih => ?_)
    · exact hJ (0#64, ()) mem ⟨rfl, Nat.zero_le _, fun _ hj => by simp at hj⟩
    · rcases hinv with ⟨rfl, hiLe, hpref⟩
      wp_unfold
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hiLt : i.toNat < len1.toNat := by
          simp only [BitVec.ult] at hlt; exact of_decide_eq_true hlt
        have h64 : wbs.length ≤ 2 ^ 64 := by omega
        refine load_bytes_step wire (off1.toNat + i.toNat) (by omega) h64
          (by framecalc using hm) (by bv_omega) ?_
        refine load_bytes_step wire (off2.toNat + i.toNat) (by omega) h64
          (by framecalc using hm) (by bv_omega) ?_
        refine ⟨fun hne => ?_, fun heq => ?_⟩
        · have hbne : wbs[off1.toNat + i.toNat]'(by omega) ≠
              wbs[off2.toNat + i.toNat]'(by omega) := fun h => by
            apply hne; rw [h]
          have hf : (wireSlice (toBA wbs) (off1.toNat, len1.toNat) ==
              wireSlice (toBA wbs) (off2.toNat, len1.toNat)) = false := by
            apply beq_false_of_ne
            intro hws
            exact hbne (((wireSlice_eq_iff_forall h1 h2).mp hws).2 i.toNat hiLt)
          simpa [hf] using hQ
        · have hbeq : wbs[off1.toNat + i.toNat]'(by omega) =
              wbs[off2.toNat + i.toNat]'(by omega) := by
            apply UInt8.toNat.inj
            have htn := congrArg BitVec.toNat heq
            have hlt1 := (wbs[off1.toNat + i.toNat]'(by omega)).toNat_lt
            have hlt2 := (wbs[off2.toNat + i.toNat]'(by omega)).toNat_lt
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
            exact htn
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by bv_omega
          refine ih (i + 1#64, ()) ml (by dsimp only; rw [hi1]; omega)
            ⟨rfl, by rw [hi1]; omega, fun j hj => ?_⟩
          rw [hi1] at hj
          by_cases hji : j < i.toNat
          · exact hpref j hji
          · have hje : j = i.toNat := by omega
            subst hje; exact hbeq
      · have hiEq : i.toNat = len1.toNat := by
          simp only [BitVec.ult] at hge; have := of_decide_eq_false hge; omega
        have ht : (wireSlice (toBA wbs) (off1.toNat, len1.toNat) ==
            wireSlice (toBA wbs) (off2.toNat, len1.toNat)) = true := by
          apply beq_iff_eq.mpr
          exact (wireSlice_eq_iff_forall h1 h2).mpr ⟨rfl, fun j hj => hpref j (by omega)⟩
        simpa [ht] using hQ

/-! ## 4. WP Proof for `bare_copy_pairs` (`<= std3`) -/

private theorem bv64_mul8_double (x : BitVec 64) :
    (x + x) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem bv64_mul8_double_add1 (x : BitVec 64) :
    (x + x + 1) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 1)) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem bv64_mul8_double_add2 (x : BitVec 64) :
    (x + x + 2) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 2)) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem bv64_mul8_double_add3 (x : BitVec 64) :
    (x + x + 3) * 8 = BitVec.ofNat 64 (8 * (2 * x.toNat + 3)) := by
  apply BitVec.eq_of_toNat_eq; bv_omega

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
  · have hrem : (srcEnd - srcI).toNat = srcEnd.toNat - srcI.toNat := by bv_omega
    exact hJ (srcI, dstI, srcEnd - srcI, ()) mem
      ⟨ds, by framecalc using hm, rfl, Nat.le_refl _, by omega, by omega, rfl,
       by simp [pairsSlice_zero]⟩
  · rcases hinv with ⟨ds', hml, hds'Len, hsi, hsrem, hdEq, hpref, hcop⟩
    wp_unfold
    refine ⟨fun hgt => ?_, fun hle0 => ?_⟩
    · have hremPos : 0 < rem.toNat := by
        simp only [BitVec.ult] at hgt; exact of_decide_eq_true hgt
      have hsLt : s.toNat < cap := by omega
      have hdLt : d.toNat < cap := by omega
      have hs2 : 2 * s.toNat < ss.length := by omega
      have hs21 : 2 * s.toNat + 1 < ss.length := by omega
      have hd2 : 2 * d.toNat < ds'.length := by omega
      have hd21 : 2 * d.toNat + 1 < ds'.length := by omega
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
      have hs1 : (s + 1#64).toNat = s.toNat + 1 := by bv_omega
      have hd1 : (d + 1#64).toNat = d.toNat + 1 := by bv_omega
      have hr1 : (rem - 1#64).toNat = rem.toNat - 1 := by bv_omega
      let ds'' := (ds'.set (2 * d.toNat) (ss[2 * s.toNat]'hs2)).set
        (2 * d.toNat + 1) (ss[2 * s.toNat + 1]'hs21)
      have hds''Len : ds''.length = ds.length := by
        simp only [ds'', List.length_set, hds'Len]
      refine ih (s + 1#64, d + 1#64, rem - 1#64, ()) ml2 (by dsimp only; rw [hr1]; omega)
        ⟨ds'', by dsimp only [ml2]; framecalc using hml2, hds''Len, by rw [hs1]; omega,
         by rw [hs1, hr1]; omega, by rw [hd1, hs1]; omega, ?_, ?_⟩
      · rw [← hpref]
        apply pairsSlice_ext
        intro k hk
        exact pairAt_set_two_ne (by omega)
      · rw [hs1, show s.toNat + 1 - srcI.toNat = (s.toNat - srcI.toNat) + 1 by omega,
          pairsSlice_succ, pairsSlice_succ]
        congr 1
        · rw [← hcop]
          apply pairsSlice_ext
          intro k hk
          exact pairAt_set_two_ne (by omega)
        · congr 1
          rw [show dstI.toNat + (s.toNat - srcI.toNat) = d.toNat by omega,
              show srcI.toNat + (s.toNat - srcI.toNat) = s.toNat by omega]
          rw [pairAt_set_two_eq hd21]
          unfold pairAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs2, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs21, Option.getD_some]
    · have hrem0 : rem.toNat = 0 := by
        simp only [BitVec.ult] at hle0
        have := of_decide_eq_false hle0
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        omega
      have hsEnd : s.toNat = srcEnd.toNat := by omega
      have hdRes : d = dstI + (srcEnd - srcI) := by
        apply BitVec.eq_of_toNat_eq
        have hsub : (srcEnd - srcI).toNat = srcEnd.toNat - srcI.toNat := by bv_omega
        rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hsEnd] at hcop
      rw [hdRes]
      exact hQ ds' ml hds'Len hpref hcop (by framecalc using hml)

/-! ## 5. WP Proof for `bare_merge_run` (`<= std3`) -/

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
    rw [show o + 1 - lo = (o - lo) + 1 by omega, pairsSlice_succ, hprefO,
      show lo + (o - lo) = o by omega, hsetO]
  have hPeq : pairsSlice ss lo (p + 1 - lo) = pairsSlice ss lo (p - lo) ++ [pairAt ss p] := by
    rw [show p + 1 - lo = (p - lo) + 1 by omega, pairsSlice_succ, show lo + (p - lo) = p by omega]
  have hpMem : pairAt ss p ∈ pairsSlice ss p (mid - p) :=
    mem_pairsSlice_iff.mpr ⟨0, by omega, by simp⟩
  have hqMem : pairAt ss q ∈ pairsSlice ss q (hi - q) :=
    mem_pairsSlice_iff.mpr ⟨0, by omega, by simp⟩
  have hpLeNext : ∀ y ∈ pairsSlice ss (p + 1) (mid - (p + 1)),
      sliceLe (toBA wbs) (pairAt ss p) y = true := by
    intro y hy
    rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
    have hpIdx : p - lo < (pairsSlice ss lo (mid - lo)).length := by
      rw [pairsSlice_length]; omega
    have hyIdx : p + 1 + k - lo < (pairsSlice ss lo (mid - lo)).length := by
      rw [pairsSlice_length]; omega
    have hlt := List.pairwise_iff_getElem.mp hpw1 (p - lo) (p + 1 + k - lo) hpIdx hyIdx (by omega)
    simpa only [pairsSlice_getElem, show lo + (p - lo) = p by omega,
      show lo + (p + 1 + k - lo) = p + 1 + k by omega] using hlt
  have hqLeRest : ∀ y ∈ pairsSlice ss q (hi - q),
      sliceLe (toBA wbs) (pairAt ss p) y = true := by
    intro y hy
    rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
    cases k with
    | zero => simpa using hcmp
    | succ k' =>
      have hqIdx : q - mid < (pairsSlice ss mid (hi - mid)).length := by
        rw [pairsSlice_length]; omega
      have hyIdx : q + (k' + 1) - mid < (pairsSlice ss mid (hi - mid)).length := by
        rw [pairsSlice_length]; omega
      have hqy := List.pairwise_iff_getElem.mp hpw2 (q - mid) (q + (k' + 1) - mid)
        hqIdx hyIdx (by omega)
      simp only [pairsSlice_getElem, show mid + (q - mid) = q by omega,
        show mid + (q + (k' + 1) - mid) = q + (k' + 1) by omega] at hqy
      have hbdP := hbd (pairAt ss p) (mem_pairsSlice_iff.mpr ⟨p - lo, by omega, by congr 1; omega⟩)
      have hbdQ := hbd (pairAt ss q) (mem_pairsSlice_iff.mpr ⟨q - lo, by omega, by congr 1; omega⟩)
      have hbdY := hbd (pairAt ss (q + (k' + 1)))
        (mem_pairsSlice_iff.mpr ⟨q + (k' + 1) - lo, by omega, by congr 1; omega⟩)
      exact sliceLe_trans (wire := toBA wbs) hbdP hbdQ hbdY hcmp hqy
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
        exact mem_pairsSlice_iff.mpr ⟨k + 1, by omega, by congr 1; omega⟩)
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
  have hbdP := hbd (pairAt ss p) (mem_pairsSlice_iff.mpr ⟨p - lo, by omega, by congr 1; omega⟩)
  have hbdQ := hbd (pairAt ss q) (mem_pairsSlice_iff.mpr ⟨q - lo, by omega, by congr 1; omega⟩)
  have hqp : sliceLe (toBA wbs) (pairAt ss q) (pairAt ss p) = true := by
    rcases sliceLe_total (wire := toBA wbs) hbdP hbdQ with h | h
    · rw [h] at hcmp; cases hcmp
    · exact h
  have hOeq : pairsSlice ds'' lo (o + 1 - lo) = pairsSlice ds' lo (o - lo) ++ [pairAt ss q] := by
    rw [show o + 1 - lo = (o - lo) + 1 by omega, pairsSlice_succ, hprefO,
      show lo + (o - lo) = o by omega, hsetO]
  have hQeq : pairsSlice ss mid (q + 1 - mid) = pairsSlice ss mid (q - mid) ++ [pairAt ss q] := by
    rw [show q + 1 - mid = (q - mid) + 1 by omega, pairsSlice_succ,
      show mid + (q - mid) = q by omega]
  have hqMem : pairAt ss q ∈ pairsSlice ss q (hi - q) :=
    mem_pairsSlice_iff.mpr ⟨0, by omega, by simp⟩
  have hqLeNext : ∀ y ∈ pairsSlice ss (q + 1) (hi - (q + 1)),
      sliceLe (toBA wbs) (pairAt ss q) y = true := by
    intro y hy
    rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
    have hqIdx : q - mid < (pairsSlice ss mid (hi - mid)).length := by
      rw [pairsSlice_length]; omega
    have hyIdx : q + 1 + k - mid < (pairsSlice ss mid (hi - mid)).length := by
      rw [pairsSlice_length]; omega
    have hlt := List.pairwise_iff_getElem.mp hpw2 (q - mid) (q + 1 + k - mid) hqIdx hyIdx (by omega)
    simpa only [pairsSlice_getElem, show mid + (q - mid) = q by omega,
      show mid + (q + 1 + k - mid) = q + 1 + k by omega] using hlt
  have hqLePRest : ∀ y ∈ pairsSlice ss p (mid - p),
      sliceLe (toBA wbs) (pairAt ss q) y = true := by
    intro y hy
    rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
    cases k with
    | zero => simpa using hqp
    | succ k' =>
      have hpIdx : p - lo < (pairsSlice ss lo (mid - lo)).length := by
        rw [pairsSlice_length]; omega
      have hyIdx : p + (k' + 1) - lo < (pairsSlice ss lo (mid - lo)).length := by
        rw [pairsSlice_length]; omega
      have hpy := List.pairwise_iff_getElem.mp hpw1 (p - lo) (p + (k' + 1) - lo)
        hpIdx hyIdx (by omega)
      simp only [pairsSlice_getElem, show lo + (p - lo) = p by omega,
        show lo + (p + (k' + 1) - lo) = p + (k' + 1) by omega] at hpy
      have hbdY := hbd (pairAt ss (p + (k' + 1)))
        (mem_pairsSlice_iff.mpr ⟨p + (k' + 1) - lo, by omega, by congr 1; omega⟩)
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
    · simp only [List.mem_singleton] at hx2; subst hx2; exact hqLePRest y hy
  · intro x hx y hy
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hleQ x hx1 y (by
        rcases mem_pairsSlice_iff.mp hy with ⟨k, hk, rfl⟩
        exact mem_pairsSlice_iff.mpr ⟨k + 1, by omega, by congr 1; omega⟩)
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
    have h1 := pairsSlice_subrange_eq hpref2 (lo2 := 0) (len2 := lo) (Nat.zero_le _) (by omega)
    have h2 := pairsSlice_subrange_eq hpref1 (lo2 := 0) (len2 := lo) (Nat.zero_le _) (by omega)
    exact h1.trans h2
  have hseg0 : pairsSlice ds2 lo (o - lo) = pairsSlice ds' lo (o - lo) := by
    have h1 := pairsSlice_subrange_eq hpref2 (lo2 := lo) (len2 := o - lo)
      (Nat.zero_le _) (by omega)
    have h2 := pairsSlice_subrange_eq hpref1 (lo2 := lo) (len2 := o - lo)
      (Nat.zero_le _) (by omega)
    exact h1.trans h2
  have hseg1 : pairsSlice ds2 o (mid - p) = pairsSlice ss p (mid - p) := by
    have h1 := pairsSlice_subrange_eq hpref2 (lo2 := o) (len2 := mid - p)
      (Nat.zero_le _) (by omega)
    exact h1.trans hcop1
  have hsplit : pairsSlice ds2 lo (hi - lo) =
      (pairsSlice ds' lo (o - lo) ++ pairsSlice ss p (mid - p)) ++ pairsSlice ss q (hi - q) := by
    rw [show hi - lo = ((o - lo) + (mid - p)) + (hi - q) by omega,
        pairsSlice_append, pairsSlice_append,
        show lo + (o - lo) = o by omega,
        show lo + ((o - lo) + (mid - p)) = o1 by omega,
        hseg0, hseg1, hcop2]
  have hssSplit : pairsSlice ss lo (hi - lo) =
      (pairsSlice ss lo (p - lo) ++ pairsSlice ss p (mid - p)) ++
      (pairsSlice ss mid (q - mid) ++ pairsSlice ss q (hi - q)) := by
    rw [show hi - lo = (mid - lo) + (hi - mid) by omega, pairsSlice_append,
        show lo + (mid - lo) = mid by omega,
        show mid - lo = (p - lo) + (mid - p) by omega, pairsSlice_append,
        show lo + (p - lo) = p by omega,
        show hi - mid = (q - mid) + (hi - q) by omega, pairsSlice_append,
        show mid + (q - mid) = q by omega]
  have hpwP : (pairsSlice ss p (mid - p)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true) := by
    rw [show mid - lo = (p - lo) + (mid - p) by omega, pairsSlice_append,
        show lo + (p - lo) = p by omega, List.pairwise_append] at hpw1
    exact hpw1.2.1
  have hpwQ : (pairsSlice ss q (hi - q)).Pairwise (fun a b => sliceLe (toBA wbs) a b = true) := by
    rw [show hi - mid = (q - mid) + (hi - q) by omega, pairsSlice_append,
        show mid + (q - mid) = q by omega, List.pairwise_append] at hpw2
    exact hpw2.2.1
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
  · exact hJ (lo, mid, lo, ()) mem ⟨ds, by framecalc using hm, rfl, Nat.le_refl _, h1,
      Nat.le_refl _, h2, by omega, rfl, by simp [pairsSlice_zero], by simp [pairsSlice_zero],
      by simp [pairsSlice_zero], by simp [pairsSlice_zero]⟩
  · rcases hinv with ⟨ds', hml, hds'Len, hloP, hpMid, hmidQ, hqHi, hoEq, hpreLo,
      hperm, hpwO, hleP, hleQ⟩
    wp_unfold
    rintro ⟨Jexit, ⟨⟩⟩ ⟨hJexit, ⟨⟩⟩
    have hexit : p.toNat = mid.toNat ∨ q.toNat = hi.toNat → Jexit () ml := by
      intro hdone
      refine hJexit () ml ?_
      wp_unfold
      refine call_copy_pairs hCPY (R := bytes wire wbs ⋆ R) (by framecalc using hml)
        hss (by omega) hpMid (by omega) (by omega) hcap ?_
      intro ds1 m1 hds1Len hpref1 hcop1 hm1
      wp_unfold
      have ho1Eq : (o + (mid - p)).toNat = o.toNat + (mid.toNat - p.toNat) := by
        have hsub : (mid - p).toNat = mid.toNat - p.toNat := by bv_omega
        rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]
      refine call_copy_pairs hCPY (R := bytes wire wbs ⋆ R) (by framecalc using hm1)
        hss (by omega) hqHi h3 (by rw [ho1Eq]; omega) hcap ?_
      intro ds2 m2 hds2Len hpref2 hcop2 hm2
      wp_unfold
      obtain ⟨hfinPre, hfinPerm, hfinPw⟩ := merge_finish hloP hpMid hmidQ hqHi hdone hoEq ho1Eq
        hpw1 hpw2 hperm hpwO hleP hleQ hpref1 hcop1 hpref2 hcop2
      exact hQ ds2 m2 (by omega) (hfinPre.trans hpreLo) hfinPerm hfinPw (by framecalc using hm2)
    wp_unfold
    refine ⟨fun hpLt => ?_, fun hpGe => ?_⟩
    · have hpLt' : p.toNat < mid.toNat := by
        simp only [BitVec.ult] at hpLt; exact of_decide_eq_true hpLt
      refine ⟨fun hqLt => ?_, fun hqGe => ?_⟩
      · have hqLt' : q.toNat < hi.toNat := by
          simp only [BitVec.ult] at hqLt; exact of_decide_eq_true hqLt
        have hp2 : 2 * p.toNat < ss.length := by omega
        have hp21 : 2 * p.toNat + 1 < ss.length := by omega
        have hq2 : 2 * q.toNat < ss.length := by omega
        have hq21 : 2 * q.toNat + 1 < ss.length := by omega
        have ho2 : 2 * o.toNat < ds'.length := by omega
        have ho21 : 2 * o.toNat + 1 < ds'.length := by omega
        have hmlS : (array64 src ss ⋆ (bytes wire wbs ⋆ array64 dst ds' ⋆ R)) ml := by
          framecalc using hml
        have hmlD : (array64 dst ds' ⋆ (bytes wire wbs ⋆ array64 src ss ⋆ R)) ml := by
          framecalc using hml
        refine load_array64_step src (2 * p.toNat) hp2 hmlS
          (by rw [bv64_mul8_double]) ?_
        refine load_array64_step src (2 * p.toNat + 1) hp21 hmlS
          (by rw [bv64_mul8_double_add1]) ?_
        refine load_array64_step src (2 * q.toNat) hq2 hmlS
          (by rw [bv64_mul8_double]) ?_
        refine load_array64_step src (2 * q.toNat + 1) hq21 hmlS
          (by rw [bv64_mul8_double_add1]) ?_
        have hpAt : ((ss[2 * p.toNat]'hp2).toNat, (ss[2 * p.toNat + 1]'hp21).toNat) =
            pairAt ss p.toNat := by
          unfold pairAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp21, Option.getD_some]
        have hqAt : ((ss[2 * q.toNat]'hq2).toNat, (ss[2 * q.toNat + 1]'hq21).toNat) =
            pairAt ss q.toNat := by
          unfold pairAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq2, Option.getD_some,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq21, Option.getD_some]
        have hbdP : (ss[2 * p.toNat]'hp2).toNat + (ss[2 * p.toNat + 1]'hp21).toNat ≤
            wbs.length := by
          have h := hbd (pairAt ss p.toNat)
            (mem_pairsSlice_iff.mpr ⟨p.toNat - lo.toNat, by omega, by congr 1; omega⟩)
          rw [← hpAt] at h; exact h
        have hbdQ : (ss[2 * q.toNat]'hq2).toNat + (ss[2 * q.toNat + 1]'hq21).toNat ≤
            wbs.length := by
          have h := hbd (pairAt ss q.toNat)
            (mem_pairsSlice_iff.mpr ⟨q.toNat - lo.toNat, by omega, by congr 1; omega⟩)
          rw [← hqAt] at h; exact h
        rintro ⟨Jjoin, ⟨⟩⟩ ⟨hJjoin, ⟨⟩⟩
        refine call_slice_le hSLE (R := array64 src ss ⋆ array64 dst ds' ⋆ R)
          (by framecalc using hml) hfit hbdP hbdQ ?_
        wp_unfold
        have ho1 : (o + 1#64).toNat = o.toNat + 1 := by bv_omega
        have haddrO0 : dst + (o + o) * 8 = dst + BitVec.ofNat 64 (8 * (2 * o.toNat)) := by
          rw [bv64_mul8_double]
        have haddrO1 : dst + (o + o + 1) * 8 = dst + BitVec.ofNat 64 (8 * (2 * o.toNat + 1)) := by
          rw [bv64_mul8_double_add1]
        cases hcmp : sliceLe (toBA wbs) (pairAt ss p.toNat) (pairAt ss q.toNat)
        · rw [hpAt, hqAt, hcmp]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
          obtain ⟨hok0, hml1⟩ := store_array64 (ss[2 * q.toNat]'hq2) ho2 hmlD
          rw [← haddrO0] at hok0 hml1
          refine ⟨hok0, ?_⟩
          obtain ⟨hok1, hml2⟩ := store_array64 (ss[2 * q.toNat + 1]'hq21)
            (by rw [List.length_set]; exact ho21) hml1
          rw [← haddrO1] at hok1 hml2
          refine ⟨hok1, ?_⟩
          let ml2 := storeMem (storeMem ml i64 (dst + (o + o) * 8) (ss[2 * q.toNat]'hq2))
            i64 (dst + (o + o + 1) * 8) (ss[2 * q.toNat + 1]'hq21)
          have hq1 : (q + 1#64).toNat = q.toNat + 1 := by bv_omega
          refine hJjoin (p, q + 1#64, ()) ml2 ?_; wp_unfold
          let ds'' := (ds'.set (2 * o.toNat) (ss[2 * q.toNat]'hq2)).set
            (2 * o.toNat + 1) (ss[2 * q.toNat + 1]'hq21)
          have hds''Len : ds''.length = ds.length := by
            simp only [ds'', List.length_set, hds'Len]
          have hpreLo' : pairsSlice ds'' 0 lo.toNat = pairsSlice ds 0 lo.toNat := by
            rw [← hpreLo]; apply pairsSlice_ext; intro k hk
            exact pairAt_set_two_ne (by omega)
          have hpreO' : pairsSlice ds'' lo.toNat (o.toNat - lo.toNat) =
              pairsSlice ds' lo.toNat (o.toNat - lo.toNat) := by
            apply pairsSlice_ext; intro k hk
            exact pairAt_set_two_ne (by omega)
          have hsetO' : pairAt ds'' o.toNat = pairAt ss q.toNat := by
            rw [pairAt_set_two_eq ho21, hqAt]
          obtain ⟨hperm', hpwO', hleP', hleQ'⟩ := merge_step_right hloP hpLt' hmidQ hqLt' hoEq
            hbd hpw1 hpw2 hperm hpwO hleP hleQ hcmp hpreO' hsetO'
          refine ih (p, q + 1#64, o + 1#64, ()) ml2 (by dsimp only; rw [hq1]; omega)
            ⟨ds'', by dsimp only [ml2]; framecalc using hml2, hds''Len, hloP, hpMid,
             by rw [hq1]; omega, by rw [hq1]; omega, by rw [ho1, hq1]; omega, hpreLo',
             by rw [ho1, hq1]; exact hperm', by rw [ho1]; exact hpwO',
             by rw [ho1]; exact hleP', by rw [ho1, hq1]; exact hleQ'⟩
        · rw [hpAt, hqAt, hcmp]
          simp only [↓reduceIte]
          refine ⟨fun _ => ?_, fun heq => by cases heq⟩
          obtain ⟨hok0, hml1⟩ := store_array64 (ss[2 * p.toNat]'hp2) ho2 hmlD
          rw [← haddrO0] at hok0 hml1
          refine ⟨hok0, ?_⟩
          obtain ⟨hok1, hml2⟩ := store_array64 (ss[2 * p.toNat + 1]'hp21)
            (by rw [List.length_set]; exact ho21) hml1
          rw [← haddrO1] at hok1 hml2
          refine ⟨hok1, ?_⟩
          let ml2 := storeMem (storeMem ml i64 (dst + (o + o) * 8) (ss[2 * p.toNat]'hp2))
            i64 (dst + (o + o + 1) * 8) (ss[2 * p.toNat + 1]'hp21)
          have hp1 : (p + 1#64).toNat = p.toNat + 1 := by bv_omega
          refine hJjoin (p + 1#64, q, ()) ml2 ?_; wp_unfold
          let ds'' := (ds'.set (2 * o.toNat) (ss[2 * p.toNat]'hp2)).set
            (2 * o.toNat + 1) (ss[2 * p.toNat + 1]'hp21)
          have hds''Len : ds''.length = ds.length := by
            simp only [ds'', List.length_set, hds'Len]
          have hpreLo' : pairsSlice ds'' 0 lo.toNat = pairsSlice ds 0 lo.toNat := by
            rw [← hpreLo]; apply pairsSlice_ext; intro k hk
            exact pairAt_set_two_ne (by omega)
          have hpreO' : pairsSlice ds'' lo.toNat (o.toNat - lo.toNat) =
              pairsSlice ds' lo.toNat (o.toNat - lo.toNat) := by
            apply pairsSlice_ext; intro k hk
            exact pairAt_set_two_ne (by omega)
          have hsetO' : pairAt ds'' o.toNat = pairAt ss p.toNat := by
            rw [pairAt_set_two_eq ho21, hpAt]
          obtain ⟨hperm', hpwO', hleP', hleQ'⟩ := merge_step_left hloP hpLt' hmidQ hqLt' hoEq
            hbd hpw1 hpw2 hperm hpwO hleP hleQ hcmp hpreO' hsetO'
          refine ih (p + 1#64, q, o + 1#64, ()) ml2 (by dsimp only; rw [hp1]; omega)
            ⟨ds'', by dsimp only [ml2]; framecalc using hml2, hds''Len, by rw [hp1]; omega,
             by rw [hp1]; omega, hmidQ, hqHi, by rw [ho1, hp1]; omega, hpreLo',
             by rw [ho1, hp1]; exact hperm', by rw [ho1]; exact hpwO',
             by rw [ho1, hp1]; exact hleP', by rw [ho1]; exact hleQ'⟩
      · have hqEq : q.toNat = hi.toNat := by
          simp only [BitVec.ult] at hqGe; have := of_decide_eq_false hqGe; omega
        exact hexit (Or.inr hqEq)
    · have hpEq : p.toNat = mid.toNat := by
        simp only [BitVec.ult] at hpGe; have := of_decide_eq_false hpGe; omega
      exact hexit (Or.inl hpEq)

/-! ## 6. WP Proof for `bare_merge_pass` (`<= std3`) -/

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
  · exact hJ _ mem ⟨ds, 0, by framecalc using hm, rfl, by simp, by simp [pairsSlice_zero],
      fun _ hk => by omega⟩
  · rcases hinv with ⟨ds', j, hml, hds'Len, hloMin, hpermLo, hpwPrev⟩
    wp_unfold
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hloLt : lo.toNat < n.toNat := by
        simp only [BitVec.ult] at hlt; exact of_decide_eq_true hlt
      have hloEq : lo.toNat = j * (2 * width.toNat) := by omega
      have hremEq : (n - lo).toNat = n.toNat - lo.toNat := by bv_omega
      have hw2Eq : (width + width).toNat = 2 * width.toNat := by bv_omega
      have hmidGoal : ∀ mid : BitVec 64,
          mid.toNat = min n.toNat (lo.toNat + width.toNat) →
          ∀ hi : BitVec 64,
          hi.toNat = min n.toNat (lo.toNat + 2 * width.toNat) →
          wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
            "bare_merge_run"
            (Arg.var wire, Arg.var src, Arg.var dst, Arg.var lo, Arg.var mid, Arg.var hi, ())
            (fun _ => Expr.jump J (Arg.var hi, ()))) ml := by
        intro mid hmidEq hi hhiEq
        have hloMid : lo.toNat ≤ mid.toNat := by omega
        have hmidHi : mid.toNat ≤ hi.toNat := by omega
        have hhiN : hi.toNat ≤ n.toNat := by omega
        have hbdRun : PairsInBounds wbs.length (pairsSlice ss lo.toNat (hi.toNat - lo.toNat)) :=
          pairsInBounds_subslice hbd (Nat.zero_le _) (by omega)
        have hk1 : (2 * j) * width.toNat = lo.toNat := by
          rw [hloEq, Nat.mul_comm 2 j, Nat.mul_assoc]
        have hpw1 : (pairsSlice ss lo.toNat (mid.toNat - lo.toNat)).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true) := by
          have h := hpw (2 * j) (by omega)
          rw [hk1, show min width.toNat (n.toNat - lo.toNat) = mid.toNat - lo.toNat by omega] at h
          exact h
        have hpw2 : (pairsSlice ss mid.toNat (hi.toNat - mid.toNat)).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true) := by
          by_cases hmn : mid.toNat < n.toNat
          · have hmidEx : mid.toNat = (2 * j + 1) * width.toNat := by
              rw [Nat.add_mul, Nat.one_mul, hk1]; omega
            have h := hpw (2 * j + 1) (by omega)
            rw [← hmidEx,
              show min width.toNat (n.toNat - mid.toNat) = hi.toNat - mid.toNat by omega] at h
            exact h
          · have hzero : hi.toNat - mid.toNat = 0 := by omega
            rw [hzero, pairsSlice_zero]; exact List.Pairwise.nil
        refine call_merge_run hMR (R := R) (by framecalc using hml) hfit hss (by omega)
          hloMid hmidHi (by omega) hcap hbdRun hpw1 hpw2 ?_
        intro ds'' m' hds''Len hpreLo hpermRun hpwRun hm'
        wp_unfold
        refine ih (hi, ()) m' (by dsimp only; omega)
          ⟨ds'', j + 1, by framecalc using hm', by omega,
           by rw [hhiEq, hloEq, Nat.add_mul, Nat.one_mul], ?_, ?_⟩
        · rw [show hi.toNat = lo.toNat + (hi.toNat - lo.toNat) by omega,
              pairsSlice_append, pairsSlice_append, Nat.zero_add, hpreLo]
          exact hpermLo.append hpermRun
        · intro k hk hkn
          by_cases hkj : k < j
          · have hsub := pairsSlice_subrange_eq hpreLo
              (lo2 := k * (2 * width.toNat))
              (len2 := min (2 * width.toNat) (n.toNat - k * (2 * width.toNat)))
              (Nat.zero_le _)
              (by
                have hk1' : k + 1 ≤ j := by omega
                have hmul : (k + 1) * (2 * width.toNat) ≤ j * (2 * width.toNat) :=
                  Nat.mul_le_mul_right _ hk1'
                rw [Nat.succ_mul] at hmul; omega)
            rw [hsub]
            exact hpwPrev k hkj hkn
          · have hke : k = j := by omega
            subst hke
            rw [← hloEq, show min (2 * width.toNat) (n.toNat - lo.toNat) =
              hi.toNat - lo.toNat by omega]
            exact hpwRun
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
            simp only [BitVec.ult, hremEq, hw2Eq] at hlt2; exact of_decide_eq_true hlt2
          refine hJhi (n, ()) ml ?_; wp_unfold
          exact hmidGoal mid hmidEq n (by omega)
        · have hge2' : ¬ (n.toNat - lo.toNat < 2 * width.toNat) := by
            simp only [BitVec.ult, hremEq, hw2Eq] at hge2; exact of_decide_eq_false hge2
          refine hJhi (lo + (width + width), ()) ml ?_; wp_unfold
          have hadd : (lo + (width + width)).toNat = lo.toNat + 2 * width.toNat := by
            rw [BitVec.toNat_add, hw2Eq, Nat.mod_eq_of_lt (by omega)]
          exact hmidGoal mid hmidEq (lo + (width + width)) (by rw [hadd]; omega)
      refine ⟨fun hlt1 => ?_, fun hge1 => ?_⟩
      · have hlt1' : n.toNat - lo.toNat < width.toNat := by
          simp only [BitVec.ult, hremEq] at hlt1; exact of_decide_eq_true hlt1
        exact hafterMid n (by omega)
      · have hge1' : ¬ (n.toNat - lo.toNat < width.toNat) := by
          simp only [BitVec.ult, hremEq] at hge1; exact of_decide_eq_false hge1
        have hadd : (lo + width).toNat = lo.toNat + width.toNat := by bv_omega
        exact hafterMid (lo + width) (by rw [hadd]; omega)
    · have hloEq : lo.toNat = n.toNat := by
        simp only [BitVec.ult] at hge; have := of_decide_eq_false hge; omega
      rw [hloEq] at hpermLo
      refine hQ ds' ml hds'Len hpermLo (fun k hkn => ?_) (by framecalc using hml)
      by_cases hkj : k < j
      · exact hpwPrev k hkj hkn
      · exfalso
        have hjk : j ≤ k := by omega
        have hmul : j * (2 * width.toNat) ≤ k * (2 * width.toNat) :=
          Nat.mul_le_mul_right _ hjk
        omega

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
  · have hnLe1 : n.toNat ≤ 1 := by
      simp only [BitVec.ule] at hle1
      have := of_decide_eq_true hle1
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      omega
    have ht : hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs))) = true :=
      hasNoDupsB_of_length_le_one _ (by simp [pairsSlice_length, hnLe1])
    simpa [ht] using hQ ds ts mem rfl rfl hm
  · have hnGt1 : 1 < n.toNat := by
      simp only [BitVec.ule] at hgt1
      have := of_decide_eq_false hgt1
      have h1 : (1 : BitVec 64).toNat = 1 := rfl
      omega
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
      have hmin : min 1 (n.toNat - k * 1) = 1 := by omega
      rw [hmin, pairsSlice_one]
      exact List.pairwise_singleton _ _
    · rcases hinv with ⟨ds', ts', hml, hds'Len, hts'Len, hw0, hwBound, hperm, hpw⟩
      wp_unfold
      refine ⟨fun hwLt => ?_, fun hwGe => ?_⟩
      · have hwLt' : width.toNat < n.toNat := by
          simp only [BitVec.ult] at hwLt; exact of_decide_eq_true hwLt
        have hbd' : PairsInBounds wbs.length (pairsSlice ds' 0 n.toNat) :=
          pairsInBounds_perm hperm.symm hbd
        refine call_merge_pass hMP (R := R) (by framecalc using hml) hfit (by omega) (by omega)
          hn hw0 (by omega) hcap hbd' hpw ?_
        intro ts1 m1 hts1Len hperm1 hpw1 hm1
        wp_unfold
        have hw2Eq : (width + width).toNat = 2 * width.toNat := by bv_omega
        rintro ⟨Jjoin, ⟨⟩⟩ ⟨hJjoin, ⟨⟩⟩
        wp_unfold
        refine ⟨fun hw2Lt => ?_, fun hw2Ge => ?_⟩
        · have hw2Lt' : 2 * width.toNat < n.toNat := by
            simp only [BitVec.ult, hw2Eq] at hw2Lt; exact of_decide_eq_true hw2Lt
          have hbd1 : PairsInBounds wbs.length (pairsSlice ts1 0 n.toNat) :=
            pairsInBounds_perm (hperm1.trans hperm).symm hbd
          have hpw1' : ∀ k, k * (width + width).toNat < n.toNat →
              (pairsSlice ts1 (k * (width + width).toNat)
                (min (width + width).toNat (n.toNat - k * (width + width).toNat))).Pairwise
                (fun a b => sliceLe (toBA wbs) a b = true) := by
            rw [hw2Eq]; exact hpw1
          refine call_merge_pass hMP (R := R) (by framecalc using hm1) hfit (by omega) (by omega)
            hn (by rw [hw2Eq]; omega) (by rw [hw2Eq]; omega) hcap hbd1 hpw1' ?_
          intro ds2 m2 hds2Len hperm2 hpw2 hm2
          wp_unfold
          have hw4Eq : ((width + width) + (width + width)).toNat = 4 * width.toNat := by bv_omega
          refine hJjoin ((width + width) + (width + width), ()) m2 ?_; wp_unfold
          refine ih ((width + width) + (width + width), ()) m2 (by dsimp only; rw [hw4Eq]; omega)
            ⟨ds2, ts1, by framecalc using hm2, by omega, by omega, by rw [hw4Eq]; omega,
             by rw [hw4Eq]; omega, hperm2.trans (hperm1.trans hperm), ?_⟩
          rw [hw4Eq]; simpa only [hw2Eq, show 2 * (2 * width.toNat) = 4 * width.toNat by omega]
            using hpw2
        · have hw2Ge' : n.toNat ≤ 2 * width.toNat := by
            simp only [BitVec.ult, hw2Eq] at hw2Ge; have := of_decide_eq_false hw2Ge; omega
          refine call_copy_pairs hCPY (R := bytes wire wbs ⋆ R) (by framecalc using hm1)
            (by omega) (by omega) (Nat.zero_le _) hn (by simp; omega) hcap ?_
          intro ds2 m2 hds2Len _ hcop2 hm2
          wp_unfold
          refine hJjoin (n, ()) m2 ?_; wp_unfold
          have heqSlice : pairsSlice ds2 0 n.toNat = pairsSlice ts1 0 n.toNat := by
            simpa using hcop2
          refine ih (n, ()) m2 (by dsimp only; omega)
            ⟨ds2, ts1, by framecalc using hm2, by omega, by omega, by omega, by omega,
             by rw [heqSlice]; exact hperm1.trans hperm, fun k hk => ?_⟩
          have hk0 : k = 0 := by
            cases k with | zero => rfl | succ k' => simp [Nat.succ_mul] at hk; omega
          subst hk0
          have h0 := hpw1 0 (by omega)
          simp only [Nat.zero_mul, Nat.sub_zero, Nat.min_eq_right hw2Ge'] at h0
          simpa [heqSlice] using h0
      · have hwGe' : n.toNat ≤ width.toNat := by
          simp only [BitVec.ult] at hwGe; have := of_decide_eq_false hwGe; omega
        have hpwAll : (pairsSlice ds' 0 n.toNat).Pairwise
            (fun a b => sliceLe (toBA wbs) a b = true) := by
          have h0 := hpw 0 (by omega)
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
        · refine hJ2 (0#64, ()) ml ⟨rfl, ?_, by simp⟩
          have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        · rcases hinv2 with ⟨hmlEq, hiLt, hnoAdj⟩
          rw [hmlEq] at *
          wp_unfold
          have hi1Eq : (i + 1).toNat = i.toNat + 1 := by bv_omega
          refine ⟨fun hlt => ?_, fun hge => ?_⟩
          · have hi1Lt : i.toNat + 1 < n.toNat := by
              simp only [BitVec.ult] at hlt
              have := of_decide_eq_true hlt
              rw [hi1Eq] at this; exact this
            have h0 : 2 * i.toNat < ds'.length := by omega
            have h1 : 2 * i.toNat + 1 < ds'.length := by omega
            have h2 : 2 * i.toNat + 2 < ds'.length := by omega
            have h3 : 2 * i.toNat + 3 < ds'.length := by omega
            have hmlD : (array64 descs ds' ⋆ (bytes wire wbs ⋆ array64 tmp ts' ⋆ R)) ml := by
              framecalc using hml
            refine load_array64_step descs (2 * i.toNat) h0 hmlD
              (by rw [bv64_mul8_double]) ?_
            refine load_array64_step descs (2 * i.toNat + 1) h1 hmlD
              (by rw [bv64_mul8_double_add1]) ?_
            refine load_array64_step descs (2 * i.toNat + 2) h2 hmlD
              (by rw [bv64_mul8_double_add2]) ?_
            refine load_array64_step descs (2 * i.toNat + 3) h3 hmlD
              (by rw [bv64_mul8_double_add3]) ?_
            have hp0 : ((ds'[2 * i.toNat]'h0).toNat, (ds'[2 * i.toNat + 1]'h1).toNat) =
                pairAt ds' i.toNat := by
              unfold pairAt
              rw [getD0_eq_getElem ds' (2 * i.toNat) h0, getD0_eq_getElem ds' (2 * i.toNat + 1) h1]
            have hp1 : ((ds'[2 * i.toNat + 2]'h2).toNat, (ds'[2 * i.toNat + 3]'h3).toNat) =
                pairAt ds' (i.toNat + 1) := by
              unfold pairAt
              have h2' : 2 * (i.toNat + 1) < ds'.length := by omega
              have h3' : 2 * (i.toNat + 1) + 1 < ds'.length := by omega
              rw [getD0_eq_getElem ds' (2 * (i.toNat + 1)) h2',
                  getD0_eq_getElem ds' (2 * (i.toNat + 1) + 1) h3']
              congr 2
            have hbd0 : (ds'[2 * i.toNat]'h0).toNat + (ds'[2 * i.toNat + 1]'h1).toNat ≤
                wbs.length := by
              have h := hbd' (pairAt ds' i.toNat)
                (mem_pairsSlice_iff.mpr ⟨i.toNat, by omega, by simp⟩)
              rw [← hp0] at h; exact h
            have hbd1 : (ds'[2 * i.toNat + 2]'h2).toNat + (ds'[2 * i.toNat + 3]'h3).toNat ≤
                wbs.length := by
              have h := hbd' (pairAt ds' (i.toNat + 1))
                (mem_pairsSlice_iff.mpr ⟨i.toNat + 1, by omega, by simp⟩)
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
              simpa [hf] using hQ ds' ts' ml hds'Len hts'Len (by framecalc using hml)
            · rw [hp0, hp1]
              simp only [heqW, ↓reduceIte]
              refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
              refine ih2 (i + 1, ()) ml (by dsimp only; rw [hi1Eq]; omega)
                ⟨rfl, by rw [hi1Eq]; omega, ?_⟩
              rw [hnoAdj, hstep, hi1Eq, bne_iff_ne.mpr heqW, Bool.true_and]
          · have hiEnd : n.toNat - i.toNat = 1 := by
              simp only [BitVec.ult] at hge
              have := of_decide_eq_false hge
              rw [hi1Eq] at this; omega
            have ht : hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs))) =
                true := by
              rw [← hnodupEq, hnoAdj, hiEnd, pairsSlice_one]; rfl
            simpa [ht] using hQ ds' ts' ml hds'Len hts'Len (by framecalc using hml)

end

end LeanQbe.T.Frontend.Bare.Vm
