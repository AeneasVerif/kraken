/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Pure & Spatial Helpers for `Proofs.Watch` Bin/Unwatch Shards (`BinUnwatchHelpers`)

Provides:
1. `ArrSet` expansions for `watchBaseArrs` and `deleteBinaryArrs`.
2. Multi-pair `array (t := i32)` focusing/reassembly helpers (`cell64` pairs) for `u64 *` copies.
3. Bit-31 mask/shift lemmas, `WatchBoundary`, `WatchSliceOk`/`DenseWatchSliceOk` `1`- and `2`-word
   erasure lemmas, and `ModeWatchesInv`/`WatchStackLayout` shrinking bridges.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. `ArrSet` Expansions & `ArrVals` Equalities -/

public theorem wt_arrSet_watchBaseArrs (h : FullHdr) (vs : ArrVals) :
    ArrSet h watchBaseArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk) := by
  simp only [watchBaseArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

public theorem wt_arrSet_deleteBinaryArrs (h : FullHdr) (vs : ArrVals) :
    ArrSet h deleteBinaryArrs vs =
      (array (t := i32) h.flags vs.flags ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆
        array (t := i32) h.watch_stk vs.watch_stk) := by
  simp only [deleteBinaryArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

/-! ## 2. Multi-Pair `array (t := i32)` Focusing & Reassembly (`u64 *` Casts) -/

private theorem bv64_add_4q_8 (a : BitVec 64) (q : Nat) :
    a + BitVec.ofNat 64 (4 * q) + 8 = a + BitVec.ofNat 64 (4 * (q + 2)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show (8 : BitVec 64).toNat = 8 from rfl]
  omega

public theorem wt_array32_focus_2pairs (a : BitVec 64) (xs : List (Val i32)) {q : Nat}
    (hq : q + 3 < xs.length) :
    array (t := i32) a xs =
      (cell64 (a + BitVec.ofNat 64 (4 * q)) (u32PairToU64 xs[q] xs[q + 1]) ⋆
       cell64 (a + BitVec.ofNat 64 (4 * (q + 2))) (u32PairToU64 xs[q + 2] xs[q + 3]) ⋆
       array (t := i32) a (xs.take q) ⋆
       array (t := i32) (a + BitVec.ofNat 64 (4 * (q + 4))) (xs.drop (q + 4))) := by
  have h1 := array32_focus_pair a xs (i := q) (by omega)
  have hlen_d : 1 < (xs.drop (q + 2)).length := by simp; omega
  have h2 := array32_focus_pair (a + BitVec.ofNat 64 (4 * (q + 2))) (xs.drop (q + 2))
    (i := 0) hlen_d
  have htake0 : (xs.drop (q + 2)).take 0 = [] := List.take_zero
  have hdrop2 : (xs.drop (q + 2)).drop 2 = xs.drop (q + 4) := by
    rw [List.drop_drop, show q + 2 + 2 = q + 4 by omega]
  have hp0 : a + BitVec.ofNat 64 (4 * (q + 2)) + BitVec.ofNat 64 (4 * 0) =
      a + BitVec.ofNat 64 (4 * (q + 2)) := by
    rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hx0 : (xs.drop (q + 2))[0] = xs[q + 2] := by simp
  have hx1 : (xs.drop (q + 2))[1] = xs[q + 3] := by simp
  rw [htake0, hdrop2, hp0, bv64_add_4q_8 a (q + 2), hx0, hx1, array_nil, emp_sep] at h2
  rw [bv64_add_4q_8 a q, h2] at h1
  rw [h1]; sep_perm

public theorem wt_array32_set_1of2_pairs_u64 (a : BitVec 64) (xs : List (Val i32)) {q : Nat}
    (hq : q + 3 < xs.length) (v0 : BitVec 64) :
    array (t := i32) a ((xs.set q (u64ToU32Lo v0)).set (q + 1) (u64ToU32Hi v0)) =
      (cell64 (a + BitVec.ofNat 64 (4 * q)) v0 ⋆
       cell64 (a + BitVec.ofNat 64 (4 * (q + 2))) (u32PairToU64 xs[q + 2] xs[q + 3]) ⋆
       array (t := i32) a (xs.take q) ⋆
       array (t := i32) (a + BitVec.ofNat 64 (4 * (q + 4))) (xs.drop (q + 4))) := by
  let ys := (xs.set q (u64ToU32Lo v0)).set (q + 1) (u64ToU32Hi v0)
  have hyl : q + 3 < ys.length := by simp [ys]; omega
  have hf := wt_array32_focus_2pairs a ys hyl
  have htake : ys.take q = xs.take q := by
    simp only [ys, List.take_set_of_le (by omega : q ≤ q + 1), List.take_set_of_le (Nat.le_refl q)]
  have hdrop : ys.drop (q + 4) = xs.drop (q + 4) := by
    simp only [ys, List.drop_set_of_lt (by omega : q + 1 < q + 4),
      List.drop_set_of_lt (by omega : q < q + 4)]
  have hy0 : ys[q]'(by omega) = u64ToU32Lo v0 := by
    simp only [ys, List.getElem_set_ne (by omega : q + 1 ≠ q), List.getElem_set_self]
  have hy1 : ys[q + 1]'(by omega) = u64ToU32Hi v0 := by
    simp only [ys, List.getElem_set_self]
  have hy2 : ys[q + 2]'(by omega) = xs[q + 2] := by
    simp only [ys, List.getElem_set_ne (by omega : q + 1 ≠ q + 2),
      List.getElem_set_ne (by omega : q ≠ q + 2)]
  have hy3 : ys[q + 3]'(by omega) = xs[q + 3] := by
    simp only [ys, List.getElem_set_ne (by omega : q + 1 ≠ q + 3),
      List.getElem_set_ne (by omega : q ≠ q + 3)]
  rw [hf, hy0, hy1, hy2, hy3, htake, hdrop, u32PairToU64_lo_hi v0]

public theorem wt_array32_focus_3pairs (a : BitVec 64) (xs : List (Val i32)) {q : Nat}
    (hq : q + 5 < xs.length) :
    array (t := i32) a xs =
      (cell64 (a + BitVec.ofNat 64 (4 * q)) (u32PairToU64 xs[q] xs[q + 1]) ⋆
       cell64 (a + BitVec.ofNat 64 (4 * (q + 2))) (u32PairToU64 xs[q + 2] xs[q + 3]) ⋆
       cell64 (a + BitVec.ofNat 64 (4 * (q + 4))) (u32PairToU64 xs[q + 4] xs[q + 5]) ⋆
       array (t := i32) a (xs.take q) ⋆
       array (t := i32) (a + BitVec.ofNat 64 (4 * (q + 6))) (xs.drop (q + 6))) := by
  have h1 := wt_array32_focus_2pairs a xs (q := q) (by omega)
  have hlen_d : 1 < (xs.drop (q + 4)).length := by simp; omega
  have h2 := array32_focus_pair (a + BitVec.ofNat 64 (4 * (q + 4))) (xs.drop (q + 4))
    (i := 0) hlen_d
  have htake0 : (xs.drop (q + 4)).take 0 = [] := List.take_zero
  have hdrop2 : (xs.drop (q + 4)).drop 2 = xs.drop (q + 6) := by
    rw [List.drop_drop, show q + 4 + 2 = q + 6 by omega]
  have hp0 : a + BitVec.ofNat 64 (4 * (q + 4)) + BitVec.ofNat 64 (4 * 0) =
      a + BitVec.ofNat 64 (4 * (q + 4)) := by
    rw [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hx0 : (xs.drop (q + 4))[0] = xs[q + 4] := by simp
  have hx1 : (xs.drop (q + 4))[1] = xs[q + 5] := by simp
  rw [htake0, hdrop2, hp0, bv64_add_4q_8 a (q + 4), hx0, hx1, array_nil, emp_sep] at h2
  rw [h2] at h1
  rw [h1]; sep_perm

public theorem wt_array32_set_2of3_pairs_u64 (a : BitVec 64) (xs : List (Val i32)) {q : Nat}
    (hq : q + 5 < xs.length) (v0 v1 : BitVec 64) :
    array (t := i32) a
      ((((xs.set q (u64ToU32Lo v0)).set (q + 1) (u64ToU32Hi v0)).set
        (q + 2) (u64ToU32Lo v1)).set (q + 3) (u64ToU32Hi v1)) =
      (cell64 (a + BitVec.ofNat 64 (4 * q)) v0 ⋆
       cell64 (a + BitVec.ofNat 64 (4 * (q + 2))) v1 ⋆
       cell64 (a + BitVec.ofNat 64 (4 * (q + 4))) (u32PairToU64 xs[q + 4] xs[q + 5]) ⋆
       array (t := i32) a (xs.take q) ⋆
       array (t := i32) (a + BitVec.ofNat 64 (4 * (q + 6))) (xs.drop (q + 6))) := by
  let ys := (((xs.set q (u64ToU32Lo v0)).set (q + 1) (u64ToU32Hi v0)).set
    (q + 2) (u64ToU32Lo v1)).set (q + 3) (u64ToU32Hi v1)
  have hyl : q + 5 < ys.length := by simp [ys]; omega
  have hf := wt_array32_focus_3pairs a ys hyl
  have htake : ys.take q = xs.take q := by
    simp only [ys, List.take_set_of_le (by omega : q ≤ q + 3),
      List.take_set_of_le (by omega : q ≤ q + 2),
      List.take_set_of_le (by omega : q ≤ q + 1),
      List.take_set_of_le (Nat.le_refl q)]
  have hdrop : ys.drop (q + 6) = xs.drop (q + 6) := by
    simp only [ys, List.drop_set_of_lt (by omega : q + 3 < q + 6),
      List.drop_set_of_lt (by omega : q + 2 < q + 6),
      List.drop_set_of_lt (by omega : q + 1 < q + 6),
      List.drop_set_of_lt (by omega : q < q + 6)]
  have hy0 : ys[q]'(by omega) = u64ToU32Lo v0 := by
    simp only [ys, List.getElem_set_ne (by omega : q + 3 ≠ q),
      List.getElem_set_ne (by omega : q + 2 ≠ q),
      List.getElem_set_ne (by omega : q + 1 ≠ q), List.getElem_set_self]
  have hy1 : ys[q + 1]'(by omega) = u64ToU32Hi v0 := by
    simp only [ys, List.getElem_set_ne (by omega : q + 3 ≠ q + 1),
      List.getElem_set_ne (by omega : q + 2 ≠ q + 1), List.getElem_set_self]
  have hy2 : ys[q + 2]'(by omega) = u64ToU32Lo v1 := by
    simp only [ys, List.getElem_set_ne (by omega : q + 3 ≠ q + 2), List.getElem_set_self]
  have hy3 : ys[q + 3]'(by omega) = u64ToU32Hi v1 := by
    simp only [ys, List.getElem_set_self]
  have hy4 : ys[q + 4]'(by omega) = xs[q + 4] := by
    simp only [ys, List.getElem_set_ne (by omega : q + 3 ≠ q + 4),
      List.getElem_set_ne (by omega : q + 2 ≠ q + 4),
      List.getElem_set_ne (by omega : q + 1 ≠ q + 4),
      List.getElem_set_ne (by omega : q ≠ q + 4)]
  have hy5 : ys[q + 5]'(by omega) = xs[q + 5] := by
    simp only [ys, List.getElem_set_ne (by omega : q + 3 ≠ q + 5),
      List.getElem_set_ne (by omega : q + 2 ≠ q + 5),
      List.getElem_set_ne (by omega : q + 1 ≠ q + 5),
      List.getElem_set_ne (by omega : q ≠ q + 5)]
  rw [hf, hy0, hy1, hy2, hy3, hy4, hy5, htake, hdrop,
    u32PairToU64_lo_hi v0, u32PairToU64_lo_hi v1]

/-! ## 3. Pure BitVec, Bit-31 & Clause Swap Helpers -/

public theorem wt_bv32_ushr31_of_bin {w : BitVec 32} (hb : (w &&& 0x80000000#32) ≠ 0#32) :
    w >>> 31#32 = 1#32 := by
  have hlt := w.isLt
  have hge : 0x80000000 ≤ w.toNat := by
    refine Classical.byContradiction fun hlt' => hb ?_
    apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k = 31
    · subst hk; rw [Nat.testBit_eq_decide_div_mod_eq]; simp [show w.toNat / 2 ^ 31 = 0 by omega]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]; simp
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (31#32 : BitVec 32).toNat = 31 from rfl, Nat.shiftRight_eq_div_pow,
    show (1#32 : BitVec 32).toNat = 1 from rfl]
  omega

public theorem wt_bv32_ushr31_of_nonbin {w : BitVec 32} (hnb : (w &&& 0x80000000#32) = 0#32) :
    w >>> 31#32 = 0#32 := by
  have hw := w.isLt
  have hbit := congrArg (fun z => z.getLsbD 31) hnb
  simp only [BitVec.getLsbD_and, show (0x80000000#32).getLsbD 31 = true by decide,
    Bool.and_true, show (0#32 : BitVec 32).getLsbD 31 = false by decide] at hbit
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
    Nat.testBit_eq_decide_div_mod_eq] at hbit
  have hdiv : w.toNat / 2 ^ 31 = 0 := by
    by_cases h0 : w.toNat / 2 ^ 31 = 0
    · exact h0
    · have h1 : w.toNat / 2 ^ 31 = 1 := by omega
      rw [h1] at hbit; exact absurd hbit (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (31#32 : BitVec 32).toNat = 31 from rfl, Nat.shiftRight_eq_div_pow,
    show (0#32 : BitVec 32).toNat = 0 from rfl, hdiv]

public theorem wt_bv32_ushr31_le1 (w : BitVec 32) : (w >>> 31#32).toNat ≤ 1 := by
  have hw := w.isLt
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (31#32 : BitVec 32).toNat = 31 from rfl, Nat.shiftRight_eq_div_pow]
  omega

public theorem wt_bv32_and_8000_of_lt {w : BitVec 32} (hlt : w.toNat < 0x80000000) :
    (w &&& 0x80000000#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k = 31
  · subst hk; rw [Nat.testBit_eq_decide_div_mod_eq]; simp [show w.toNat / 2 ^ 31 = 0 by omega]
  · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]; simp

public theorem wt_bv32_and_8000_of_4000 {w : BitVec 32}
    (h : (w &&& 0xC0000000#32) = 0x40000000#32) :
    (w &&& 0x80000000#32) = 0#32 := by
  rw [show (0x80000000#32 : BitVec 32) = 0xC0000000#32 &&& 0x80000000#32 by decide,
    ← BitVec.and_assoc, h]
  decide

public theorem wt_bv32_and_3fff_nonbin (w : BitVec 32) :
    ((w &&& 0x3FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
  rw [BitVec.and_assoc, show (0x3FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]

/-! ## 4. `WatchBoundary`, Slice Erasure (`d = 1`, `d = 2`) & `ModeWatchesInv` Preservation -/

public inductive WatchBoundary (wstk : List (BitVec 32)) : Nat → Nat → Nat → Prop where
  | here (p rem : Nat) : WatchBoundary wstk p rem p
  | bin {p rem q : Nat} {w0 : BitVec 32} :
      wstk[p]? = some w0 → (w0 &&& 0x80000000#32) ≠ 0#32 →
      WatchBoundary wstk (p + 1) rem q → WatchBoundary wstk p (rem + 1) q
  | large {p rem q : Nat} {w0 cref : BitVec 32} :
      wstk[p]? = some w0 → wstk[p + 1]? = some cref →
      (w0 &&& 0x80000000#32) = 0#32 → cref.toNat < 0x80000000 →
      WatchBoundary wstk (p + 2) rem q → WatchBoundary wstk p (rem + 2) q

public theorem watchBoundary_le {wstk : List (BitVec 32)} {p rem q : Nat}
    (hb : WatchBoundary wstk p rem q) : p ≤ q ∧ q ≤ p + rem := by
  induction hb with
  | here _ _ => omega
  | bin _ _ _ ih => omega
  | large _ _ _ _ _ ih => omega

public theorem watchSliceOk_boundary_end {F : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : WatchSliceOk F cv al ar wstk lit p rem) : WatchBoundary wstk p rem (p + rem) := by
  induction hs with
  | empty => simp; exact WatchBoundary.here _ 0
  | @bin p rem _ hw hbin _ _ _ _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using WatchBoundary.bin hw hbin ih
  | @large p rem _ _ hw0 hw1 hlg hlt _ _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm 2 rem] using WatchBoundary.large hw0 hw1 hlg hlt ih

public theorem denseWatchSliceOk_boundary_end {F : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : DenseWatchSliceOk F cv al ar wstk lit p rem) : WatchBoundary wstk p rem (p + rem) :=
  watchSliceOk_boundary_end (denseWatchSliceOk_to_watchSliceOk hs)

public theorem watchBoundary_prev {wstk : List (BitVec 32)} {p rem q : Nat}
    (hb : WatchBoundary wstk p rem q) (hpq : p < q) :
    (∃ w0, wstk[q - 1]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧
      WatchBoundary wstk p rem (q - 1)) ∨
    (∃ w0 cref, p + 2 ≤ q ∧ wstk[q - 2]? = some w0 ∧ wstk[q - 1]? = some cref ∧
      (w0 &&& 0x80000000#32) = 0#32 ∧ cref.toNat < 0x80000000 ∧
      WatchBoundary wstk p rem (q - 2)) := by
  induction hb with
  | here _ _ => omega
  | @bin p rem q w0 hw hbin rest ih =>
    cases rest with
    | here =>
      left; exact ⟨w0, by simpa using hw, hbin, by simpa using WatchBoundary.here p (rem + 1)⟩
    | bin _ _ _ | large _ _ _ _ _ =>
      have hgt : p + 1 < q := by have := watchBoundary_le ‹WatchBoundary _ _ _ _›; omega
      rcases ih hgt with
        ⟨w', hw', hb', hr'⟩ | ⟨w', c', hle, hw0', hw1', hlg', hlt', hr'⟩
      · left; exact ⟨w', hw', hb', WatchBoundary.bin hw hbin hr'⟩
      · right; exact ⟨w', c', by omega, hw0', hw1', hlg', hlt', WatchBoundary.bin hw hbin hr'⟩
  | @large p rem q w0 cref hw0 hw1 hlg hlt rest ih =>
    cases rest with
    | here =>
      right; exact ⟨w0, cref, by omega, by simpa using hw0, by simpa using hw1, hlg, hlt,
        by simpa using WatchBoundary.here p (rem + 2)⟩
    | bin _ _ _ | large _ _ _ _ _ =>
      have hgt : p + 2 < q := by have := watchBoundary_le ‹WatchBoundary _ _ _ _›; omega
      rcases ih hgt with
        ⟨w', hw', hb', hr'⟩ | ⟨w', c', hle, hw0', hw1', hlg', hlt', hr'⟩
      · left; exact ⟨w', hw', hb', WatchBoundary.large hw0 hw1 hlg hlt hr'⟩
      · right; exact ⟨w', c', by omega, hw0', hw1', hlg', hlt',
          WatchBoundary.large hw0 hw1 hlg hlt hr'⟩

public theorem watchBoundary_bwd_step {wstk : List (BitVec 32)} {off sz p : Nat}
    (hp2 : off + 2 ≤ p) (hwidx : p - 1 < wstk.length)
    (hbd : WatchBoundary wstk off sz p) :
    WatchBoundary wstk off sz (p - 2 + ((wstk[p - 1]'hwidx) >>> 31#32).toNat) := by
  rcases watchBoundary_prev hbd (by omega) with
    ⟨w0, hw0, hbin, hbd'⟩ | ⟨w0, cref, _, hw0, hw1, _, hlt, hbd'⟩
  · have hweq : w0 = wstk[p - 1]'hwidx := by
      have hs := List.getElem?_eq_getElem hwidx; rw [hw0] at hs; cases hs; rfl
    rw [wt_bv32_ushr31_of_bin (hweq ▸ hbin), show (1#32 : BitVec 32).toNat = 1 from rfl,
      show p - 2 + 1 = p - 1 by omega]
    exact hbd'
  · have hweq : cref = wstk[p - 1]'hwidx := by
      have hs := List.getElem?_eq_getElem hwidx; rw [hw1] at hs; cases hs; rfl
    rw [wt_bv32_ushr31_of_nonbin (hweq ▸ wt_bv32_and_8000_of_lt hlt),
      show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero]
    exact hbd'

public theorem watchSliceOk_erase1 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem q : Nat} {wq : BitVec 32}
    (hq_ge : p ≤ q) (hq_lt : q < p + rem)
    (hwq : wstk[q]? = some wq) (hqbin : (wq &&& 0x80000000#32) ≠ 0#32)
    (hpre : ∀ idx, p ≤ idx → idx < q → wstk'[idx]? = wstk[idx]?)
    (hsh : ∀ idx, q ≤ idx → idx < p + rem - 1 → wstk'[idx]? = wstk[idx + 1]?)
    (hslice : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk' lit p (rem - 1) := by
  induction hslice with
  | empty => omega
  | @bin p rem' w0 hp hf hne hlt hent hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hpq
    · simpa using watchSliceOk_relocate (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsh (p + k) (by omega) (by omega)) hrest
    · rw [show rem' + 1 - 1 = (rem' - 1) + 1 by omega]
      exact .bin (by rw [hpre p (Nat.le_refl _) hpq, hp]) hf hne hlt hent
        (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
          (fun i h1 h2 => hsh i h1 (by omega)))
  | @large p rem' w0 cr hp0 hp1 hnb hlt href hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hgt
    · rw [hp0] at hwq; cases hwq; exact absurd hnb hqbin
    · rcases Nat.eq_or_lt_of_le (show p + 1 ≤ q by omega) with rfl | hgt2
      · rw [hp1] at hwq; cases hwq; exact absurd (wt_bv32_and_8000_of_lt hlt) hqbin
      · rw [show rem' + 2 - 1 = (rem' - 1) + 2 by omega]
        exact .large (by rw [hpre p (Nat.le_refl _) (by omega), hp0])
          (by rw [hpre (p + 1) (by omega) (by omega), hp1]) hnb hlt href
          (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
            (fun i h1 h2 => hsh i h1 (by omega)))

public theorem denseWatchSliceOk_erase1 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem q : Nat} {wq : BitVec 32}
    (hq_ge : p ≤ q) (hq_lt : q < p + rem)
    (hwq : wstk[q]? = some wq) (hqbin : (wq &&& 0x80000000#32) ≠ 0#32)
    (hpre : ∀ idx, p ≤ idx → idx < q → wstk'[idx]? = wstk[idx]?)
    (hsh : ∀ idx, q ≤ idx → idx < p + rem - 1 → wstk'[idx]? = wstk[idx + 1]?)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk' lit p (rem - 1) := by
  induction hslice with
  | empty => omega
  | @bin p rem' w0 hp hf hne hlt hent hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hpq
    · simpa using denseWatchSliceOk_relocate (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hsh (p + k) (by omega) (by omega)) hrest
    · rw [show rem' + 1 - 1 = (rem' - 1) + 1 by omega]
      exact .bin (by rw [hpre p (Nat.le_refl _) hpq, hp]) hf hne hlt hent
        (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
          (fun i h1 h2 => hsh i h1 (by omega)))
  | @occ p rem' w0 cr hp0 hp1 hnb hge3 hlt href hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hgt
    · rw [hp0] at hwq; cases hwq; exact absurd hnb hqbin
    · rcases Nat.eq_or_lt_of_le (show p + 1 ≤ q by omega) with rfl | hgt2
      · rw [hp1] at hwq; cases hwq; exact absurd (wt_bv32_and_8000_of_lt hlt) hqbin
      · rw [show rem' + 2 - 1 = (rem' - 1) + 2 by omega]
        exact .occ (by rw [hpre p (Nat.le_refl _) (by omega), hp0])
          (by rw [hpre (p + 1) (by omega) (by omega), hp1]) hnb hge3 hlt href
          (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
            (fun i h1 h2 => hsh i h1 (by omega)))

public theorem watchSliceOk_erase2 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem q : Nat} {wq0 wq1 : BitVec 32}
    (hq_ge : p ≤ q) (hq2_le : q + 2 ≤ p + rem)
    (hwq0 : wstk[q]? = some wq0) (hq0_nb : (wq0 &&& 0x80000000#32) = 0#32)
    (hwq1 : wstk[q + 1]? = some wq1) (hq1_nb : (wq1 &&& 0x80000000#32) = 0#32)
    (hpre : ∀ idx, p ≤ idx → idx < q → wstk'[idx]? = wstk[idx]?)
    (hsh : ∀ idx, q ≤ idx → idx < p + rem - 2 → wstk'[idx]? = wstk[idx + 2]?)
    (hslice : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk' lit p (rem - 2) := by
  induction hslice with
  | empty => omega
  | @bin p rem' w0 hp hf hne hlt hent hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hpq
    · rw [hp] at hwq0; cases hwq0; exact absurd hq0_nb hf
    · rw [show rem' + 1 - 2 = (rem' - 2) + 1 by omega]
      exact .bin (by rw [hpre p (Nat.le_refl _) hpq, hp]) hf hne hlt hent
        (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
          (fun i h1 h2 => hsh i h1 (by omega)))
  | @large p rem' w0 cr hp0 hp1 hnb hlt href hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hgt
    · simpa using watchSliceOk_relocate (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 2 k] using hsh (p + k) (by omega) (by omega)) hrest
    · rcases Nat.eq_or_lt_of_le (show p + 1 ≤ q by omega) with rfl | hgt2
      · cases hrest with
        | empty => omega
        | @bin _ rem2 w2 hp2 hf2 =>
          rw [show p + 1 + 1 = p + 2 by omega, hp2] at hwq1; cases hwq1
          exact absurd hq1_nb hf2
        | @large _ rem2 w2 cr2 hp2 hp3 _ hlt2 href2 hrest2 =>
          have hp0' : wstk'[p]? = some w0 := by rw [hpre p (Nat.le_refl _) (by omega), hp0]
          have hp1' : wstk'[p + 1]? = some cr2 := by
            rw [hsh (p + 1) (Nat.le_refl _) (by omega), show p + 1 + 2 = p + 2 + 1 by omega, hp3]
          have hrel := watchSliceOk_relocate (p := p + 4) (p' := p + 2) (fun k hk => by
            have hk' := hsh (p + 2 + k) (by omega) (by omega)
            rwa [show p + 2 + k + 2 = p + 4 + k by omega] at hk') hrest2
          rw [show rem2 + 2 + 2 - 2 = rem2 + 2 by omega]
          exact .large hp0' hp1' hnb hlt2 href2 hrel
      · rw [show rem' + 2 - 2 = (rem' - 2) + 2 by omega]
        exact .large (by rw [hpre p (Nat.le_refl _) (by omega), hp0])
          (by rw [hpre (p + 1) (by omega) (by omega), hp1]) hnb hlt href
          (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
            (fun i h1 h2 => hsh i h1 (by omega)))

public theorem denseWatchSliceOk_erase2 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem q : Nat} {wq0 wq1 : BitVec 32}
    (hq_ge : p ≤ q) (hq2_le : q + 2 ≤ p + rem)
    (hwq0 : wstk[q]? = some wq0) (hq0_nb : (wq0 &&& 0x80000000#32) = 0#32)
    (hwq1 : wstk[q + 1]? = some wq1) (hq1_nb : (wq1 &&& 0x80000000#32) = 0#32)
    (hpre : ∀ idx, p ≤ idx → idx < q → wstk'[idx]? = wstk[idx]?)
    (hsh : ∀ idx, q ≤ idx → idx < p + rem - 2 → wstk'[idx]? = wstk[idx + 2]?)
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk' lit p (rem - 2) := by
  induction hslice with
  | empty => omega
  | @bin p rem' w0 hp hf hne hlt hent hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hpq
    · rw [hp] at hwq0; cases hwq0; exact absurd hq0_nb hf
    · rw [show rem' + 1 - 2 = (rem' - 2) + 1 by omega]
      exact .bin (by rw [hpre p (Nat.le_refl _) hpq, hp]) hf hne hlt hent
        (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
          (fun i h1 h2 => hsh i h1 (by omega)))
  | @occ p rem' w0 cr hp0 hp1 hnb hge3 hlt href hrest ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hgt
    · simpa using denseWatchSliceOk_relocate (fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 2 k] using hsh (p + k) (by omega) (by omega)) hrest
    · rcases Nat.eq_or_lt_of_le (show p + 1 ≤ q by omega) with rfl | hgt2
      · cases hrest with
        | empty => omega
        | @bin _ rem2 w2 hp2 hf2 =>
          rw [show p + 1 + 1 = p + 2 by omega, hp2] at hwq1; cases hwq1
          exact absurd hq1_nb hf2
        | @occ _ rem2 w2 cr2 hp2 hp3 _ _ hlt2 href2 hrest2 =>
          have hp0' : wstk'[p]? = some w0 := by rw [hpre p (Nat.le_refl _) (by omega), hp0]
          have hp1' : wstk'[p + 1]? = some cr2 := by
            rw [hsh (p + 1) (Nat.le_refl _) (by omega), show p + 1 + 2 = p + 2 + 1 by omega, hp3]
          have hrel := denseWatchSliceOk_relocate (p := p + 4) (p' := p + 2) (fun k hk => by
            have hk' := hsh (p + 2 + k) (by omega) (by omega)
            rwa [show p + 2 + k + 2 = p + 4 + k by omega] at hk') hrest2
          rw [show rem2 + 2 + 2 - 2 = rem2 + 2 by omega]
          exact .occ hp0' hp1' hnb hge3 hlt2 href2 hrel
      · rw [show rem' + 2 - 2 = (rem' - 2) + 2 by omega]
        exact .occ (by rw [hpre p (Nat.le_refl _) (by omega), hp0])
          (by rw [hpre (p + 1) (by omega) (by omega), hp1]) hnb hge3 hlt href
          (ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
            (fun i h1 h2 => hsh i h1 (by omega)))

public theorem wt_watchStackLayout_erase_slice {cv wlen lit q d : Nat}
    {wvec wstk wstk' : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wvec wstk)
    (hl : lit < 2 * cv) (h2l1 : 2 * lit + 1 < wvec.length)
    (hd_le : d ≤ watchSize wvec lit)
    (_hq_ge : watchOff wvec lit ≤ q) (_hqd_le : q + d ≤ watchOff wvec lit + watchSize wvec lit)
    (hout : ∀ idx, idx < watchOff wvec lit ∨ watchOff wvec lit + watchSize wvec lit ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hpre : ∀ idx, watchOff wvec lit ≤ idx → idx < q → wstk'[idx]? = wstk[idx]?)
    (hsh : ∀ idx, q ≤ idx → idx < watchOff wvec lit + watchSize wvec lit - d →
      wstk'[idx]? = wstk[idx + d]?) :
    WatchStackLayout cv wlen
      (wvec.set (2 * lit + 1) (BitVec.ofNat 32 (watchSize wvec lit - d))) wstk' := by
  have hsz_lt32 : watchSize wvec lit - d < 2 ^ 32 := by
    have := (wvec[2 * lit + 1]?.getD 0#32).isLt; unfold watchSize; omega
  refine watchStackLayout_shrink_slice hlay hl h2l1 (Nat.sub_le _ _) hsz_lt32 hout ?_
  intro idx hidx
  by_cases hltq : watchOff wvec lit + idx < q
  · rw [hpre (watchOff wvec lit + idx) (Nat.le_add_right _ _) hltq]
    exact hlay.no_sentinel lit hl idx (by omega)
  · rw [hsh (watchOff wvec lit + idx) (by omega) (by omega)]
    simpa [Nat.add_assoc] using hlay.no_sentinel lit hl (idx + d) (by omega)

public theorem wt_modeWatchesInv_erase_slice {cv wlen lit d : Nat}
    {wvec wstk wstk' : List (BitVec 32)}
    (hl : lit < 2 * cv) (h2l1 : 2 * lit + 1 < wvec.length)
    (hbd_lit : watchOff wvec lit + watchSize wvec lit ≤ wlen)
    (hd_le : d ≤ watchSize wvec lit)
    (hout : ∀ idx, idx < watchOff wvec lit ∨ watchOff wvec lit + watchSize wvec lit ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hlay_fn : WatchStackLayout cv wlen wvec wstk →
      WatchStackLayout cv wlen
        (wvec.set (2 * lit + 1) (BitVec.ofNat 32 (watchSize wvec lit - d))) wstk')
    (hsl : ∀ F_cur alen ar,
      WatchSliceOk F_cur cv alen ar wstk lit (watchOff wvec lit) (watchSize wvec lit) →
      WatchSliceOk F_cur cv alen ar wstk' lit (watchOff wvec lit) (watchSize wvec lit - d))
    (hdsl : ∀ F_cur alen ar,
      DenseWatchSliceOk F_cur cv alen ar wstk lit (watchOff wvec lit) (watchSize wvec lit) →
      DenseWatchSliceOk F_cur cv alen ar wstk' lit (watchOff wvec lit) (watchSize wvec lit - d))
    {F_cur : List (List Nat)} {alen : Nat} {ar : List (BitVec 32)} {dm : BitVec 64}
    (hm : ModeWatchesInv F_cur cv alen wlen dm ar wvec wstk) :
    ModeWatchesInv F_cur cv alen wlen dm ar
      (wvec.set (2 * lit + 1) (BitVec.ofNat 32 (watchSize wvec lit - d))) wstk' := by
  let wvec' := wvec.set (2 * lit + 1) (BitVec.ofNat 32 (watchSize wvec lit - d))
  have hsz_lt32 : watchSize wvec lit - d < 2 ^ 32 := by
    have := (wvec[2 * lit + 1]?.getD 0#32).isLt; unfold watchSize; omega
  have hoff_self : watchOff wvec' lit = watchOff wvec lit := watchOff_set_size_self _
  have hsz_self : watchSize wvec' lit = watchSize wvec lit - d := by
    rw [watchSize_set_size_self h2l1, wt_bv32_ofNat hsz_lt32]
  have hlay_old := modeWatchesInv_layout hm
  have hlay' := hlay_fn hlay_old
  have hoth_eq : ∀ j, j ≠ lit → watchOff wvec' j = watchOff wvec j ∧
      watchSize wvec' j = watchSize wvec j := fun j hj =>
    ⟨watchOff_set_size_other hj _, watchSize_set_size_other hj _⟩
  have hoth_stk : ∀ j, j < 2 * cv → j ≠ lit → ∀ k < watchSize wvec j,
      wstk'[watchOff wvec j + k]? = wstk[watchOff wvec j + k]? := fun j hj hne k hk => by
    by_cases hsz0 : watchSize wvec lit = 0
    · exact hout (watchOff wvec j + k) (by omega)
    · have := hlay_old.disjoint j lit hj hl hne (by omega) (by omega)
      exact hout (watchOff wvec j + k) (by omega)
  by_cases hdm : dm = 0#64 <;> simp only [ModeWatchesInv, hdm, ↓reduceIte] at hm ⊢
  · refine ⟨hlay', fun j hj => ?_⟩
    by_cases hjl : j = lit
    · subst hjl; rw [hoff_self, hsz_self]; exact hsl F_cur alen ar (hm.slices j hj)
    · obtain ⟨ho, hs⟩ := hoth_eq j hjl; rw [ho, hs]
      exact watchSliceOk_relocate (hoth_stk j hj hjl) (hm.slices j hj)
  · refine ⟨hlay', fun j hj => ?_⟩
    by_cases hjl : j = lit
    · subst hjl; rw [hoff_self, hsz_self]; exact hdsl F_cur alen ar (hm.slices j hj)
    · obtain ⟨ho, hs⟩ := hoth_eq j hjl; rw [ho, hs]
      exact denseWatchSliceOk_relocate (hoth_stk j hj hjl) (hm.slices j hj)

private theorem arenaScanRefs_lt_alen (ar : List (BitVec 32)) (alen : Nat) :
    ∀ pos fuel r, r ∈ arenaScanRefs ar alen pos fuel → r < alen
  | _, 0, _, h => by simp [arenaScanRefs] at h
  | pos, fuel + 1, r, h => by
    unfold arenaScanRefs at h; split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · omega
      · exact arenaScanRefs_lt_alen ar alen _ fuel r h'
    · simp at h

public theorem arenaClauseRefs_lt_of_lt {ar : List (BitVec 32)} {alen : Nat} (hal : alen < 2 ^ 30) :
    ∀ r ∈ arenaClauseRefs ar alen, r < 2 ^ 30 := fun r hr =>
  Nat.lt_trans (arenaScanRefs_lt_alen ar alen 0 alen r hr) hal

public theorem watchSliceOk_boundary_of_bit30 {F : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit : Nat}
    (hlt30 : ∀ r ∈ arenaClauseRefs ar al, r < 2 ^ 30) :
    ∀ {p rem q : Nat} {wq : BitVec 32},
      WatchSliceOk F cv al ar wstk lit p rem →
      p ≤ q → q < p + rem → wstk[q]? = some wq →
      (wq &&& 0xC0000000#32) = 0x40000000#32 →
      WatchBoundary wstk p rem q
  | _, _, _, _, .empty, _, hq, _, _ => by omega
  | p, _, q, wq, .bin hp hf _ _ _ rest, hpq, hq, hwq, htag => by
    rcases Nat.eq_or_lt_of_le hpq with rfl | hgt
    · rw [hp] at hwq; cases hwq
      have h0 : (wq &&& 0x80000000#32) = 0#32 := by
        rw [show (0x80000000#32 : BitVec 32) = 0xC0000000#32 &&& 0x80000000#32 by decide,
          ← BitVec.and_assoc, htag]; decide
      exact absurd h0 hf
    · exact .bin hp hf (watchSliceOk_boundary_of_bit30 hlt30 rest (by omega) (by omega) hwq htag)
  | p, _, q, wq, .large hp0 hp1 hnb hlt href rest, hpq, hq, hwq, htag => by
    rcases Nat.eq_or_lt_of_le hpq with rfl | hgt
    · exact .here p _
    · rcases Nat.eq_or_lt_of_le (show p + 1 ≤ q by omega) with rfl | hgt2
      · rw [hp1] at hwq; cases hwq
        have h30 := hlt30 _ href
        have h0 : (wq &&& 0xC0000000#32) = 0#32 := by
          apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
          rw [BitVec.toNat_and, show (0#32 : BitVec 32).toNat = 0 from rfl,
            Nat.testBit_and, Nat.zero_testBit]
          by_cases hk : k < 30
          · have hc : (0xC0000000#32 : BitVec 32).toNat.testBit k = false := by
              rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
                k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨
                k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨
                k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl <;> decide
            rw [hc, Bool.and_false]
          · have hk30 : 30 ≤ k := Nat.le_of_not_lt hk
            have hwlt : wq.toNat < 2 ^ k :=
              Nat.lt_of_lt_of_le h30 (Nat.pow_le_pow_right (by decide) hk30)
            have hwbit : wq.toNat.testBit k = false := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hwlt]; rfl
            rw [hwbit, Bool.false_and]
        exact absurd (htag.symm.trans h0) (by decide)
      · exact .large hp0 hp1 hnb hlt
          (watchSliceOk_boundary_of_bit30 hlt30 rest (by omega) (by omega) hwq htag)

public theorem arenaWatchLargePairs_erase1 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem q : Nat} {wq : BitVec 32}
    (hq_ge : p ≤ q) (hq_lt : q < p + rem)
    (hwq : wstk[q]? = some wq) (hqbin : (wq &&& 0x80000000#32) ≠ 0#32)
    (hpre : ∀ idx, p ≤ idx → idx < q → wstk'[idx]? = wstk[idx]?)
    (hsh : ∀ idx, q ≤ idx → idx < p + rem - 1 → wstk'[idx]? = wstk[idx + 1]?)
    (hslice : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    Spec.Arena.arenaWatchLargePairs wstk' p (rem - 1) =
      Spec.Arena.arenaWatchLargePairs wstk p rem := by
  induction hslice with
  | empty => omega
  | @bin p rem' w0 hp hf _ _ _ _ ih =>
    have h2 : Spec.Arena.arenaWatchLargePairs wstk p (rem' + 1) =
        Spec.Arena.arenaWatchLargePairs wstk (p + 1) rem' := by
      rw [arenaWatchLargePairs_succ]; simp only [hp, Option.getD_some, hf, ↓reduceIte]
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hpq
    · rw [h2]; exact arenaWatchLargePairs_congr_slice fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsh (p + j) (by omega) (by omega)
    · have hp' : wstk'[p]? = some w0 := by rw [hpre p (Nat.le_refl _) hpq, hp]
      have h1 : Spec.Arena.arenaWatchLargePairs wstk' p (rem' + 1 - 1) =
          Spec.Arena.arenaWatchLargePairs wstk' (p + 1) (rem' - 1) := by
        rw [show rem' + 1 - 1 = (rem' - 1) + 1 by omega, arenaWatchLargePairs_succ]
        simp only [hp', Option.getD_some, hf, ↓reduceIte]
      rw [h1, h2]
      exact ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
        (fun i h1 h2 => hsh i h1 (by omega))
  | @large p rem' w0 cr hp0 hp1 hnb hlt _ _ ih =>
    rcases Nat.eq_or_lt_of_le hq_ge with rfl | hgt
    · rw [hp0] at hwq; cases hwq; exact absurd hnb hqbin
    · rcases Nat.eq_or_lt_of_le (show p + 1 ≤ q by omega) with rfl | hgt2
      · rw [hp1] at hwq; cases hwq; exact absurd (wt_bv32_and_8000_of_lt hlt) hqbin
      · have h1 : Spec.Arena.arenaWatchLargePairs wstk' p (rem' + 2 - 1) =
            (w0, cr) :: Spec.Arena.arenaWatchLargePairs wstk' (p + 2) (rem' - 1) := by
          rw [show rem' + 2 - 1 = (rem' - 1 + 1) + 1 by omega, arenaWatchLargePairs_succ]
          simp [hpre p (Nat.le_refl _) (by omega),
            hpre (p + 1) (by omega) (by omega), hp0, hp1, hnb]
        have h2 : Spec.Arena.arenaWatchLargePairs wstk p (rem' + 2) =
            (w0, cr) :: Spec.Arena.arenaWatchLargePairs wstk (p + 2) rem' := by
          rw [show rem' + 2 = (rem' + 1) + 1 by omega, arenaWatchLargePairs_succ]
          simp [hp0, hp1, hnb]
        rw [h1, h2]; congr 1
        exact ih (by omega) (by omega) (fun i h1 h2 => hpre i (by omega) h2)
          (fun i h1 h2 => hsh i h1 (by omega))

public theorem arenaWatchLargePairs_erase2 {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p rem q : Nat} {w0 cref : BitVec 32}
    (hslice : WatchSliceOk F_cur cv al ar wstk lit p rem)
    (hbd : WatchBoundary wstk p rem q) (hq : q + 2 ≤ p + rem)
    (hw0 : wstk[q]? = some w0) (hcr : wstk[q + 1]? = some cref)
    (hlg : (w0 &&& 0x80000000#32) = 0#32)
    (hpre : ∀ idx, p ≤ idx → idx < q → wstk'[idx]? = wstk[idx]?)
    (hsh : ∀ idx, q ≤ idx → idx < p + rem - 2 → wstk'[idx]? = wstk[idx + 2]?) :
    ∃ pre post,
      Spec.Arena.arenaWatchLargePairs wstk p rem = pre ++ (w0, cref) :: post ∧
      Spec.Arena.arenaWatchLargePairs wstk' p (rem - 2) = pre ++ post := by
  induction hslice with
  | empty => have := watchBoundary_le hbd; omega
  | @bin p rem' wbin hw hbin _ _ _ _ ih =>
    rcases Nat.eq_or_lt_of_le (watchBoundary_le hbd).1 with rfl | hpq
    · rw [hw] at hw0; cases hw0; exact absurd hlg hbin
    · have hbd' : WatchBoundary wstk (p + 1) rem' q := by
        cases hbd with
        | here => omega
        | bin _ _ r => exact r
        | large h => rw [hw] at h; cases h; contradiction
      obtain ⟨pre, post, h1, h2⟩ := ih hbd' (by omega)
        (fun i _ h => hpre i (by omega) h) (fun i h _ => hsh i h (by omega))
      have hp1 : wstk'[p]? = some wbin := by rw [hpre p (Nat.le_refl p) hpq, hw]
      refine ⟨pre, post, ?_, ?_⟩
      · rw [arenaWatchLargePairs_succ]; simp [hw, hbin, h1]
      · rw [show rem' + 1 - 2 = (rem' - 2) + 1 by omega, arenaWatchLargePairs_succ]
        simp [hp1, hbin, h2]
  | @large p rem' w0' cr' hw0' hw1' hlg' _ _ _ ih =>
    rcases Nat.eq_or_lt_of_le (watchBoundary_le hbd).1 with rfl | hpq
    · rw [hw0'] at hw0; cases hw0; rw [hw1'] at hcr; cases hcr
      refine ⟨[], Spec.Arena.arenaWatchLargePairs wstk (p + 2) rem', ?_, ?_⟩
      · rw [show rem' + 2 = (rem' + 1) + 1 by omega, arenaWatchLargePairs_succ]
        simp [hw0', hw1', hlg']
      · simp; exact arenaWatchLargePairs_congr_slice fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 2 j] using hsh (p + j) (by omega) (by omega)
    · have hbd' : WatchBoundary wstk (p + 2) rem' q := by
        cases hbd with
        | here => omega
        | bin h => rw [hw0'] at h; cases h; contradiction
        | large _ _ _ _ r => exact r
      have hqge := (watchBoundary_le hbd').1
      obtain ⟨pre, post, h1, h2⟩ := ih hbd' (by omega)
        (fun i _ h => hpre i (by omega) h) (fun i h _ => hsh i h (by omega))
      have hp0 : wstk'[p]? = some w0' := by rw [hpre p (Nat.le_refl p) (by omega), hw0']
      have hp1 : wstk'[p + 1]? = some cr' := by rw [hpre (p + 1) (by omega) (by omega), hw1']
      refine ⟨(w0', cr') :: pre, post, ?_, ?_⟩
      · rw [show rem' + 2 = (rem' + 1) + 1 by omega, arenaWatchLargePairs_succ]
        simp [hw0', hw1', hlg', h1]
      · rw [show rem' + 2 - 2 = (rem' - 2 + 1) + 1 by omega, arenaWatchLargePairs_succ]
        simp [hp0, hp1, hlg', h2]

end LeanQbe.T.Examples.Kissat.Proofs.Watch