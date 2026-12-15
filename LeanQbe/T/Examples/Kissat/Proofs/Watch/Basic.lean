/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAutoLemmas
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Pure Helpers & Watch Invariants for `Proofs.Watch` (`Proofs.Watch.Basic`)

Provides:
1. Array-footprint tag membership/nodup/subset lemmas and `ArrLensOk` / `WatchHdrBounds` helpers.
2. Pure `BitVec`, index, and bitmask arithmetic helpers.
3. 32-bit array splitting and 64-bit pair load/store helpers (`FC.u32PairToU64`).
4. `WatchStackLayout`, `WatchSliceOk`, `DenseWatchSliceOk`, `ModeWatchesInv`,
   `FactorWatchSliceOk`, `FactorWatchesInv`, `BinFlushSliceOk` helpers.

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Watch

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch

/-! ## 1. Array-Footprint Tag Lists & `ArrLensOk` / Header Helpers -/

public theorem watchBaseArrs_length : watchBaseArrs.length = 2 := by decide
public theorem watchBaseArrs_nodup : watchBaseArrs.Nodup := by decide
public theorem watchPushArrs_length : watchPushArrs.length = 3 := by decide
public theorem watchPushArrs_nodup : watchPushArrs.Nodup := by decide
public theorem deleteBinaryArrs_length : deleteBinaryArrs.length = 3 := by decide
public theorem deleteBinaryArrs_nodup : deleteBinaryArrs.Nodup := by decide
public theorem prioBinArrs_length : prioBinArrs.length = 3 := by decide
public theorem prioBinArrs_nodup : prioBinArrs.Nodup := by decide
public theorem hasTernaryArrs_length : hasTernaryArrs.length = 4 := by decide
public theorem hasTernaryArrs_nodup : hasTernaryArrs.Nodup := by decide

public theorem watchBaseArrs_subset_watchPushArrs : watchBaseArrs ⊆ watchPushArrs := by decide
public theorem watchBaseArrs_subset_deleteBinaryArrs :
    watchBaseArrs ⊆ deleteBinaryArrs := by decide
public theorem watchBaseArrs_subset_prioBinArrs : watchBaseArrs ⊆ prioBinArrs := by decide
public theorem watchBaseArrs_subset_hasTernaryArrs : watchBaseArrs ⊆ hasTernaryArrs := by decide

public theorem wt_arrLensOk_get {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} (ha : a ∈ as) :
    (vs a).length = expectedArrLen h a :=
  hl a ha

public theorem wt_arrLensOk_congr_hdr {h h' : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hc : h.CfgEq h') (hl : ArrLensOk h as vs) : ArrLensOk h' as vs := by
  intro a ha
  rw [expectedArrLen_congr_hdr hc a]
  exact hl a ha

public theorem wt_arrLensOk_mono {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hl : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hl a (hsub ha)

public theorem wt_arrLensOk_set {h : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals}
    (hl : ArrLensOk h as vs) {a : ArrayFieldTag} {xs : List (Val a.elemTy)}
    (hxs : xs.length = expectedArrLen h a) : ArrLensOk h as (vs.set a xs) := by
  intro b hb
  by_cases hba : b = a
  · subst hba; simpa [ArrVals.get_set_self] using hxs
  · rw [ArrVals.get_set_ne vs hba xs]; exact hl b hb

public theorem wt_defragHdr_cfgEq (h : FullHdr) (wlen' : BitVec 64) :
    h.CfgEq (defragHdr h wlen') := rfl

public theorem wt_pushWatchHdr_cfgEq (h : FullHdr) (wlen' wu' : BitVec 64) :
    h.CfgEq (pushWatchHdr h wlen' wu') := rfl

public theorem wt_deleteBinaryHdr_cfgEq (h : FullHdr) (wu' nb' : BitVec 64) :
    h.CfgEq (deleteBinaryHdr h wu' nb') := rfl

public theorem wt_factorFlushHdr_cfgEq (h : FullHdr) (wlen' wu' : BitVec 64) :
    h.CfgEq (factorFlushHdr h wlen' wu') := rfl

public theorem wt_watchHdrBounds_max_vars_lt32 {h : FullHdr} (hb : WatchHdrBounds h) :
    2 * h.max_vars.toNat < 2 ^ 31 := by
  have := hb.max_vars_lt; unfold dimacsBound at this; omega

public theorem wt_watchHdrBounds_wcap_lt32 {h : FullHdr} (hb : WatchHdrBounds h) :
    h.wcap.toNat < 2 ^ 32 := by
  have := hb.wcap_lt; unfold dimacsBound at this; omega

public theorem wt_watchArenaBounds_arena_cap_lt32 {h : FullHdr} (hb : WatchArenaBounds h) :
    h.arena_cap.toNat < 2 ^ 32 := by
  have := hb.arena_cap_lt; unfold dimacsBound at this; omega

/-! ## 2. Pure `BitVec` & Indexing Arithmetic -/

public theorem wt_bv32_setWidth64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem wt_bv64_setWidth32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem wt_bv32_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem wt_bv64_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem wt_bv32_xor1 (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

public theorem wt_bv64_shl1 {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem wt_bv64_shl1_bv {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat :=
  wt_bv64_shl1 h

public theorem wt_bv64_shl1_lit (x : BitVec 32) :
    (x.setWidth 64 <<< 1#64).toNat = 2 * x.toNat := by
  have hx := x.isLt
  rw [wt_bv64_shl1_bv (by rw [wt_bv32_setWidth64]; omega), wt_bv32_setWidth64]

public theorem wt_bv64_shl1_add1_lit (x : BitVec 32) :
    (x.setWidth 64 <<< 1#64 + 1#64).toNat = 2 * x.toNat + 1 := by
  have hx := x.isLt
  rw [BitVec.toNat_add, wt_bv64_shl1_lit, show (1#64 : BitVec 64).toNat = 1 by rfl,
    Nat.mod_eq_of_lt (by omega)]

public theorem wt_bv64_add1 {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by rfl, Nat.mod_eq_of_lt hx]

public theorem wt_bv64_sub1 {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  bv_alg

public theorem wt_bv32_ne_sent_of_lt {x : BitVec 32} (hlt : x.toNat < 2 ^ 31) :
    x ≠ 0xFFFFFFFF#32 := by
  intro h; rw [h] at hlt; revert hlt; decide

public theorem wt_bv32_mask_7fffffff {x : BitVec 32} (hlt : x.toNat < 2 ^ 31) :
    (x &&& 0x7FFFFFFF#32) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

public theorem wt_bv32_mask_7fffffff_basic (x : BitVec 32) :
    ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 ∧
    (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
  have hbit : ((x &&& 0x7FFFFFFF#32) &&& 0x80000000#32) = 0#32 := by
    rw [BitVec.and_assoc, show (0x7FFFFFFF#32 &&& 0x80000000#32) = 0#32 by decide, BitVec.and_zero]
  have hne : (x &&& 0x7FFFFFFF#32) ≠ 0xFFFFFFFF#32 := by
    intro heq; rw [heq] at hbit; revert hbit; decide
  exact ⟨hbit, hne⟩

public theorem wt_bv32_or_bin_flag {ot : BitVec 32} (hlt : ot.toNat < 2 ^ 31 - 1) :
    let w := ot ||| 0x80000000#32
    (w &&& 0x80000000#32) ≠ 0#32 ∧
    w ≠ 0xFFFFFFFF#32 ∧
    (w &&& 0x7FFFFFFF#32) = ot := by
  intro w
  have hlo : (w &&& 0x7FFFFFFF#32) = ot := by
    rw [BitVec.and_or_distrib_right, show (0x80000000#32 &&& 0x7FFFFFFF#32) = 0#32 by decide,
      BitVec.or_zero, wt_bv32_mask_7fffffff (by omega)]
  have hfl : (w &&& 0x80000000#32) ≠ 0#32 := by
    rw [BitVec.and_or_distrib_right, show (0x80000000#32 &&& 0x80000000#32) = 0x80000000#32 by
      decide]
    intro h
    have hhi := congrArg (fun z => z.getLsbD 31) h
    simp at hhi
  have hne : w ≠ 0xFFFFFFFF#32 := by
    intro h
    have hlo' : (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32) = ot := h ▸ hlo
    rw [show (0xFFFFFFFF#32 &&& 0x7FFFFFFF#32) = 0x7FFFFFFF#32 by decide] at hlo'
    rw [← hlo'] at hlt
    revert hlt; decide
  exact ⟨hfl, hne, hlo⟩

public theorem wt_list_getElem_congr {α : Type} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (heq : i = j) :
    xs[i]'hi = xs[j]'(heq ▸ hi) := by
  subst heq; rfl

/-! ## 3. `array (t := i32)` Splitting & 64-Bit Pair Helpers -/

public theorem array_i32_split_at {a : BitVec 64} {xs : List (Val i32)} (k : Nat) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * (xs.take k).length)) (xs.drop k)) := by
  have h := congrArg (array (t := i32) a) (List.take_append_drop k xs).symm
  rw [array_append] at h
  exact h

public theorem array_i32_split_4 {a : BitVec 64} {xs : List (Val i32)} {k1 k2 k3 : Nat}
    (h1 : k1 ≤ k2) (h2 : k2 ≤ k3) (h3 : k3 ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k1) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k1)) ((xs.drop k1).take (k2 - k1)) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k2)) ((xs.drop k2).take (k3 - k2)) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k3)) (xs.drop k3)) := by
  have ha := array_i32_split_at (a := a) (xs := xs) k1
  rw [show (xs.take k1).length = k1 by rw [List.length_take]; omega] at ha
  have hb := array_i32_split_at (a := a + BitVec.ofNat 64 (4 * k1)) (xs := xs.drop k1) (k2 - k1)
  rw [show ((xs.drop k1).take (k2 - k1)).length = k2 - k1 by
      rw [List.length_take, List.length_drop]; omega,
    List.drop_drop, show k1 + (k2 - k1) = k2 by omega, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 4 * k1 + 4 * (k2 - k1) = 4 * k2 by omega] at hb
  have hc := array_i32_split_at (a := a + BitVec.ofNat 64 (4 * k2)) (xs := xs.drop k2) (k3 - k2)
  rw [show ((xs.drop k2).take (k3 - k2)).length = k3 - k2 by
      rw [List.length_take, List.length_drop]; omega,
    List.drop_drop, show k2 + (k3 - k2) = k3 by omega, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 4 * k2 + 4 * (k3 - k2) = 4 * k3 by omega] at hc
  rw [ha, hb, hc, sep_assoc, sep_assoc]

public theorem array32_focus_pair (a : BitVec 64) (xs : List (Val i32)) {i : Nat}
    (hi : i + 1 < xs.length) :
    array (t := i32) a xs =
      (cell64 (a + BitVec.ofNat 64 (4 * i)) (u32PairToU64 xs[i] xs[i + 1]) ⋆
        (array (t := i32) a (xs.take i) ⋆
          array (t := i32) (a + BitVec.ofNat 64 (4 * i) + 8) (xs.drop (i + 2)))) := by
  have hf := array_focus (t := i32) a xs (i := i) (by omega)
  have hdrop : xs.drop (i + 1) = xs[i + 1] :: xs.drop (i + 2) :=
    List.drop_eq_getElem_cons (by omega)
  change array (t := i32) a xs =
    (cell (t := i32) (a + BitVec.ofNat 64 (4 * i)) xs[i] ⋆
      (array (t := i32) a (xs.take i) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * i) + 4) (xs.drop (i + 1)))) at hf
  rw [hdrop, array_cons] at hf
  have hp8 : a + BitVec.ofNat 64 (4 * i) + 4 + 4 = a + BitVec.ofNat 64 (4 * i) + 8 := by
    rw [BitVec.add_assoc]; rfl
  rw [show BitVec.ofNat 64 i32.bytes = (4 : BitVec 64) from rfl, hp8] at hf
  rw [hf]
  have hcomm :
      (cell (t := i32) (a + BitVec.ofNat 64 (4 * i)) xs[i] ⋆
        (array (t := i32) a (xs.take i) ⋆
          (cell (t := i32) (a + BitVec.ofNat 64 (4 * i) + 4) xs[i + 1] ⋆
            array (t := i32) (a + BitVec.ofNat 64 (4 * i) + 8) (xs.drop (i + 2))))) =
      ((cell (t := i32) (a + BitVec.ofNat 64 (4 * i)) xs[i] ⋆
          cell (t := i32) (a + BitVec.ofNat 64 (4 * i) + 4) xs[i + 1]) ⋆
        (array (t := i32) a (xs.take i) ⋆
          array (t := i32) (a + BitVec.ofNat 64 (4 * i) + 8) (xs.drop (i + 2)))) := by
    sep_perm
  rw [hcomm, cell_i32_pair_eq_cell64]

public theorem array32_set_pair (a : BitVec 64) (xs : List (Val i32)) {i : Nat}
    (hi : i + 1 < xs.length) (x y : Val i32) :
    array (t := i32) a ((xs.set i x).set (i + 1) y) =
      (cell64 (a + BitVec.ofNat 64 (4 * i)) (u32PairToU64 x y) ⋆
        (array (t := i32) a (xs.take i) ⋆
          array (t := i32) (a + BitVec.ofNat 64 (4 * i) + 8) (xs.drop (i + 2)))) := by
  have hi_len : i + 1 < ((xs.set i x).set (i + 1) y).length := by simp [hi]
  have hf := array32_focus_pair a ((xs.set i x).set (i + 1) y) hi_len
  have htake : ((xs.set i x).set (i + 1) y).take i = xs.take i := by
    rw [List.take_set_of_le (by omega), List.take_set_of_le (Nat.le_refl _)]
  have hdrop : ((xs.set i x).set (i + 1) y).drop (i + 2) = xs.drop (i + 2) := by
    rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
  have hx : ((xs.set i x).set (i + 1) y)[i]'(by omega) = x := by
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  have hy : ((xs.set i x).set (i + 1) y)[i + 1]'hi_len = y :=
    List.getElem_set_self (by simp [hi])
  rw [hf, hx, hy, htake, hdrop]

public theorem array32_set_pair_u64 (a : BitVec 64) (xs : List (Val i32)) {i : Nat}
    (hi : i + 1 < xs.length) (v : BitVec 64) :
    array (t := i32) a ((xs.set i (u64ToU32Lo v)).set (i + 1) (u64ToU32Hi v)) =
      (cell64 (a + BitVec.ofNat 64 (4 * i)) v ⋆
        (array (t := i32) a (xs.take i) ⋆
          array (t := i32) (a + BitVec.ofNat 64 (4 * i) + 8) (xs.drop (i + 2)))) := by
  rw [array32_set_pair a xs hi, u32PairToU64_lo_hi v]

/-! ## 4. `watchOff`, `watchSize` & `WatchStackLayout` Helpers -/

public theorem watchOff_set_size_other {wvec : List (BitVec 32)} {l j : Nat}
    (_hne : j ≠ l) (v : BitVec 32) :
    watchOff (wvec.set (2 * l + 1) v) j = watchOff wvec j := by
  unfold watchOff; rw [List.getElem?_set_ne (by omega)]

public theorem watchSize_set_size_other {wvec : List (BitVec 32)} {l j : Nat}
    (hne : j ≠ l) (v : BitVec 32) :
    watchSize (wvec.set (2 * l + 1) v) j = watchSize wvec j := by
  unfold watchSize; rw [List.getElem?_set_ne (by omega)]

public theorem watchOff_set_size_self {wvec : List (BitVec 32)} {l : Nat} (v : BitVec 32) :
    watchOff (wvec.set (2 * l + 1) v) l = watchOff wvec l := by
  unfold watchOff; rw [List.getElem?_set_ne (by omega)]

public theorem watchSize_set_size_self {wvec : List (BitVec 32)} {l : Nat}
    (hl : 2 * l + 1 < wvec.length) (v : BitVec 32) :
    watchSize (wvec.set (2 * l + 1) v) l = v.toNat := by
  unfold watchSize; rw [List.getElem?_set_self hl, Option.getD_some]

public theorem watchStackLayout_reset_empty {cv : Nat} {wvec wstk : List (BitVec 32)}
    (hzero : ∀ l < 2 * cv, watchOff wvec l = 0 ∧ watchSize wvec l = 0) :
    WatchStackLayout cv 1 wvec wstk :=
  { bounds := fun l hl => by obtain ⟨h1, h2⟩ := hzero l hl; omega
    pos_off := fun l hl hp => by obtain ⟨_, h2⟩ := hzero l hl; omega
    disjoint := fun l1 _ hl1 _ _ hp1 _ => by obtain ⟨_, h2⟩ := hzero l1 hl1; omega
    no_sentinel := fun l hl _ hidx => by obtain ⟨_, h2⟩ := hzero l hl; omega }

public theorem watchStackLayout_with_wlen {cv wl1 wl2 : Nat} {wvec wstk1 wstk2 : List (BitVec 32)}
    (hlay : WatchStackLayout cv wl1 wvec wstk1) (hle : wl1 ≤ wl2)
    (hwstk : ∀ l < 2 * cv, ∀ k < watchSize wvec l,
      wstk2[watchOff wvec l + k]? = wstk1[watchOff wvec l + k]?) :
    WatchStackLayout cv wl2 wvec wstk2 :=
  { bounds := fun l hl => Nat.le_trans (hlay.bounds l hl) hle
    pos_off := hlay.pos_off
    disjoint := hlay.disjoint
    no_sentinel := fun l hl k hk => by rw [hwstk l hl k hk]; exact hlay.no_sentinel l hl k hk }

public theorem watchStackLayout_shrink_slice {cv wlen l nsz : Nat}
    {wvec wstk wstk' : List (BitVec 32)}
    (hlay : WatchStackLayout cv wlen wvec wstk)
    (hl : l < 2 * cv) (h2l1 : 2 * l + 1 < wvec.length)
    (hnsz : nsz ≤ watchSize wvec l) (hnsz32 : nsz < 2 ^ 32)
    (hout : ∀ idx, idx < watchOff wvec l ∨ watchOff wvec l + watchSize wvec l ≤ idx →
      wstk'[idx]? = wstk[idx]?)
    (hns : ∀ idx < nsz, wstk'[watchOff wvec l + idx]? ≠ some 0xFFFFFFFF#32) :
    WatchStackLayout cv wlen (wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)) wstk' := by
  let wvec' := wvec.set (2 * l + 1) (BitVec.ofNat 32 nsz)
  have hoff_eq : ∀ j, watchOff wvec' j = watchOff wvec j := fun j => by
    by_cases hj : j = l
    · subst hj; exact watchOff_set_size_self _
    · exact watchOff_set_size_other hj _
  have hsz_self : watchSize wvec' l = nsz := by
    rw [watchSize_set_size_self h2l1, wt_bv32_ofNat hnsz32]
  have hsz_ne : ∀ j, j ≠ l → watchSize wvec' j = watchSize wvec j := fun j hj =>
    watchSize_set_size_other hj _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self]; have := hlay.bounds j hj; omega
    · rw [hsz_ne j hjl]; exact hlay.bounds j hj
  · intro j hj hpos; rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self] at hpos; exact hlay.pos_off j hj (by omega)
    · rw [hsz_ne j hjl] at hpos; exact hlay.pos_off j hj hpos
  · intro j1 j2 hj1 hj2 hne hp1 hp2
    rw [hoff_eq j1, hoff_eq j2]
    by_cases h1 : j1 = l
    · subst h1; rw [hsz_self] at hp1 ⊢; rw [hsz_ne j2 (Ne.symm hne)] at hp2 ⊢
      rcases hlay.disjoint j1 j2 hj1 hj2 hne (by omega) hp2 with hd | hd
      · exact Or.inl (by omega)
      · exact Or.inr hd
    · by_cases h2 : j2 = l
      · subst h2; rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_self] at hp2 ⊢
        rcases hlay.disjoint j1 j2 hj1 hj2 hne hp1 (by omega) with hd | hd
        · exact Or.inl hd
        · exact Or.inr (by omega)
      · rw [hsz_ne j1 h1] at hp1 ⊢; rw [hsz_ne j2 h2] at hp2 ⊢
        exact hlay.disjoint j1 j2 hj1 hj2 hne hp1 hp2
  · intro j hj idx hidx; rw [hoff_eq j]
    by_cases hjl : j = l
    · subst hjl; rw [hsz_self] at hidx; exact hns idx hidx
    · rw [hsz_ne j hjl] at hidx
      by_cases hszl : watchSize wvec l = 0
      · rw [hout (watchOff wvec j + idx) (by omega)]; exact hlay.no_sentinel j hj idx hidx
      · have := hlay.disjoint j l hj hl hjl (by omega) (by omega)
        rw [hout (watchOff wvec j + idx) (by omega)]; exact hlay.no_sentinel j hj idx hidx

/-! ## 5. Watch-Slice, `FactorWatchesInv` & `BinFlushWatchesInv` Helpers -/

public theorem watchSliceOk_step_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hf : (w0 &&& 0x80000000#32) ≠ 0#32) :
    w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    WatchSliceOk F_cur cv al ar wstk lit (p + 1) (rem - 1) := by
  cases h with
  | empty => omega
  | bin hp' _ hne hlt hent hrest =>
    rw [hp] at hp'; cases hp'; exact ⟨hne, hlt, hent, hrest⟩
  | large hp' _ hnb _ _ _ =>
    rw [hp] at hp'; cases hp'; exact absurd hnb hf

public theorem watchSliceOk_step_large {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hnb : (w0 &&& 0x80000000#32) = 0#32) :
    2 ≤ rem ∧ ∃ cref, wstk[p + 1]? = some cref ∧ cref.toNat < 0x80000000 ∧
      cref.toNat ∈ arenaClauseRefs ar al ∧
      WatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2) := by
  cases h with
  | empty => omega
  | bin hp' hf _ _ _ _ =>
    rw [hp] at hp'; cases hp'; exact absurd hnb hf
  | large hp' hp1 _ hlt href hrest =>
    rw [hp] at hp'; cases hp'; exact ⟨by omega, _, hp1, hlt, href, by simpa using hrest⟩

public theorem watchSliceOk_relocate {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
  | @large p rem w0 cref hp hp1 hf hlt href _ ih =>
    exact .large (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1) hf hlt href
      (ih (p' := p' + 2) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))

public theorem watchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hk; omega
  | @bin p rem w0 hp _ hne _ _ _ ih =>
    intro idx hk; cases idx with
    | zero => simpa [hp] using hne
    | succ k =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | @large p rem w0 cref hp hp1 hnb hlt _ _ ih =>
    intro idx hk; match idx with
    | 0 =>
      simpa [hp] using fun heq => by rw [heq] at hnb; revert hnb; decide
    | 1 => simpa [hp1] using wt_bv32_ne_sent_of_lt (by omega : cref.toNat < 2 ^ 31)
    | k + 2 =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

public theorem denseWatchSliceOk_to_watchSliceOk {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hne hlt hent _ ih => exact .bin hp hf hne hlt hent ih
  | occ hp hp1 hf _ hlt href _ ih => exact .large hp hp1 hf hlt href ih

public theorem denseWatchSliceOk_step_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hf : (w0 &&& 0x80000000#32) ≠ 0#32) :
    w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    DenseWatchSliceOk F_cur cv al ar wstk lit (p + 1) (rem - 1) := by
  cases h with
  | empty => omega
  | bin hp' _ hne hlt hent hrest =>
    rw [hp] at hp'; cases hp'; exact ⟨hne, hlt, hent, hrest⟩
  | occ hp' _ hnb _ _ _ _ =>
    rw [hp] at hp'; cases hp'; exact absurd hnb hf

public theorem denseWatchSliceOk_step_occ {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hnb : (w0 &&& 0x80000000#32) = 0#32) :
    2 ≤ rem ∧ ∃ cref, wstk[p + 1]? = some cref ∧ 3 ≤ w0.toNat ∧
      cref.toNat < 0x80000000 ∧ cref.toNat ∈ arenaClauseRefs ar al ∧
      DenseWatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2) := by
  cases h with
  | empty => omega
  | bin hp' hf _ _ _ _ =>
    rw [hp] at hp'; cases hp'; exact absurd hnb hf
  | occ hp' hp1 _ hsz hlt href hrest =>
    rw [hp] at hp'; cases hp'; exact ⟨by omega, _, hp1, hsz, hlt, href, by simpa using hrest⟩

public theorem denseWatchSliceOk_relocate {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
  | @occ p rem w0 cref hp hp1 hf hsz hlt href _ ih =>
    exact .occ (by simpa using (hw 0 (by omega)).trans hp)
      (by simpa using (hw 1 (by omega)).trans hp1) hf hsz hlt href
      (ih (p' := p' + 2) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 2) (by omega))

public theorem denseWatchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 :=
  watchSliceOk_ne_sentinel (denseWatchSliceOk_to_watchSliceOk h)

public theorem modeWatchesInv_layout {F_cur : List (List Nat)} {cv al wl : Nat} {dm : BitVec 64}
    {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    WatchStackLayout cv wl wvec wstk := by
  by_cases hdm : dm = 0#64 <;> simp only [ModeWatchesInv, hdm, ↓reduceIte] at h
  · exact h.layout
  · exact h.layout

public theorem modeWatchesInv_bounds {F_cur : List (List Nat)} {cv al wl : Nat} {dm : BitVec 64}
    {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    ∀ l < 2 * cv, watchOff wvec l + watchSize wvec l ≤ wl :=
  (modeWatchesInv_layout h).bounds

public theorem factorWatchSliceOk_relocate {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : FactorWatchSliceOk F_cur cv al ar wstk lit p rem) :
    FactorWatchSliceOk F_cur cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    exact .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))
  | @occ p rem cref hp hnb hlt href _ ih =>
    exact .occ (by simpa using (hw 0 (by omega)).trans hp) hnb hlt href
      (ih (p' := p' + 1) fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (k + 1) (by omega))

public theorem factorWatchSliceOk_ne_sentinel {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : FactorWatchSliceOk F_cur cv al ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hk; omega
  | @bin p rem w0 hp _ hne _ _ _ ih =>
    intro idx hk; cases idx with
    | zero => simpa [hp] using hne
    | succ k =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | @occ p rem cref hp hnb _ _ _ ih =>
    intro idx hk; cases idx with
    | zero =>
      simpa [hp] using fun heq => by rw [heq] at hnb; revert hnb; decide
    | succ k =>
      have := ih k (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

public theorem binFlushSliceOk_step {F_cur : List (List Nat)} {cv : Nat}
    {wstk : List (BitVec 32)} {lit p rem : Nat}
    (hpos : 0 < rem) (h : BinFlushSliceOk F_cur cv wstk lit p rem) :
    ∃ w0, rem = (rem - 1) + 1 ∧ wstk[p]? = some w0 ∧
      BinFlushSliceOk F_cur cv wstk lit (p + 1) (rem - 1) ∧
      ((w0 &&& 0x80000000#32) ≠ 0#32 →
        w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) := by
  cases h with
  | empty => omega
  | @bin _ r' w0 hp hfl hne hlt hent rest =>
    exact ⟨w0, by omega, hp, by simpa using rest, fun _ => ⟨hne, hlt, hent⟩⟩
  | @nonbin _ r' w0 hp hfl rest =>
    exact ⟨w0, by omega, hp, by simpa using rest, fun hne => absurd hfl hne⟩

public theorem arenaWatchLargePairs_succ (wstk : List (BitVec 32)) (p rem : Nat) :
    Spec.Arena.arenaWatchLargePairs wstk p (rem + 1) =
      if (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
        match rem with
        | 0 => []
        | rem' + 1 =>
          (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) ::
            Spec.Arena.arenaWatchLargePairs wstk (p + 2) rem'
      else Spec.Arena.arenaWatchLargePairs wstk (p + 1) rem := by
  cases rem <;> rfl

public theorem arenaWatchLargePairs_congr_slice {w1 w2 : List (BitVec 32)} :
    ∀ {rem p1 p2 : Nat}, (∀ j < rem, w1[p1 + j]? = w2[p2 + j]?) →
      Spec.Arena.arenaWatchLargePairs w1 p1 rem =
        Spec.Arena.arenaWatchLargePairs w2 p2 rem
  | 0, _, _, _ => rfl
  | r + 1, p1, p2, heq => by
    have h0 : w1[p1]?.getD 0#32 = w2[p2]?.getD 0#32 := by
      have := heq 0 (by omega); simp only [Nat.add_zero] at this; rw [this]
    rw [arenaWatchLargePairs_succ, arenaWatchLargePairs_succ, h0]
    by_cases hfl : (w2[p2]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl
      | succ r' =>
        dsimp only; rw [show w1[p1 + 1]?.getD 0#32 = w2[p2 + 1]?.getD 0#32 by rw [heq 1 (by omega)]]
        congr 1; exact arenaWatchLargePairs_congr_slice fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 2 j] using heq (j + 2) (by omega)
    · simp only [hfl, ↓reduceIte]
      exact arenaWatchLargePairs_congr_slice fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq (j + 1) (by omega)

public theorem arenaWatchLargePairs_append_slice {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p n1 : Nat} (n2 : Nat)
    (h1 : WatchSliceOk F_cur cv al ar wstk lit p n1) :
    Spec.Arena.arenaWatchLargePairs wstk p (n1 + n2) =
      Spec.Arena.arenaWatchLargePairs wstk p n1 ++
        Spec.Arena.arenaWatchLargePairs wstk (p + n1) n2 := by
  induction h1 with
  | empty => simp [Spec.Arena.arenaWatchLargePairs]
  | @bin p rem w0 hp hflag _ _ _ _ ih =>
    have h1' : Spec.Arena.arenaWatchLargePairs wstk p (rem + 1 + n2) =
        Spec.Arena.arenaWatchLargePairs wstk (p + 1) (rem + n2) := by
      rw [show rem + 1 + n2 = (rem + n2) + 1 by omega, arenaWatchLargePairs_succ]
      simp only [hp, Option.getD_some, hflag, ↓reduceIte]
    have h2' : Spec.Arena.arenaWatchLargePairs wstk p (rem + 1) =
        Spec.Arena.arenaWatchLargePairs wstk (p + 1) rem := by
      rw [arenaWatchLargePairs_succ]; simp only [hp, Option.getD_some, hflag, ↓reduceIte]
    rw [h1', h2', show p + (rem + 1) = p + 1 + rem by omega]; exact ih
  | @large p rem w0 cr hp0 hp1 hflag _ _ _ ih =>
    have h1' : Spec.Arena.arenaWatchLargePairs wstk p (rem + 2 + n2) =
        (w0, cr) :: Spec.Arena.arenaWatchLargePairs wstk (p + 2) (rem + n2) := by
      rw [show rem + 2 + n2 = (rem + n2 + 1) + 1 by omega, arenaWatchLargePairs_succ]
      simp [hp0, hp1, hflag]
    have h2' : Spec.Arena.arenaWatchLargePairs wstk p (rem + 2) =
        (w0, cr) :: Spec.Arena.arenaWatchLargePairs wstk (p + 2) rem := by
      rw [show rem + 2 = (rem + 1) + 1 by omega, arenaWatchLargePairs_succ]
      simp [hp0, hp1, hflag]
    rw [h1', h2', show p + (rem + 2) = p + 2 + rem by omega, List.cons_append, ih]

/-! ## 6. Watch-Vector Defrag/Sort Specializations of `Proofs.Lib.SortKit` -/

export LeanQbe.T.Examples.Kissat.Proofs.Lib.SortKit
  (swapIdx swapIdx_eq_set swapIdx_length swapIdx_getElem_self swapIdx_getElem_other
   swapIdx_getElem?_other swapIdx_perm list_perm_take_of_drop_eq perm_of_nodup_subset_len)

@[expose] public def WsCovers (ws : List (BitVec 32)) (n nlits : Nat)
    (sz : Nat → Nat) : Prop :=
  (∀ j < n, wsVal ws j < nlits ∧ 0 < sz (wsVal ws j)) ∧
  (∀ a < n, ∀ b < n, a ≠ b → wsVal ws a ≠ wsVal ws b) ∧
  (∀ l < nlits, 0 < sz l → ∃ j < n, wsVal ws j = l)

@[expose] public def SplitLe (key : Nat → Nat) (ws : List (BitVec 32)) (lo n : Nat) : Prop :=
  ∀ i < lo, ∀ j, lo ≤ j → j < n → key (wsVal ws i) ≤ key (wsVal ws j)

public theorem wsVal_getElem {xs : List (BitVec 32)} {i : Nat} (hi : i < xs.length) :
    wsVal xs i = (xs[i]'hi).toNat := by
  unfold wsVal; rw [List.getElem?_eq_getElem hi, Option.getD_some]

public theorem wsVal_lt_2p32 (xs : List (BitVec 32)) (i : Nat) : wsVal xs i < 2 ^ 32 :=
  (xs[i]?.getD 0#32).isLt

public theorem wsVal_swap {xs : List (BitVec 32)} {i j k : Nat}
    (hi : i < xs.length) (hj : j < xs.length) :
    wsVal (swapIdx xs i j) k =
      if k = i then wsVal xs j
      else if k = j then wsVal xs i
      else wsVal xs k := by
  unfold wsVal; rw [Lib.SortKit.swapIdx_getD 0#32 hi hj]
  split <;> try rfl
  split <;> rfl

public theorem wsCovers_swap {ws : List (BitVec 32)} {n nlits : Nat} {sz : Nat → Nat}
    (hcov : WsCovers ws n nlits sz) {i j : Nat} (hi : i < n) (hj : j < n)
    (hil : i < ws.length) (hjl : j < ws.length) :
    WsCovers (swapIdx ws i j) n nlits sz :=
  Lib.SortKit.idxCovers_swap (active := fun l => 0 < sz l) hcov hi hj hil hjl

public theorem wsCovers_of_perm_suffix {ws ws' : List (BitVec 32)} {n nlits : Nat}
    {sz : Nat → Nat}
    (hcov : WsCovers ws n nlits sz) (hperm : (ws'.take n).Perm (ws.take n))
    (hle : n ≤ ws.length) (hle' : n ≤ ws'.length) :
    WsCovers ws' n nlits sz :=
  Lib.SortKit.idxCovers_of_perm_take (active := fun l => 0 < sz l) hcov hperm hle hle'

public theorem wsortMaxHeap_root_ge {wvec ws : List (BitVec 32)} {n : Nat}
    (hmh : Spec.Watch.WsortMaxHeap wvec ws 0 n) (_hn : 0 < n) :
    ∀ j < n, watchOff wvec (wsVal ws j) ≤ watchOff wvec (wsVal ws 0) :=
  Lib.SortKit.natMaxHeap_root_ge (key := fun ys k => watchOff wvec (wsVal ys k)) hmh

public theorem wvec_set_even_eq {wvec : List (BitVec 32)} {l : Nat} {v : BitVec 32}
    (hl : 2 * l < wvec.length) :
    ∀ j,
      (wvec.set (2 * l) v)[2 * j + 1]? = wvec[2 * j + 1]? ∧
      (j ≠ l → (wvec.set (2 * l) v)[2 * j]? = wvec[2 * j]?) ∧
      (wvec.set (2 * l) v)[2 * l]? = some v :=
  Lib.SortKit.list_set_even_eq hl

public theorem wvec_set_odd_eq {wvec : List (BitVec 32)} {l : Nat} {v : BitVec 32}
    (hl : 2 * l + 1 < wvec.length) :
    ∀ j,
      (wvec.set (2 * l + 1) v)[2 * j]? = wvec[2 * j]? ∧
      (j ≠ l → (wvec.set (2 * l + 1) v)[2 * j + 1]? = wvec[2 * j + 1]?) ∧
      (wvec.set (2 * l + 1) v)[2 * l + 1]? = some v :=
  Lib.SortKit.list_set_odd_eq hl

end LeanQbe.T.Examples.Kissat.Proofs.Watch
