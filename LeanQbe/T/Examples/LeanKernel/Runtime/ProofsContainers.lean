/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
public import LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
public import LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Container & RAII WP Soundness Proofs (`Examples/LeanKernel/Runtime/ProofsContainers`)

`Γ`-parametric FrameCalc WP soundness proofs (`framecalc.check true`, `<= std3`, `0` `sorry`)
for `LK-2a` runtime containers and `lean::object_ref` RAII conservation:
1. **`ObjectRef` (`CopySem` + `RcOwned`)**:
   - `lean__borrow_ref_const_wp`, `lean__take_ref_by_val_wp`, `lean__make_shared_ref_wp`,
     `lk_objref_copy_roundtrip_wp`, `lk_objref_nrvo_make_wp`.
   - `lkTwoZoneOwnedRep`: concrete `Rep.RcOwnedRep` over `LkTwoZoneInv rt H_heap H_persist`
     with `inc`/`dec` cancellation and scalar / persistent no-op corollaries.
2. **`Buffer` (`LkU64Buf`)**:
   - `lk_buf8_init_wp`, `lk_buf8_get_wp`, `lk_buf8_pop_wp`, `lk_buf8_destroy_wp`.
3. **Persistent `RbMap` (`LkCtor(color, 3, 8)`)**:
   - `lk_rb_empty_wp`, `lk_rb_is_empty_wp`, `lk_rb_is_red_wp`,
     `lk_rb_find_or_wp`, `lk_rb_contains_wp`, `lk_rb_find_wp`.
4. **`HashMap`, `LkPtrPairSet`, `LkReplaceCache16`**:
   - `lk_hmap_init_wp`, `lk_hmap_destroy_wp`, `lk_pset_init_wp`, `lk_pset_destroy_wp`,
     `lk_rcache16_init_wp`, `lk_rcache16_lookup_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ObjectRef
open LeanQbe.T.Examples.LeanKernel.Runtime.Buffer
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers (RC Conservation, BitVec, List, Spatial Focusing) -/

private theorem isTaggedScalar_iff_and1_ne (p : BitVec 64) :
    isTaggedScalar p = true ↔ (p &&& 1#64) ≠ 0#64 := by
  unfold isTaggedScalar
  simp [bne_iff_ne]

private theorem isTaggedScalar_false_iff_and1_eq (p : BitVec 64) :
    isTaggedScalar p = false ↔ (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar
  simp [bne_eq_false_iff_eq]

private theorem isTaggedScalar_one : isTaggedScalar 1#64 = true := by decide

private theorem bytes_scalarToBytes_i64 (a v : BitVec 64) :
    bytes a (scalarToBytes i64 v) = cell64 a v := by
  show bytes a (Int.toBytes 8 (BitVec.setWidth 64 v).toInt) = bytes a (Int.toBytes 8 v.toInt)
  rw [BitVec.setWidth_eq]

private theorem bv8_setWidth32_eq_one_iff (t : BitVec 8) :
    t.setWidth 32 = 1#32 ↔ t = 1#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := t.isLt; omega)] at htn
    exact htn
  · rintro rfl; decide

private theorem lkRcBandOk_step {h : LeanObjHdr} {k : Nat}
    (hok : h.rc = 0#32 ∨ 2 ^ 31 ≤ h.rc.toNat ∨ h.rc.toNat + (k + 1) < 2 ^ 31) :
    (lkIncRcN h 1).rc = 0#32 ∨ 2 ^ 31 ≤ (lkIncRcN h 1).rc.toNat ∨
      (lkIncRcN h 1).rc.toNat + k < 2 ^ 31 := by
  rcases hok with h0 | hge | hlt
  · left; rw [lkIncRcN_persistent_noop h 1 h0]; exact h0
  · right; left; rw [lkIncRcN_stuck_frozen h 1 hge]; exact hge
  · by_cases h0 : h.rc = 0#32
    · left; rw [lkIncRcN_persistent_noop h 1 h0]; exact h0
    · right; right
      have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32 ∨ 2 ^ 31 ≤ h.rc.toNat) := by
        intro hc; rcases hc with h1 | hz | hge
        · omega
        · exact h0 hz
        · omega
      have h1 : h.rc.toNat + 1 < 2 ^ 31 := by omega
      unfold lkIncRcN
      simp only [hnot1, h1, ↓reduceIte]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega

private theorem lkDecRc1_incRc1_cancel_any (h : LeanObjHdr)
    (hok : h.rc = 0#32 ∨ 2 ^ 31 ≤ h.rc.toNat ∨ h.rc.toNat + 1 < 2 ^ 31) :
    lkDecRc1 (lkIncRcN h 1) = h := by
  rcases hok with h0 | hge | hlt
  · rw [lkIncRcN_persistent_noop h 1 h0, lkDecRc1_persistent_noop h h0]
  · rw [lkIncRcN_stuck_frozen h 1 hge, lkDecRc1_stuck_frozen h hge]
  · exact lkDecRc1_incRc1_cancel h hlt

private theorem getD_eq_getElem {α : Type} {l : List α} {i : Nat} {d : α}
    (h : i < l.length) : l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem list_eq_replicate_of_all {α : Type} {xs : List α} {n : Nat} {v : α}
    (hlen : xs.length = n) (hall : ∀ j, j < n → xs[j]? = some v) :
    xs = List.replicate n v := by
  apply List.ext_getElem
  · rw [hlen, List.length_replicate]
  · intro i hi1 hi2
    have hget := hall i (by omega)
    rw [List.getElem?_eq_getElem hi1] at hget
    rw [Option.some.inj hget, List.getElem_replicate]

private theorem lkHeapObjsMem_focus {H : LkHeapMap} {addrs : List (BitVec 64)}
    {p : BitVec 64} {e : LkHeapObj}
    (hp : H p = some e) (hmem : p ∈ addrs) :
    ∃ Rest : Mem 64 → Prop, lkHeapObjsMem H addrs = (e.atPtr p ⋆ Rest) := by
  induction addrs with
  | nil => nomatch hmem
  | cons a as ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · refine ⟨lkHeapObjsMem H as, ?_⟩
      simp only [lkHeapObjsMem, hp]
    · obtain ⟨Rest, hEq⟩ := ih htail
      refine ⟨(match H a with | some o => o.atPtr a | none => fun _ => False) ⋆ Rest, ?_⟩
      simp only [lkHeapObjsMem, hEq]
      sep_ac

private theorem rbNode_focus_cells {H : LkHeapMap} {addrs : List (BitVec 64)}
    {cur lp rp v k : BitVec 64} {e : LkHeapObj} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : H cur = some e) (hmem : cur ∈ addrs)
    (hpay : e.pay = .ctor [lp, rp, v] (scalarToBytes i64 k))
    (hm : (lkHeapObjsMem H addrs ⋆ R) m) :
    ∃ Rest : Mem 64 → Prop,
      (cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
       cell64 (cur + 24#64) v ⋆ cell64 (cur + 32#64) k ⋆ Rest) m := by
  obtain ⟨RestH, hEq⟩ := lkHeapObjsMem_focus hp hmem
  rw [hEq] at hm
  unfold LkHeapObj.atPtr at hm
  rw [hpay] at hm
  dsimp only [LkObjPayload.atPtr, List.length_cons, List.length_nil] at hm
  rw [array64_cons, array64_cons, array64_cons, array64_nil,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    BitVec.add_assoc, show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show BitVec.ofNat 64 (8 + 3 * 8) = 32#64 by decide,
    bytes_scalarToBytes_i64] at hm
  refine ⟨LeanObjHdr.bytesRep.atPtr cur e.hdr ⋆
    region (cur + BitVec.ofNat 64 (8 + 3 * 8 + (scalarToBytes i64 k).length))
      (e.cap - (8 + 3 * 8 + (scalarToBytes i64 k).length)) ⋆ RestH ⋆ R, ?_⟩
  framecalc using hm

private theorem lkRcBandOk_weaken {h : LeanObjHdr} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (hok : h.rc = 0#32 ∨ 2 ^ 31 ≤ h.rc.toNat ∨ h.rc.toNat + k₂ < 2 ^ 31) :
    h.rc = 0#32 ∨ 2 ^ 31 ≤ h.rc.toNat ∨ h.rc.toNat + k₁ < 2 ^ 31 := by
  rcases hok with h0 | hge | hlt
  · exact Or.inl h0
  · exact Or.inr (Or.inl hge)
  · exact Or.inr (Or.inr (by omega))

private theorem bv64_add1_of_lt16 (i : BitVec 64) (h : i.toNat < 16) :
    (i + 1#64).toNat = i.toNat + 1 :=
  bv64_add1_toNat (by omega)

/-! ## 2. `ObjectRef` (`CopySem` + `RcOwned` Two-Zone Conservation) -/

public section

@[expose] def lkBorrowRefConstSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ => Q (o, ()) m

@[expose] def lkTakeRefByValSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q (o, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 hdr) ⋆ R) m' → Q (o, ()) m'

@[expose] def lkMakeSharedRefSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q (o, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkIncRcN hdr 1) ⋆ R) m' → Q (o, ()) m'

@[expose] def lkObjrefCopyRoundtripSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then
      Q (o, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (hdr.rc = 0#32 ∨ 2 ^ 31 ≤ hdr.rc.toNat ∨ hdr.rc.toNat + 5 < 2 ^ 31) ∧
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m' → Q (o, ()) m'

@[expose] def lkObjrefNrvoMakeSpec : Spec [i64] [i64] :=
  lkMakeSharedRefSpec

theorem lean__borrow_ref_const_wp (Γ : Env) :
    ∀ xs m Q X, lkBorrowRefConstSpec xs m Q X →
      Func.wp Γ lean__borrow_ref_const.body xs m Q X := by
  rintro ⟨o, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lean__borrow_ref_const, lean__borrow_ref_const_body, wp, vals, Arg.val]
  exact hQ

theorem lean__take_ref_by_val_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec) :
    ∀ xs m Q X, lkTakeRefByValSpec xs m Q X →
      Func.wp Γ lean__take_ref_by_val.body xs m Q X := by
  rintro ⟨o, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lean__take_ref_by_val, lean__take_ref_by_val_body]
  unfold lkTakeRefByValSpec at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · simp only [hskip, ↓reduceIte] at hspec
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]
        simp only [hskip, ↓reduceIte]
        exact hspec
  · simp only [hskip, ↓reduceIte] at hspec
    rcases hspec with ⟨hdr, R, hm, hQ⟩
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]
        simp only [hskip, ↓reduceIte]
        refine ⟨hdr, R, hm, fun m' hm' => ?_⟩
        exact hQ m' hm'

theorem lean__make_shared_ref_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkMakeSharedRefSpec xs m Q X →
      Func.wp Γ lean__make_shared_ref.body xs m Q X := by
  rintro ⟨o, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lean__make_shared_ref, lean__make_shared_ref_body]
  unfold lkMakeSharedRefSpec at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · simp only [hskip, ↓reduceIte] at hspec
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]
        simp only [hskip, ↓reduceIte]
        sym => fsteps
  · simp only [hskip, ↓reduceIte] at hspec
    rcases hspec with ⟨hdr, R, hm, hQ⟩
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]
        simp only [hskip, ↓reduceIte]
        refine ⟨hdr, R, hm, fun m' hm' => ?_⟩
        sym =>
          fsteps
          tactic => exact hm'

/-- `lk_objref_copy_roundtrip` returns `o` unchanged and restores the exact original
`LeanObjHdr` (`0` RC drift, `0` leaks) across scalars, persistent (`m_rc = 0`),
sticky (`≥ 2^31`), and live ST objects (`rc + 5 < 2^31`). -/
theorem lk_objref_copy_roundtrip_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec)
    (hBorrow : Γ.Has "lean__borrow_ref_const" lkBorrowRefConstSpec)
    (hTake : Γ.Has "lean__take_ref_by_val" lkTakeRefByValSpec) :
    ∀ xs m Q X, lkObjrefCopyRoundtripSpec xs m Q X →
      Func.wp Γ lk_objref_copy_roundtrip.body xs m Q X := by
  rintro ⟨o, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_objref_copy_roundtrip, lk_objref_copy_roundtrip_body]
  unfold lkObjrefCopyRoundtripSpec at hspec
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · simp only [hskip, ↓reduceIte] at hspec
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hBorrow _ _ _ _ ?_
        dsimp only [lkBorrowRefConstSpec, vals, Arg.val]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hTake _ _ _ _ ?_
        dsimp only [lkTakeRefByValSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
      fsteps
  · simp only [hskip, ↓reduceIte] at hspec
    rcases hspec with ⟨hdr, R, hok0, hm, hQ⟩
    let h1 := lkIncRcN hdr 1
    let h2 := lkIncRcN h1 1
    let h3 := lkIncRcN h2 1
    let h4 := lkIncRcN h3 1
    have hok1 : h1.rc = 0#32 ∨ 2 ^ 31 ≤ h1.rc.toNat ∨ h1.rc.toNat + 4 < 2 ^ 31 :=
      lkRcBandOk_step (k := 4) hok0
    have hok2 : h2.rc = 0#32 ∨ 2 ^ 31 ≤ h2.rc.toNat ∨ h2.rc.toNat + 3 < 2 ^ 31 :=
      lkRcBandOk_step (k := 3) hok1
    have hok3 : h3.rc = 0#32 ∨ 2 ^ 31 ≤ h3.rc.toNat ∨ h3.rc.toNat + 2 < 2 ^ 31 :=
      lkRcBandOk_step (k := 2) hok2
    have hc4 : lkDecRc1 h4 = h3 :=
      lkDecRc1_incRc1_cancel_any h3 (lkRcBandOk_weaken (by omega) hok3)
    have hc3 : lkDecRc1 h3 = h2 :=
      lkDecRc1_incRc1_cancel_any h2 (lkRcBandOk_weaken (by omega) hok2)
    have hc2 : lkDecRc1 h2 = h1 :=
      lkDecRc1_incRc1_cancel_any h1 (lkRcBandOk_weaken (by omega) hok1)
    have hc1 : lkDecRc1 h1 = hdr :=
      lkDecRc1_incRc1_cancel_any hdr (lkRcBandOk_weaken (by omega) hok0)
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨hdr, R, hm, fun m1 hm1 => ?_⟩
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h1, R, hm1, fun m2 hm2 => ?_⟩
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h2, R, hm2, fun m3 hm3 => ?_⟩
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h3, R, hm3, fun m4 hm4 => ?_⟩
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h4, R, hm4, fun m5 hm5 => ?_⟩; rw [hc4] at hm5
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hBorrow _ _ _ _ ?_
        dsimp only [lkBorrowRefConstSpec, vals, Arg.val]
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h3, R, hm5, fun m6 hm6 => ?_⟩
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hTake _ _ _ _ ?_
        dsimp only [lkTakeRefByValSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h4, R, hm6, fun m7 hm7 => ?_⟩; rw [hc4] at hm7
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h3, R, hm7, fun m8 hm8 => ?_⟩; rw [hc3] at hm8
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h2, R, hm8, fun m9 hm9 => ?_⟩; rw [hc2] at hm9
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨h1, R, hm9, fun m10 hm10 => ?_⟩; rw [hc1] at hm10
      fsteps
      tactic => exact hm10

/-- `lk_objref_nrvo_make` bumps `rc` by exactly `1` via `lkIncRcN hdr 1` (no-op on
scalar/persistent/sticky) and returns `o` after stealing the NRVO `object_ref`. -/
theorem lk_objref_nrvo_make_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec)
    (hMake : Γ.Has "lean__make_shared_ref" lkMakeSharedRefSpec) :
    ∀ xs m Q X, lkObjrefNrvoMakeSpec xs m Q X →
      Func.wp Γ lk_objref_nrvo_make.body xs m Q X := by
  have _ := hInc
  rintro ⟨o, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_objref_nrvo_make, lk_objref_nrvo_make_body]
  unfold lkObjrefNrvoMakeSpec lkMakeSharedRefSpec at hspec
  have h1s : (1 : BitVec 64) = 0#64 ∨ isTaggedScalar (1 : BitVec 64) = true :=
    Or.inr isTaggedScalar_one
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · simp only [hskip, ↓reduceIte] at hspec
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hMake _ _ _ _ ?_
        dsimp only [lkMakeSharedRefSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec
            refine hDec _ _ _ _ ?_
            dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [h1s, ↓reduceIte]
            exact hspec
  · simp only [hskip, ↓reduceIte] at hspec
    rcases hspec with ⟨hdr, R, hm, hQ⟩
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hMake _ _ _ _ ?_
        dsimp only [lkMakeSharedRefSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨hdr, R, hm, fun m1 hm1 => ?_⟩
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec
            refine hDec _ _ _ _ ?_
            dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [h1s, ↓reduceIte]
            exact hQ m1 hm1

/-- Two-zone drop step on `LkHeapMap`: no-op on null/scalar/unmapped (including `H_persist`),
erases exclusive (`m_rc = 1`), and decrements shared ST via `lkDecRc1`. -/
@[expose] def lkTwoZoneDropStep (H : LkHeapMap) (p : BitVec 64) : LkHeapMap :=
  if p = 0#64 ∨ isTaggedScalar p = true then H
  else match H p with
  | none => H
  | some o => if o.hdr.rc = 1#32 then H.erase p else H.decSharedAt p

/-- Two-zone share step on `LkHeapMap`: no-op on null/scalar/unmapped (including `H_persist`),
otherwise `H.incAtN p 1`. -/
@[expose] def lkTwoZoneShareStep (H : LkHeapMap) (p : BitVec 64) : LkHeapMap :=
  if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAtN p 1

/-- Well-formedness of a handle `p` against two-zone `(H_heap, H_persist)`: null, tagged scalar,
persistent `.olean` object, or heap object with non-overflowing / frozen `m_rc`. -/
@[expose] def LkTwoZoneWf (H_persist : LkPersistMap) (H_heap : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨
  (H_heap p = none ∧ ∃ o, H_persist p = some o) ∨
  ∃ o, H_heap p = some o ∧
    (o.hdr.rc = 0#32 ∨ 2 ^ 31 ≤ o.hdr.rc.toNat ∨ o.hdr.rc.toNat + 1 < 2 ^ 31)

private theorem lkHeapMap_insert_self_eq {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o) : H.insert p o = H := by
  funext q
  by_cases hq : q = p <;> simp [LkHeapMap.insert, hq, hp]

private theorem lkHeapMap_insert_insert_same (H : LkHeapMap) (p : BitVec 64)
    (o1 o2 : LkHeapObj) : (H.insert p o1).insert p o2 = H.insert p o2 := by
  funext q
  by_cases hq : q = p <;> simp [LkHeapMap.insert, hq]

theorem lkTwoZone_share_drop_cancel (H_persist : LkPersistMap)
    (H : LkHeapMap) (p : BitVec 64) (H' : LkHeapMap)
    (hwf : LkTwoZoneWf H_persist H p) (hSh : H' = lkTwoZoneShareStep H p) :
    H = lkTwoZoneDropStep H' p := by
  subst hSh
  unfold lkTwoZoneShareStep lkTwoZoneDropStep
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp [hskip]
  · simp only [hskip, ↓reduceIte]
    rcases hwf with rfl | hsc | ⟨hnone, _⟩ | ⟨o, hmem, hok⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    · simp [LkHeapMap.incAtN, hnone]
    · simp only [LkHeapMap.incAtN, hmem, LkHeapMap.insert, ↓reduceIte]
      have hne1 : (lkIncRcN o.hdr 1).rc ≠ 1#32 := by
        rcases hok with h0 | hge | hlt
        · rw [lkIncRcN_persistent_noop o.hdr 1 h0, h0]; decide
        · rw [lkIncRcN_stuck_frozen o.hdr 1 hge]
          intro h1; rw [h1] at hge; simp at hge
        · by_cases h0 : o.hdr.rc = 0#32
          · rw [lkIncRcN_persistent_noop o.hdr 1 h0, h0]; decide
          · have hpos : 0 < o.hdr.rc.toNat := by
              have : o.hdr.rc.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz)
              omega
            have hnot1 : ¬ (1 = 0 ∨ o.hdr.rc = 0#32 ∨ 2 ^ 31 ≤ o.hdr.rc.toNat) := by
              intro hc; rcases hc with h1 | hz | hge
              · omega
              · exact h0 hz
              · omega
            unfold lkIncRcN
            simp only [hnot1, hlt, ↓reduceIte]
            intro h1
            have htn := congrArg BitVec.toNat h1
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
            change o.hdr.rc.toNat + 1 = 1 at htn
            omega
      simp only [hne1, ↓reduceIte, LkHeapMap.decSharedAt, LkHeapMap.insert, ↓reduceIte]
      rw [lkDecRc1_incRc1_cancel_any o.hdr hok, lkHeapMap_insert_insert_same]
      exact (lkHeapMap_insert_self_eq hmem).symm

/-- Concrete `Rep.RcOwnedRep` instance over `LkTwoZoneInv rt H_heap H_persist`:
proves `inc` + `dec` cancel on live `H_heap` objects and are exact no-ops on `H_persist`
and tagged scalars. -/
@[expose] def lkTwoZoneOwnedRep (rt : BitVec 64) (H_persist : LkPersistMap) :
    RcOwnedRep (BitVec 64) LkHeapMap where
  rep := {
    size := 8
    align := 8
    abi := .regHandle i64
    atPtr := cell64
    argPred := rcObjRefArgPred
    size_pos := by decide
    align_pos := by decide
    align_dvd_size := Nat.dvd_refl 8
    memOnly_argPred := fun h _ _ => nomatch_regHandle_memOnly h
  }
  res := fun H_heap => LkTwoZoneInv rt H_heap H_persist
  wf := LkTwoZoneWf H_persist
  movedVal := fun p => p = 0#64
  dropRel := fun H p H' => H' = lkTwoZoneDropStep H p
  wf_moved := fun _ _ hm => Or.inl hm
  drop_moved_noop := fun _ _ hm => by simp [lkTwoZoneDropStep, hm]
  copyRel? := some (fun H p H' p' => p' = p ∧ H' = lkTwoZoneShareStep H p)
  isScalar := fun p => isTaggedScalar p = true
  isPersistent := fun H p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ((H p = none ∧ ∃ o, H_persist p = some o) ∨ (∃ o, H p = some o ∧ o.hdr.rc = 0#32))
  isExcl := fun H p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ∃ o, H p = some o ∧ o.hdr.rc = 1#32
  shareRel := fun H p H' => H' = lkTwoZoneShareStep H p
  share_moved_noop := fun _ _ hm => by simp [lkTwoZoneShareStep, hm]
  share_scalar_noop := fun _ _ hs => by simp [lkTwoZoneShareStep, hs]
  drop_scalar_noop := fun _ _ hs => by simp [lkTwoZoneDropStep, hs]
  share_persistent_noop := fun H p hp => by
    rcases hp with ⟨hne, hsc, ⟨hnone, _⟩ | ⟨o, hmem, h0⟩⟩
    · simp [lkTwoZoneShareStep, hne, hsc, LkHeapMap.incAtN, hnone]
    · simp only [lkTwoZoneShareStep, hne, hsc, Bool.false_eq_true, or_self, ↓reduceIte,
        LkHeapMap.incAtN, hmem, lkIncRcN_persistent_noop o.hdr 1 h0]
      exact (lkHeapMap_insert_self_eq hmem).symm
  drop_persistent_noop := fun H p hp => by
    rcases hp with ⟨hne, hsc, ⟨hnone, _⟩ | ⟨o, hmem, h0⟩⟩
    · simp [lkTwoZoneDropStep, hne, hsc, hnone]
    · have hne1 : o.hdr.rc ≠ 1#32 := by rw [h0]; decide
      simp only [lkTwoZoneDropStep, hne, hsc, Bool.false_eq_true, or_self, ↓reduceIte,
        hmem, hne1, LkHeapMap.decSharedAt, lkDecRc1_persistent_noop o.hdr h0]
      exact (lkHeapMap_insert_self_eq hmem).symm
  share_drop_cancel := lkTwoZone_share_drop_cancel H_persist

/-- Conservation corollary: `inc` + RAII `dec` cancel on `LkTwoZoneInv rt H_heap H_persist`. -/
theorem lkTwoZoneOwnedRep_inc_dec_zero_leak (rt : BitVec 64) (H_persist : LkPersistMap)
    {H_heap H_heap1 : LkHeapMap} {p : BitVec 64} (P : Mem 64 → Prop)
    (hwf : LkTwoZoneWf H_persist H_heap p) (hSh : H_heap1 = lkTwoZoneShareStep H_heap p) :
    (RaiiStack.cons (lkTwoZoneOwnedRep rt H_persist).toOwnedRep p P .nil).unwindRel
      H_heap1 H_heap :=
  (lkTwoZoneOwnedRep rt H_persist).inc_dec_zero_leak P hwf hSh

/-- Conservation corollary: `inc` and `dec` are exact no-ops on tagged scalars. -/
theorem lkTwoZoneOwnedRep_scalar_noop (rt : BitVec 64) (H_persist : LkPersistMap)
    (H_heap : LkHeapMap) {p : BitVec 64} (hs : isTaggedScalar p = true) :
    (lkTwoZoneOwnedRep rt H_persist).shareRel H_heap p H_heap ∧
    (lkTwoZoneOwnedRep rt H_persist).dropRel H_heap p H_heap :=
  (lkTwoZoneOwnedRep rt H_persist).inc_dec_scalar_noop hs

/-- Conservation corollary: `inc` and `dec` are exact no-ops on persistent `H_persist` objects. -/
theorem lkTwoZoneOwnedRep_persist_noop (rt : BitVec 64) (H_persist : LkPersistMap)
    (H_heap : LkHeapMap) {p : BitVec 64} (hne : p ≠ 0#64) (hsc : isTaggedScalar p = false)
    (hnone : H_heap p = none) (hpers : ∃ o, H_persist p = some o) :
    (lkTwoZoneOwnedRep rt H_persist).shareRel H_heap p H_heap ∧
    (lkTwoZoneOwnedRep rt H_persist).dropRel H_heap p H_heap :=
  (lkTwoZoneOwnedRep rt H_persist).inc_dec_persistent_noop ⟨hne, hsc, Or.inl ⟨hnone, hpers⟩⟩

/-! ## 3. `Buffer` (`LkU64Buf` Inline + Heap Spill) -/

@[expose] def lkU64BufHdrMem (b data size cap : BitVec 64) : Mem 64 → Prop :=
  cell64 b data ⋆ cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) cap

@[expose] def lkU64BufMem (b data size cap : BitVec 64)
    (inl heap : List (BitVec 64)) : Mem 64 → Prop :=
  lkU64BufHdrMem b data size cap ⋆
  array64 (b + 24#64) inl ⋆
  (if data = 0#64 then emp else array64 data heap)

@[expose] def lkBuf8InitSpec : Spec [i64] [] :=
  fun (b, ()) m Q _ =>
    ∃ (d0 s0 c0 : BitVec 64) (R : Mem 64 → Prop),
      (lkU64BufHdrMem b d0 s0 c0 ⋆ R) m ∧
      ∀ m', (lkU64BufHdrMem b 0#64 0#64 8#64 ⋆ R) m' → Q () m'

@[expose] def lkBuf8GetSpec : Spec [i64, i64] [i64] :=
  fun (b, idx, ()) m Q _ =>
    ∃ (data size cap : BitVec 64) (inl heap : List (BitVec 64)) (R : Mem 64 → Prop),
      inl.length = 8 ∧
      (data = 0#64 → size.toNat ≤ 8) ∧
      (data ≠ 0#64 → size.toNat ≤ heap.length ∧ heap.length < 2 ^ 61) ∧
      (lkU64BufMem b data size cap inl heap ⋆ R) m ∧
      Q (if idx.toNat < size.toNat then
           if data = 0#64 then inl.getD idx.toNat 0#64 else heap.getD idx.toNat 0#64
         else 0#64, ()) m

@[expose] def lkBuf8PopSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ =>
    ∃ (data size cap : BitVec 64) (inl heap : List (BitVec 64)) (R : Mem 64 → Prop),
      inl.length = 8 ∧
      (data = 0#64 → size.toNat ≤ 8) ∧
      (data ≠ 0#64 → size.toNat ≤ heap.length ∧ heap.length < 2 ^ 61) ∧
      (lkU64BufMem b data size cap inl heap ⋆ R) m ∧
      if size = 0#64 then
        Q (0#64, ()) m
      else
        ∀ m', (lkU64BufMem b data (size - 1#64) cap inl heap ⋆ R) m' →
          Q (if data = 0#64 then inl.getD (size.toNat - 1) 0#64
             else heap.getD (size.toNat - 1) 0#64, ()) m'

@[expose] def lkBuf8DestroySpec : Spec [i64, i64] [] :=
  fun (mh, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap)
      (data size cap : BitVec 64) (R : Mem 64 → Prop),
      if data = 0#64 then
        (MultiHeapInv mh regs live ⋆ lkU64BufHdrMem b 0#64 size cap ⋆ R) m ∧
        ∀ m', (MultiHeapInv mh regs live ⋆ lkU64BufHdrMem b 0#64 0#64 8#64 ⋆ R) m' → Q () m'
      else
        ∃ bufCap : Nat, live data = some bufCap ∧
          (MultiHeapInv mh regs live ⋆ region data bufCap ⋆
           lkU64BufHdrMem b data size cap ⋆ R) m ∧
          ∀ regs' m', SameRegionsGeom regs regs' →
            (MultiHeapInv mh regs' (live.erase data) ⋆
             lkU64BufHdrMem b 0#64 0#64 8#64 ⋆ R) m' → Q () m'

theorem lk_buf8_init_wp (Γ : Env) :
    ∀ xs m Q X, lkBuf8InitSpec xs m Q X → Func.wp Γ lk_buf8_init.body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X ⟨d0, s0, c0, R, hm, hQ⟩
  unfold lkU64BufHdrMem at hm
  dsimp only [Func.wp, lk_buf8_init, lk_buf8_init_body]
  sym =>
    fsteps
    tactic =>
      unfold lkU64BufHdrMem
      framecalc

theorem lk_buf8_get_wp (Γ : Env) :
    ∀ xs m Q X, lkBuf8GetSpec xs m Q X → Func.wp Γ lk_buf8_get.body xs m Q X := by
  rintro ⟨b, idx, ⟨⟩⟩ m Q X ⟨data, size, cap, inl, heap, R, hinl, hleInl, hleHeap, hm, hQ⟩
  unfold lkU64BufMem lkU64BufHdrMem at hm
  dsimp only [Func.wp, lk_buf8_get, lk_buf8_get_body]
  by_cases hlt : idx.toNat < size.toNat
  · have hult : idx.ult size = true := by simp [BitVec.ult, hlt]
    by_cases hd : data = 0#64
    · subst hd
      simp only [↓reduceIte, sep_emp] at hm
      have hidx8 : idx.toNat < inl.length := by have := hleInl rfl; omega
      have hget : inl.getD idx.toNat 0#64 = inl[idx.toNat]'hidx8 :=
        getD_eq_getElem hidx8
      simp only [hlt, ↓reduceIte, hget] at hQ
      sym => fsteps
    · simp only [hd, ↓reduceIte] at hm
      have ⟨hszH, _⟩ := hleHeap hd
      have hidxH : idx.toNat < heap.length := by omega
      have hget : heap.getD idx.toNat 0#64 = heap[idx.toNat]'hidxH :=
        getD_eq_getElem hidxH
      simp only [hlt, hd, ↓reduceIte, hget] at hQ
      sym => fsteps
  · have hult : idx.ult size = false := by simp [BitVec.ult, hlt]
    simp only [hlt, ↓reduceIte] at hQ
    sym => fsteps

theorem lk_buf8_pop_wp (Γ : Env) :
    ∀ xs m Q X, lkBuf8PopSpec xs m Q X → Func.wp Γ lk_buf8_pop.body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X ⟨data, size, cap, inl, heap, R, hinl, hleInl, hleHeap, hm, hQ⟩
  unfold lkU64BufMem lkU64BufHdrMem at hm
  dsimp only [Func.wp, lk_buf8_pop, lk_buf8_pop_body]
  by_cases hs : size = 0#64
  · subst hs
    simp only [↓reduceIte] at hQ
    sym => fsteps
  · simp only [hs, ↓reduceIte] at hQ
    have hpos : 0 < size.toNat := by
      have : size.toNat ≠ 0 := fun hz => hs (BitVec.eq_of_toNat_eq hz)
      omega
    have hsub : (size - 1#64).toNat = size.toNat - 1 :=
      bv64_sub_toNat (by change 1 ≤ size.toNat; omega)
    by_cases hd : data = 0#64
    · subst hd
      simp only [↓reduceIte, sep_emp] at hm
      have hidx8 : size.toNat - 1 < inl.length := by have := hleInl rfl; omega
      have hget : inl.getD (size.toNat - 1) 0#64 = inl[size.toNat - 1]'hidx8 :=
        getD_eq_getElem hidx8
      simp only [↓reduceIte, hget] at hQ
      sym =>
        fsteps
        tactic =>
          unfold lkU64BufMem lkU64BufHdrMem
          simp only [↓reduceIte, sep_emp]
          framecalc
    · simp only [hd, ↓reduceIte] at hm
      have ⟨hszH, _⟩ := hleHeap hd
      have hidxH : size.toNat - 1 < heap.length := by omega
      have hget : heap.getD (size.toNat - 1) 0#64 = heap[size.toNat - 1]'hidxH :=
        getD_eq_getElem hidxH
      simp only [hd, ↓reduceIte, hget] at hQ
      sym =>
        fsteps
        tactic =>
          unfold lkU64BufMem lkU64BufHdrMem
          simp only [hd, ↓reduceIte]
          framecalc

theorem lk_buf8_destroy_wp (Γ : Env) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkBuf8DestroySpec xs m Q X → Func.wp Γ lk_buf8_destroy.body xs m Q X := by
  rintro ⟨mh, b, ⟨⟩⟩ m Q X ⟨regs, live, data, size, cap, R, hspec⟩
  dsimp only [Func.wp, lk_buf8_destroy, lk_buf8_destroy_body]
  by_cases hd : data = 0#64
  · subst hd
    simp only [↓reduceIte] at hspec
    rcases hspec with ⟨hm, hQ⟩
    unfold lkU64BufHdrMem at hm
    sym =>
      fsteps
      tactic =>
        unfold lkU64BufHdrMem
        framecalc
  · simp only [hd, ↓reduceIte] at hspec
    rcases hspec with ⟨bufCap, hlive, hm, hQ⟩
    unfold lkU64BufHdrMem at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hFree _ _ _ _ ?_
        dsimp only [c0MheapFreeSpec, vals, Arg.val]
        refine ⟨regs, live, cell64 b data ⋆ cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) cap ⋆ R,
          ?_⟩
        simp only [hd, ↓reduceIte]
        refine ⟨bufCap, hlive, by framecalc using hm, fun regs' m1 hgeom hm1 => ?_⟩
        sym =>
          fsteps
          tactic =>
            rename_i m2 hm2
            exact hQ regs' m2 hgeom (by unfold lkU64BufHdrMem; framecalc using hm2)

/-! ## 4. Persistent `RbMap` (`LkCtor(color, 3, 8)`) -/

private def rbTreeSize : RbTree → Nat
  | .empty => 0
  | .node _ l _ _ r => 1 + rbTreeSize l + rbTreeSize r

@[expose] def lkRbIsRedSpec : Spec [i64] [i32] :=
  fun (t, ()) m Q _ =>
    if t = 0#64 ∨ isTaggedScalar t = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr t hdr ⋆ R) m ∧
        Q (if hdr.tag = 1#8 then 1#32 else 0#32, ()) m

@[expose] def lkRbContainsSpec : Spec [i64, i64] [i32] :=
  fun (t, key, ()) m Q _ =>
    ∃ (H : LkHeapMap) (addrs : List (BitVec 64)) (tree : RbTree) (R : Mem 64 → Prop),
      addrs.Nodup ∧
      (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      tree.Realizes H t ∧
      (lkHeapObjsMem H addrs ⋆ R) m ∧
      Q (if (tree.find key).isSome then 1#32 else 0#32, ()) m

@[expose] def lkRbFindSpec : Spec [i64, i64, i64] [i32] :=
  fun (t, key, outVal, ()) m Q _ =>
    ∃ (H : LkHeapMap) (addrs : List (BitVec 64)) (tree : RbTree)
      (oldOut : BitVec 64) (R : Mem 64 → Prop),
      addrs.Nodup ∧
      (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
      tree.Realizes H t ∧
      (if outVal = 0#64 then
        (lkHeapObjsMem H addrs ⋆ R) m ∧
        Q (if (tree.find key).isSome then 1#32 else 0#32, ()) m
       else
        (lkHeapObjsMem H addrs ⋆ cell64 outVal oldOut ⋆ R) m ∧
        ∀ m',
          (lkHeapObjsMem H addrs ⋆ cell64 outVal ((tree.find key).getD oldOut) ⋆ R) m' →
          Q (if (tree.find key).isSome then 1#32 else 0#32, ()) m')

theorem lk_rb_empty_wp (Γ : Env) :
    ∀ xs m Q X, lkRbEmptySpec xs m Q X → Func.wp Γ lk_rb_empty.body xs m Q X := by
  rintro ⟨⟩ m Q X hQ
  dsimp only [Func.wp, lk_rb_empty, lk_rb_empty_body, wp, vals, Arg.val]
  exact hQ

theorem lk_rb_is_empty_wp (Γ : Env) :
    ∀ xs m Q X, lkRbIsEmptySpec xs m Q X → Func.wp Γ lk_rb_is_empty.body xs m Q X := by
  rintro ⟨t, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lk_rb_is_empty, lk_rb_is_empty_body]
  unfold lkRbIsEmptySpec at hQ
  by_cases h1 : t = 1#64
  · subst h1; simp only [↓reduceIte, true_or] at hQ; sym => fsteps
  · by_cases hs : isTaggedScalar t = true
    · have hand : (t &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne t).mp hs
      simp only [hs, or_true, ↓reduceIte] at hQ
      sym => fsteps
    · have hsf : isTaggedScalar t = false := Bool.eq_false_iff.mpr hs
      have hand : (t &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq t).mp hsf
      simp only [h1, hsf, Bool.false_eq_true, or_self, ↓reduceIte] at hQ
      sym => fsteps

theorem lk_rb_is_red_wp (Γ : Env) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) :
    ∀ xs m Q X, lkRbIsRedSpec xs m Q X → Func.wp Γ lk_rb_is_red.body xs m Q X := by
  rintro ⟨t, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_rb_is_red, lk_rb_is_red_body]
  unfold lkRbIsRedSpec at hspec
  by_cases hs : isTaggedScalar t = true
  · have hand : (t &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne t).mp hs
    simp only [hs, or_true, ↓reduceIte] at hspec
    sym => fsteps
  · have hsf : isTaggedScalar t = false := Bool.eq_false_iff.mpr hs
    have hand : (t &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq t).mp hsf
    by_cases h0 : t = 0#64
    · subst h0; simp only [true_or, ↓reduceIte] at hspec; sym => fsteps
    · simp only [h0, hsf, Bool.false_eq_true, or_self, ↓reduceIte] at hspec
      rcases hspec with ⟨hdr, R, hm, hQ⟩
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec
          refine hTag _ _ _ _ ?_
          dsimp only [lkObjTagSpec, vals, Arg.val]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hdr, R, hm, ?_⟩
          by_cases ht : hdr.tag = 1#8
          · have ht32 : hdr.tag.setWidth 32 = 1#32 := (bv8_setWidth32_eq_one_iff hdr.tag).mpr ht
            simp only [ht, ↓reduceIte] at hQ
            sym => fsteps
          · have ht32 : hdr.tag.setWidth 32 ≠ 1#32 :=
              fun heq => ht ((bv8_setWidth32_eq_one_iff hdr.tag).mp heq)
            simp only [ht, ↓reduceIte] at hQ
            sym => fsteps

theorem lk_rb_find_or_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkRbFindOrSpec xs m Q X → Func.wp Γ lk_rb_find_or.body xs m Q X := by
  rintro ⟨t, key, dflt, ⟨⟩⟩ m Q X ⟨H, addrs, tree, R, _hnd, hdom, hreal0, hm, hQ⟩
  dsimp only [Func.wp, lk_rb_find_or, lk_rb_find_or_body]
  refine wp_while_record_pure (ts := [i64]) (α := RbTree × BitVec 64)
    (fun s => (s.2, ())) (fun s => rbTreeSize s.1)
    (fun s => s.1.Realizes H s.2 ∧ s.1.find key = tree.find key) ?_ ?_
  · intro _L hL
    dsimp only [wp, vals, Arg.val]
    exact hL (tree, t) ⟨hreal0, rfl⟩
  · intro _L ⟨sub, cur⟩ ⟨hreal, hfind⟩ ih
    dsimp only [Blocks.get]
    cases sub with
    | empty =>
      have hcur : cur = 1#64 := hreal
      subst hcur
      have hnone : tree.find key = none := hfind.symm
      rw [hnone] at hQ
      sym => fsteps
    | node isRed l ck v r =>
      rcases hreal with ⟨e, lp, rp, scalars, hne0, hsc, hp, _, _, hpay, _, hscEq, hl, hr⟩
      subst hscEq
      have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hsc
      have hmem : cur ∈ addrs := (hdom cur).mp ⟨e, hp⟩
      obtain ⟨Rest, hcells⟩ := rbNode_focus_cells hp hmem hpay hm
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec
          refine hGetU64 _ _ _ _ ?_
          dsimp only [lkCtorGetU64Spec, vals, Arg.val]
          refine ⟨ck, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
            cell64 (cur + 24#64) v ⋆ Rest, ?_, ?_⟩
          · rw [BitVec.add_assoc, show (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 =
              32#64 by decide]
            framecalc using hcells
          · by_cases heq : key = ck
            · have hsome : tree.find key = some v := by
                rw [← hfind]; simp [RbTree.find, heq]
              rw [hsome] at hQ
              sym =>
                fsteps
                ftactic =>
                  apply wp_call_of_spec
                  refine hGet _ _ _ _ ?_
                  dsimp only [lkCtorGetSpec, vals, Arg.val]
                  refine ⟨v, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
                    cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                  · rw [BitVec.add_assoc,
                      show (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) =
                        24#64 by decide]
                    framecalc using hcells
                  · sym => fsteps
            · by_cases hlt : key < ck
              · have hult : key.ult ck = true := by
                  simp [BitVec.ult, BitVec.lt_def.mp hlt]
                have hfl : l.find key = tree.find key := by
                  rw [← hfind]; simp [RbTree.find, heq, hlt]
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec
                    refine hGet _ _ _ _ ?_
                    dsimp only [lkCtorGetSpec, vals, Arg.val]
                    refine ⟨lp, cell64 (cur + 16#64) rp ⋆ cell64 (cur + 24#64) v ⋆
                      cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                    · rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide,
                        BitVec.add_zero]
                      framecalc using hcells
                    · sym =>
                        fsteps
                        tactic =>
                          exact ih (l, lp) (by dsimp [rbTreeSize]; omega) ⟨hl, hfl⟩
              · have hult : key.ult ck = false := by
                  have hge : ¬ key.toNat < ck.toNat := fun h => hlt (BitVec.lt_def.mpr h)
                  simp [BitVec.ult, hge]
                have hfr : r.find key = tree.find key := by
                  rw [← hfind]; simp [RbTree.find, heq, hlt]
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec
                    refine hGet _ _ _ _ ?_
                    dsimp only [lkCtorGetSpec, vals, Arg.val]
                    refine ⟨rp, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 24#64) v ⋆
                      cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                    · rw [BitVec.add_assoc,
                        show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) =
                          16#64 by decide]
                      framecalc using hcells
                    · sym =>
                        fsteps
                        tactic =>
                          exact ih (r, rp) (by dsimp [rbTreeSize]; omega) ⟨hr, hfr⟩

theorem lk_rb_contains_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkRbContainsSpec xs m Q X → Func.wp Γ lk_rb_contains.body xs m Q X := by
  rintro ⟨t, key, ⟨⟩⟩ m Q X ⟨H, addrs, tree, R, _hnd, hdom, hreal0, hm, hQ⟩
  dsimp only [Func.wp, lk_rb_contains, lk_rb_contains_body]
  refine wp_while_record_pure (ts := [i64]) (α := RbTree × BitVec 64)
    (fun s => (s.2, ())) (fun s => rbTreeSize s.1)
    (fun s => s.1.Realizes H s.2 ∧ s.1.find key = tree.find key) ?_ ?_
  · intro _L hL
    dsimp only [wp, vals, Arg.val]
    exact hL (tree, t) ⟨hreal0, rfl⟩
  · intro _L ⟨sub, cur⟩ ⟨hreal, hfind⟩ ih
    dsimp only [Blocks.get]
    cases sub with
    | empty =>
      have hcur : cur = 1#64 := hreal
      subst hcur
      have hnone : tree.find key = none := hfind.symm
      rw [hnone] at hQ
      sym => fsteps
    | node isRed l ck v r =>
      rcases hreal with ⟨e, lp, rp, scalars, hne0, hsc, hp, _, _, hpay, _, hscEq, hl, hr⟩
      subst hscEq
      have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hsc
      have hmem : cur ∈ addrs := (hdom cur).mp ⟨e, hp⟩
      obtain ⟨Rest, hcells⟩ := rbNode_focus_cells hp hmem hpay hm
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec
          refine hGetU64 _ _ _ _ ?_
          dsimp only [lkCtorGetU64Spec, vals, Arg.val]
          refine ⟨ck, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
            cell64 (cur + 24#64) v ⋆ Rest, ?_, ?_⟩
          · rw [BitVec.add_assoc, show (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 =
              32#64 by decide]
            framecalc using hcells
          · by_cases heq : key = ck
            · have hsome : tree.find key = some v := by
                rw [← hfind]; simp [RbTree.find, heq]
              rw [hsome] at hQ
              sym => fsteps
            · by_cases hlt : key < ck
              · have hult : key.ult ck = true := by
                  simp [BitVec.ult, BitVec.lt_def.mp hlt]
                have hfl : l.find key = tree.find key := by
                  rw [← hfind]; simp [RbTree.find, heq, hlt]
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec
                    refine hGet _ _ _ _ ?_
                    dsimp only [lkCtorGetSpec, vals, Arg.val]
                    refine ⟨lp, cell64 (cur + 16#64) rp ⋆ cell64 (cur + 24#64) v ⋆
                      cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                    · rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide,
                        BitVec.add_zero]
                      framecalc using hcells
                    · sym =>
                        fsteps
                        tactic =>
                          exact ih (l, lp) (by dsimp [rbTreeSize]; omega) ⟨hl, hfl⟩
              · have hult : key.ult ck = false := by
                  have hge : ¬ key.toNat < ck.toNat := fun h => hlt (BitVec.lt_def.mpr h)
                  simp [BitVec.ult, hge]
                have hfr : r.find key = tree.find key := by
                  rw [← hfind]; simp [RbTree.find, heq, hlt]
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec
                    refine hGet _ _ _ _ ?_
                    dsimp only [lkCtorGetSpec, vals, Arg.val]
                    refine ⟨rp, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 24#64) v ⋆
                      cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                    · rw [BitVec.add_assoc,
                        show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) =
                          16#64 by decide]
                      framecalc using hcells
                    · sym =>
                        fsteps
                        tactic =>
                          exact ih (r, rp) (by dsimp [rbTreeSize]; omega) ⟨hr, hfr⟩

theorem lk_rb_find_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkRbFindSpec xs m Q X → Func.wp Γ lk_rb_find.body xs m Q X := by
  rintro ⟨t, key, outVal, ⟨⟩⟩ m Q X ⟨H, addrs, tree, oldOut, R, _hnd, hdom, hreal0, hbranch⟩
  dsimp only [Func.wp, lk_rb_find, lk_rb_find_body]
  refine wp_while_record_pure (ts := [i64]) (α := RbTree × BitVec 64)
    (fun s => (s.2, ())) (fun s => rbTreeSize s.1)
    (fun s => s.1.Realizes H s.2 ∧ s.1.find key = tree.find key) ?_ ?_
  · intro _L hL
    dsimp only [wp, vals, Arg.val]
    exact hL (tree, t) ⟨hreal0, rfl⟩
  · intro _L ⟨sub, cur⟩ ⟨hreal, hfind⟩ ih
    dsimp only [Blocks.get]
    cases sub with
    | empty =>
      have hcur : cur = 1#64 := hreal
      subst hcur
      have hnone : tree.find key = none := hfind.symm
      by_cases hout : outVal = 0#64
      · simp only [hout, ↓reduceIte, hnone] at hbranch
        have hQ := hbranch.2
        sym => fsteps
      · simp only [hout, ↓reduceIte, hnone] at hbranch
        have hQ := hbranch.2 m hbranch.1
        sym => fsteps
    | node isRed l ck v r =>
      rcases hreal with ⟨e, lp, rp, scalars, hne0, hsc, hp, _, _, hpay, _, hscEq, hl, hr⟩
      subst hscEq
      have hand : (cur &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq cur).mp hsc
      have hmem : cur ∈ addrs := (hdom cur).mp ⟨e, hp⟩
      have hmH : (lkHeapObjsMem H addrs ⋆
          (if outVal = 0#64 then R else cell64 outVal oldOut ⋆ R)) m := by
        by_cases hout : outVal = 0#64
        · simp only [hout, ↓reduceIte] at hbranch ⊢; exact hbranch.1
        · simp only [hout, ↓reduceIte] at hbranch ⊢
          have h1 := hbranch.1
          framecalc using h1
      obtain ⟨Rest, hcells⟩ := rbNode_focus_cells hp hmem hpay hmH
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec
          refine hGetU64 _ _ _ _ ?_
          dsimp only [lkCtorGetU64Spec, vals, Arg.val]
          refine ⟨ck, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
            cell64 (cur + 24#64) v ⋆ Rest, ?_, ?_⟩
          · rw [BitVec.add_assoc, show (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 =
              32#64 by decide]
            framecalc using hcells
          · by_cases heq : key = ck
            · have hsome : tree.find key = some v := by
                rw [← hfind]; simp [RbTree.find, heq]
              by_cases hout : outVal = 0#64
              · simp only [hout, ↓reduceIte, hsome] at hbranch
                have hQ := hbranch.2
                sym => fsteps
              · simp only [hout, ↓reduceIte, hsome] at hbranch
                rcases hbranch with ⟨hmOut, hQ⟩
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec
                    refine hGet _ _ _ _ ?_
                    dsimp only [lkCtorGetSpec, vals, Arg.val]
                    refine ⟨v, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
                      cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                    · rw [BitVec.add_assoc,
                        show (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) =
                          24#64 by decide]
                      framecalc using hcells
                    · sym =>
                        fsteps
                        tactic =>
                          dsimp only [Option.getD]
                          framecalc
            · by_cases hlt : key < ck
              · have hult : key.ult ck = true := by
                  simp [BitVec.ult, BitVec.lt_def.mp hlt]
                have hfl : l.find key = tree.find key := by
                  rw [← hfind]; simp [RbTree.find, heq, hlt]
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec
                    refine hGet _ _ _ _ ?_
                    dsimp only [lkCtorGetSpec, vals, Arg.val]
                    refine ⟨lp, cell64 (cur + 16#64) rp ⋆ cell64 (cur + 24#64) v ⋆
                      cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                    · rw [show ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 by decide,
                        BitVec.add_zero]
                      framecalc using hcells
                    · sym =>
                        fsteps
                        tactic =>
                          exact ih (l, lp) (by dsimp [rbTreeSize]; omega) ⟨hl, hfl⟩
              · have hult : key.ult ck = false := by
                  have hge : ¬ key.toNat < ck.toNat := fun h => hlt (BitVec.lt_def.mpr h)
                  simp [BitVec.ult, hge]
                have hfr : r.find key = tree.find key := by
                  rw [← hfind]; simp [RbTree.find, heq, hlt]
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_call_of_spec
                    refine hGet _ _ _ _ ?_
                    dsimp only [lkCtorGetSpec, vals, Arg.val]
                    refine ⟨rp, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 24#64) v ⋆
                      cell64 (cur + 32#64) ck ⋆ Rest, ?_, ?_⟩
                    · rw [BitVec.add_assoc,
                        show (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) =
                          16#64 by decide]
                      framecalc using hcells
                    · sym =>
                        fsteps
                        tactic =>
                          exact ih (r, rp) (by dsimp [rbTreeSize]; omega) ⟨hr, hfr⟩

/-! ## 5. `HashMap`, `LkPtrPairSet`, and `LkReplaceCache16` -/

@[expose] def lkHmapHdrMem (p entries cap len tombs : BitVec 64) : Mem 64 → Prop :=
  cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs

@[expose] def lkPsetHdrMem (p entries cap len : BitVec 64) : Mem 64 → Prop :=
  cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len

@[expose] def lkHmapInitSpec : Spec [i64] [] :=
  fun (p, ()) m Q _ =>
    ∃ (e0 c0 l0 t0 : BitVec 64) (R : Mem 64 → Prop),
      (lkHmapHdrMem p e0 c0 l0 t0 ⋆ R) m ∧
      ∀ m', (lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R) m' → Q () m'

@[expose] def lkHmapDestroySpec : Spec [i64, i64] [] :=
  fun (mh, p, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap)
      (entries cap len tombs : BitVec 64) (R : Mem 64 → Prop),
      if entries = 0#64 then
        (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p 0#64 cap len tombs ⋆ R) m ∧
        ∀ m', (MultiHeapInv mh regs live ⋆ lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R) m' → Q () m'
      else
        ∃ eCap : Nat, live entries = some eCap ∧
          (MultiHeapInv mh regs live ⋆ region entries eCap ⋆
           lkHmapHdrMem p entries cap len tombs ⋆ R) m ∧
          ∀ regs' m', SameRegionsGeom regs regs' →
            (MultiHeapInv mh regs' (live.erase entries) ⋆
             lkHmapHdrMem p 0#64 0#64 0#64 0#64 ⋆ R) m' → Q () m'

@[expose] def lkPsetInitSpec : Spec [i64] [] :=
  fun (p, ()) m Q _ =>
    ∃ (e0 c0 l0 : BitVec 64) (R : Mem 64 → Prop),
      (lkPsetHdrMem p e0 c0 l0 ⋆ R) m ∧
      ∀ m', (lkPsetHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'

@[expose] def lkPsetDestroySpec : Spec [i64, i64] [] :=
  fun (mh, p, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap)
      (entries cap len : BitVec 64) (R : Mem 64 → Prop),
      if entries = 0#64 then
        (MultiHeapInv mh regs live ⋆ lkPsetHdrMem p 0#64 cap len ⋆ R) m ∧
        ∀ m', (MultiHeapInv mh regs live ⋆ lkPsetHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'
      else
        ∃ eCap : Nat, live entries = some eCap ∧
          (MultiHeapInv mh regs live ⋆ region entries eCap ⋆
           lkPsetHdrMem p entries cap len ⋆ R) m ∧
          ∀ regs' m', SameRegionsGeom regs regs' →
            (MultiHeapInv mh regs' (live.erase entries) ⋆
             lkPsetHdrMem p 0#64 0#64 0#64 ⋆ R) m' → Q () m'

@[expose] def lkHashU64 (x : BitVec 64) : BitVec 64 :=
  let x1 := x ^^^ (x >>> (30 : Nat))
  let x2 := x1 * 0xbf58476d1ce4e5b9#64
  let x3 := x2 ^^^ (x2 >>> (27 : Nat))
  let x4 := x3 * 0x94d049bb133111eb#64
  x4 ^^^ (x4 >>> (31 : Nat))

@[expose] def lkHashU64Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (lkHashU64 x, ()) m

@[expose] def lkRcache16Slot (key : BitVec 64) : BitVec 64 :=
  (lkHashU64 key >>> (3 : Nat)) &&& 15#64

@[expose] def lkRcache16SlotSpec : Spec [i64] [i64] :=
  fun (key, ()) m Q _ => Q (lkRcache16Slot key, ()) m

@[expose] def lkRcache16LookupSpec : Spec [i64, i64] [i64] :=
  fun (c, key, ()) m Q _ =>
    ∃ (ks vs : List (BitVec 64)) (R : Mem 64 → Prop),
      ks.length = 16 ∧ vs.length = 16 ∧
      (array64 c ks ⋆ array64 (c + 128#64) vs ⋆ R) m ∧
      Q (if key ≠ 0#64 ∧ ks.getD (lkRcache16Slot key).toNat 0#64 = key
         then vs.getD (lkRcache16Slot key).toNat 0#64
         else 0#64, ()) m

theorem lkRcache16Slot_lt (key : BitVec 64) : (lkRcache16Slot key).toNat < 16 := by
  unfold lkRcache16Slot
  rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

theorem lk_hash_u64_wp (Γ : Env) :
    ∀ xs m Q X, lkHashU64Spec xs m Q X → Func.wp Γ lk_hash_u64.body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lk_hash_u64, lk_hash_u64_body]
  unfold lkHashU64Spec lkHashU64 at hQ
  sym =>
    fsteps
    tactic => exact hQ

theorem lk_rcache16_slot_wp (Γ : Env)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec) :
    ∀ xs m Q X, lkRcache16SlotSpec xs m Q X → Func.wp Γ lk_rcache16_slot.body xs m Q X := by
  rintro ⟨key, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lk_rcache16_slot, lk_rcache16_slot_body]
  unfold lkRcache16SlotSpec lkRcache16Slot at hQ
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec
      refine hHash _ _ _ _ ?_
      dsimp only [lkHashU64Spec]
      sym =>
        fsteps
        tactic => exact hQ

theorem lk_hmap_init_wp (Γ : Env) :
    ∀ xs m Q X, lkHmapInitSpec xs m Q X → Func.wp Γ lk_hmap_init.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨e0, c0, l0, t0, R, hm, hQ⟩
  unfold lkHmapHdrMem at hm
  dsimp only [Func.wp, lk_hmap_init, lk_hmap_init_body]
  sym =>
    fsteps
    tactic =>
      unfold lkHmapHdrMem
      framecalc

theorem lk_hmap_destroy_wp (Γ : Env) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkHmapDestroySpec xs m Q X → Func.wp Γ lk_hmap_destroy.body xs m Q X := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q X ⟨regs, live, entries, cap, len, tombs, R, hspec⟩
  dsimp only [Func.wp, lk_hmap_destroy, lk_hmap_destroy_body]
  by_cases he : entries = 0#64
  · subst he
    simp only [↓reduceIte] at hspec
    rcases hspec with ⟨hm, hQ⟩
    unfold lkHmapHdrMem at hm
    sym =>
      fsteps
      tactic =>
        unfold lkHmapHdrMem
        framecalc
  · simp only [he, ↓reduceIte] at hspec
    rcases hspec with ⟨eCap, hlive, hm, hQ⟩
    unfold lkHmapHdrMem at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hFree _ _ _ _ ?_
        dsimp only [c0MheapFreeSpec, vals, Arg.val]
        refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
          cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ R, ?_⟩
        simp only [he, ↓reduceIte]
        refine ⟨eCap, hlive, by framecalc using hm, fun regs' m1 hgeom hm1 => ?_⟩
        sym =>
          fsteps
          tactic =>
            rename_i m2 hm2
            exact hQ regs' m2 hgeom (by unfold lkHmapHdrMem; framecalc using hm2)

theorem lk_pset_init_wp (Γ : Env) :
    ∀ xs m Q X, lkPsetInitSpec xs m Q X → Func.wp Γ lk_pset_init.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨e0, c0, l0, R, hm, hQ⟩
  unfold lkPsetHdrMem at hm
  dsimp only [Func.wp, lk_pset_init, lk_pset_init_body]
  sym =>
    fsteps
    tactic =>
      unfold lkPsetHdrMem
      framecalc

theorem lk_pset_destroy_wp (Γ : Env) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkPsetDestroySpec xs m Q X → Func.wp Γ lk_pset_destroy.body xs m Q X := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q X ⟨regs, live, entries, cap, len, R, hspec⟩
  dsimp only [Func.wp, lk_pset_destroy, lk_pset_destroy_body]
  by_cases he : entries = 0#64
  · subst he
    simp only [↓reduceIte] at hspec
    rcases hspec with ⟨hm, hQ⟩
    unfold lkPsetHdrMem at hm
    sym =>
      fsteps
      tactic =>
        unfold lkPsetHdrMem
        framecalc
  · simp only [he, ↓reduceIte] at hspec
    rcases hspec with ⟨eCap, hlive, hm, hQ⟩
    unfold lkPsetHdrMem at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec
        refine hFree _ _ _ _ ?_
        dsimp only [c0MheapFreeSpec, vals, Arg.val]
        refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
          cell64 (p + 16#64) len ⋆ R, ?_⟩
        simp only [he, ↓reduceIte]
        refine ⟨eCap, hlive, by framecalc using hm, fun regs' m1 hgeom hm1 => ?_⟩
        sym =>
          fsteps
          tactic =>
            rename_i m2 hm2
            exact hQ regs' m2 hgeom (by unfold lkPsetHdrMem; framecalc using hm2)

theorem lk_rcache16_init_wp (Γ : Env) :
    ∀ xs m Q X, lkRcache16InitSpec xs m Q X → Func.wp Γ lk_rcache16_init.body xs m Q X := by
  rintro ⟨c, ⟨⟩⟩ m Q X ⟨ks, vs, R, hks, hvs, hm, hQ⟩
  dsimp only [Func.wp, lk_rcache16_init, lk_rcache16_init_body]
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64) × List (BitVec 64))
    (fun s => (s.1, ())) (fun s => 16 - s.1.toNat)
    (fun s => s.1.toNat ≤ 16 ∧ s.2.1.length = 16 ∧ s.2.2.length = 16 ∧
      ∀ j, j < s.1.toNat → s.2.1[j]? = some 0#64 ∧ s.2.2[j]? = some 1#64)
    (fun s => array64 c s.2.1 ⋆ array64 (c + 128#64) s.2.2) R ?_ ?_
  · intro _L hL
    dsimp only [wp, vals, Arg.val]
    exact hL (0#64, ks, vs) m ⟨Nat.zero_le _, hks, hvs, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (by framecalc using hm)
  · intro _L ⟨i, ks', vs'⟩ m1 ⟨hi_le, hkl, hvl, hall⟩ hm1 ih
    dsimp only [Blocks.get] at hi_le hkl hvl hall hm1 ⊢
    by_cases hilt : i.toNat < 16
    · have hult : i.ult 16#64 = true := by simp [BitVec.ult, hilt]
      have hi1 := bv64_add1_of_lt16 i hilt
      sym =>
        fsteps_nogrp
        tactic =>
          rename_i m2 pk hpk_eq hpk_len hm2
          dsimp only [wp, vals, Arg.val]
          have hltV : i.toNat < vs'.length := by omega
          have hst := store_array64 (a := c + 128#64) (xs := vs') (i := i.toNat) (v := 1#64)
            (m := m2) (hi := hltV) (R := array64 c pk ⋆ R) (by framecalc using hm2)
          have haddr : c + 128#64 + BitVec.ofNat 64 (8 * i.toNat) = c + 128 + i * 8 := by
            congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
          rw [haddr] at hst
          refine ⟨hst.1, ?_⟩
          dsimp only [Op.wp, OpCode.wp, vals, Arg.val]
          have hst2 := hst.2
          refine ih (i + 1#64, ks'.set i.toNat 0#64, vs'.set i.toNat 1#64) _
            (by dsimp only; omega)
            ⟨by dsimp only; omega, by simp [hkl], by simp [hvl], ?_⟩
            (by subst hpk_eq; framecalc using hst2)
          intro j hj
          dsimp only at hj ⊢
          by_cases hji : j = i.toNat
          · subst hji; simp [hkl, hvl, hilt]
          · have ⟨hkj, hvj⟩ := hall j (by omega)
            simp [List.getElem?_set_ne (Ne.symm hji), hkj, hvj]
    · have hult : i.ult 16#64 = false := by simp [BitVec.ult, hilt]
      have hi16 : i.toNat = 16 := by omega
      have hksEq : ks' = List.replicate 16 0#64 :=
        list_eq_replicate_of_all hkl (fun j hj => (hall j (by omega)).1)
      have hvsEq : vs' = List.replicate 16 1#64 :=
        list_eq_replicate_of_all hvl (fun j hj => (hall j (by omega)).2)
      sym =>
        fsteps_nogrp
        tactic =>
          rw [← hksEq, ← hvsEq]
          exact hm1

theorem lk_rcache16_lookup_wp (Γ : Env)
    (hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec) :
    ∀ xs m Q X, lkRcache16LookupSpec xs m Q X → Func.wp Γ lk_rcache16_lookup.body xs m Q X := by
  rintro ⟨c, key, ⟨⟩⟩ m Q X ⟨ks, vs, R, hks, hvs, hm, hQ⟩
  dsimp only [Func.wp, lk_rcache16_lookup, lk_rcache16_lookup_body]
  by_cases hk0 : key = 0#64
  · subst hk0
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hQ
    sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec
        refine hSlot _ _ _ _ ?_
        dsimp only [lkRcache16SlotSpec, vals, Arg.val]
        have hlt : (lkRcache16Slot key).toNat < 16 := lkRcache16Slot_lt key
        have hkB : (lkRcache16Slot key).toNat < ks.length := by omega
        have hvB : (lkRcache16Slot key).toNat < vs.length := by omega
        have hgetK : ks.getD (lkRcache16Slot key).toNat 0#64 =
            ks[(lkRcache16Slot key).toNat]'hkB := getD_eq_getElem hkB
        have hgetV : vs.getD (lkRcache16Slot key).toNat 0#64 =
            vs[(lkRcache16Slot key).toNat]'hvB := getD_eq_getElem hvB
        by_cases hhit : ks[(lkRcache16Slot key).toNat]'hkB = key
        · simp only [hk0, not_false_eq_true, hgetK, hhit, and_self, ↓reduceIte, hgetV] at hQ
          sym => fsteps
        · simp only [hk0, not_false_eq_true, hgetK, hhit, and_false, ↓reduceIte] at hQ
          sym => fsteps

/-! ## 6. `XFree` Proofs for Container Specifications -/

theorem lkBorrowRefConstSpec_xfree : lkBorrowRefConstSpec.XFree := by xfree
theorem lkTakeRefByValSpec_xfree : lkTakeRefByValSpec.XFree := by xfree
theorem lkMakeSharedRefSpec_xfree : lkMakeSharedRefSpec.XFree := by xfree
theorem lkObjrefCopyRoundtripSpec_xfree : lkObjrefCopyRoundtripSpec.XFree := by xfree
theorem lkObjrefNrvoMakeSpec_xfree : lkObjrefNrvoMakeSpec.XFree := by xfree
theorem lkBuf8InitSpec_xfree : lkBuf8InitSpec.XFree := by xfree
theorem lkBuf8GetSpec_xfree : lkBuf8GetSpec.XFree := by xfree
theorem lkBuf8PopSpec_xfree : lkBuf8PopSpec.XFree := by xfree
theorem lkBuf8DestroySpec_xfree : lkBuf8DestroySpec.XFree := by xfree
theorem lkRbIsRedSpec_xfree : lkRbIsRedSpec.XFree := by xfree
theorem lkRbContainsSpec_xfree : lkRbContainsSpec.XFree := by xfree
theorem lkRbFindSpec_xfree : lkRbFindSpec.XFree := by xfree
theorem lkHmapInitSpec_xfree : lkHmapInitSpec.XFree := by xfree
theorem lkHmapDestroySpec_xfree : lkHmapDestroySpec.XFree := by xfree
theorem lkPsetInitSpec_xfree : lkPsetInitSpec.XFree := by xfree
theorem lkPsetDestroySpec_xfree : lkPsetDestroySpec.XFree := by xfree
theorem lkHashU64Spec_xfree : lkHashU64Spec.XFree := by xfree
theorem lkRcache16SlotSpec_xfree : lkRcache16SlotSpec.XFree := by xfree
theorem lkRcache16LookupSpec_xfree : lkRcache16LookupSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
