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
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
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
for `LK-2a` runtime containers and `lean::object_ref` / `lean::scoped_obj_ref` RAII conservation:
1. **`ObjectRef` (`CopySem` + `RcOwned` 5-band RC)**:
   - `lean__borrow_ref_const_wp`, `lean__take_ref_by_val_wp`, `lean__make_shared_ref_wp`,
     `lk_objref_copy_roundtrip_wp`, `lk_objref_nrvo_make_wp`, `lk_scoped_objref_outlive_wp`.
   - `lkTwoZoneOwnedRep`: concrete `Rep.RcOwnedRep` over `LkTwoZoneInv rt H_heap H_persist`
     with `movedVal = (· = 1#64)`, relational `LkWorklistDrop` `dropRel`, and WP bridges
     `lkTwoZoneOwnedRep_share_wp` / `lkTwoZoneOwnedRep_drop_wp` to `lk_inc` and `lk_dec`.
2. **`Buffer` (`LkU64Buf`)**:
   - `lk_buf8_init_wp`, `lk_buf8_push_wp` (inline, heap, spill/grow, OOM rollback),
     `lk_buf8_get_wp`, `lk_buf8_pop_wp`, `lk_buf8_destroy_wp`.
3. **Persistent `RbMap` (`LkCtor(color, 3, 8)`)**:
   - `lk_rb_empty_wp`, `lk_rb_is_empty_wp`, `lk_rb_is_red_wp`,
     `lk_rb_find_or_wp`, `lk_rb_contains_wp`, `lk_rb_find_wp`.
4. **`HashMap`, `LkPtrPairSet`, `LkReplaceCache16`**:
   - `lk_hash_u64_wp`, `lk_hash_pair_wp`, `lk_hmap_init_wp`, `lk_hmap_destroy_wp`,
     `lk_hmap_find_wp`, `lk_hmap_get_or_wp`, `lk_hmap_erase_wp`,
     `lk_pset_init_wp`, `lk_pset_destroy_wp`,
     `lk_rcache16_init_wp`, `lk_rcache16_slot_wp`, `lk_rcache16_lookup_wp`.
   (Additional mutator/prober WP proofs for `lk_pset_clear`, `lk_pset_contains`,
   `lk_rcache16_insert`, `lk_rcache16_clear`, and `lk_rb_mk_node` live in `Cert.lean`.)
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
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers (5-Band RC Conservation, BitVec, List, Spatial Focusing) -/

private theorem isTaggedScalar_one : isTaggedScalar 1#64 = true := by decide

public theorem bytes_scalarToBytes_i64 (a v : BitVec 64) :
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

/-- 5-band `lean.h` v4.37.0 headroom condition for `k` reversible `inc`/`dec` steps:
persistent (`0`), sticky-frozen (`[2^31, LK_RC_STICKY]`), ST (`rc + k < 2^31`), or
active MT (`LK_RC_STICKY_DROP + k < rc`). -/
@[expose] public def lkRcBandOk (h : LeanObjHdr) (k : Nat) : Prop :=
  h.rc = 0#32 ∨ lkRcIsStickyFrozen h.rc = true ∨
  h.rc.toNat + k < 2 ^ 31 ∨ lkRcStickyDrop.toNat + k < h.rc.toNat

private theorem lkRcBandOk_weaken {h : LeanObjHdr} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    (hok : lkRcBandOk h k₂) : lkRcBandOk h k₁ := by
  rcases hok with h0 | hsf | hst | hmt
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsf)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem lkRcBandOk_step {h : LeanObjHdr} {k : Nat} (hok : lkRcBandOk h (k + 1)) :
    lkRcBandOk (lkIncRcN h 1) k := by
  rcases hok with h0 | hsf | hst | hmt
  · left; rw [lkIncRcN_persistent_noop h 1 h0]; exact h0
  · unfold lkRcIsStickyFrozen at hsf; simp only [decide_eq_true_eq] at hsf
    right; left; rw [lkIncRcN_sticky_frozen h 1 hsf.1 hsf.2]
    unfold lkRcIsStickyFrozen; simp only [decide_eq_true_eq]; exact hsf
  · by_cases h0 : h.rc = 0#32
    · left; rw [lkIncRcN_persistent_noop h 1 h0]; exact h0
    · right; right; left
      have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) h0
      have hlt1 : h.rc.toNat < 2 ^ 31 := by omega
      have hlt2 : h.rc.toNat + 1 < 2 ^ 31 := by omega
      unfold lkIncRcN; simp only [hnot1, hlt1, hlt2, ↓reduceIte]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · right; right; right
    have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
    have hsk : lkRcSticky.toNat = 0x90000000 := rfl
    have hlt32 := h.rc.isLt
    have hne0 : h.rc ≠ 0#32 := fun hz => by rw [hz] at hmt; simp [hsd] at hmt
    have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) hne0
    have hnotst : ¬ (h.rc.toNat < 2 ^ 31) := by omega
    have hnotle : ¬ (h.rc.toNat ≤ lkRcSticky.toNat) := by omega
    have hlt_mt : 1 < h.rc.toNat - lkRcSticky.toNat := by omega
    unfold lkIncRcN; simp only [hnot1, hnotst, hnotle, hlt_mt, ↓reduceIte]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem lkRcIsLastRef_incRc1_false {h : LeanObjHdr} (hok : lkRcBandOk h 1) :
    lkRcIsLastRef (lkIncRcN h 1).rc = false := by
  unfold lkRcIsLastRef lkRcLastMt
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  rcases hok with h0 | hsf | hst | hmt
  · rw [lkIncRcN_persistent_noop h 1 h0, h0]; exact ⟨by decide, by decide⟩
  · unfold lkRcIsStickyFrozen at hsf; simp only [decide_eq_true_eq] at hsf
    rw [lkIncRcN_sticky_frozen h 1 hsf.1 hsf.2]
    have hsk : lkRcSticky.toNat = 0x90000000 := rfl
    exact ⟨fun heq => by rw [heq] at hsf; simp at hsf,
           fun heq => by rw [heq] at hsf; simp [hsk] at hsf⟩
  · by_cases h0 : h.rc = 0#32
    · rw [lkIncRcN_persistent_noop h 1 h0, h0]; exact ⟨by decide, by decide⟩
    · have hpos : 0 < h.rc.toNat := by
        have : h.rc.toNat ≠ 0 := fun hz => h0 (BitVec.eq_of_toNat_eq hz); omega
      have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) h0
      have hlt1 : h.rc.toNat < 2 ^ 31 := by omega
      unfold lkIncRcN; simp only [hnot1, hlt1, hst, ↓reduceIte]
      have htn : (BitVec.ofNat 32 (h.rc.toNat + 1)).toNat = h.rc.toNat + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨fun heq => by
               have := congrArg BitVec.toNat heq; rw [htn] at this
               change h.rc.toNat + 1 = 1 at this; omega,
             fun heq => by
               have := congrArg BitVec.toNat heq; rw [htn] at this
               change h.rc.toNat + 1 = 0xFFFFFFFF at this; omega⟩
  · have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
    have hsk : lkRcSticky.toNat = 0x90000000 := rfl
    have hlt32 := h.rc.isLt
    have hne0 : h.rc ≠ 0#32 := fun hz => by rw [hz] at hmt; simp [hsd] at hmt
    have hnot1 : ¬ (1 = 0 ∨ h.rc = 0#32) := fun hc => hc.elim (by decide) hne0
    have hnotst : ¬ (h.rc.toNat < 2 ^ 31) := by omega
    have hnotle : ¬ (h.rc.toNat ≤ lkRcSticky.toNat) := by omega
    have hlt_mt : 1 < h.rc.toNat - lkRcSticky.toNat := by omega
    unfold lkIncRcN; simp only [hnot1, hnotst, hnotle, hlt_mt, ↓reduceIte]
    have htn : (BitVec.ofNat 32 (h.rc.toNat - 1)).toNat = h.rc.toNat - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun heq => by
             have := congrArg BitVec.toNat heq; rw [htn] at this
             change h.rc.toNat - 1 = 1 at this; omega,
           fun heq => by
             have := congrArg BitVec.toNat heq; rw [htn] at this
             change h.rc.toNat - 1 = 0xFFFFFFFF at this; omega⟩

private theorem lkDecRc1_incRc1_cancel_any (h : LeanObjHdr) (hok : lkRcBandOk h 1) :
    lkDecRc1 (lkIncRcN h 1) = h := by
  rcases hok with h0 | hsf | hst | hmt
  · rw [lkIncRcN_persistent_noop h 1 h0, lkDecRc1_persistent_noop h h0]
  · unfold lkRcIsStickyFrozen at hsf; simp only [decide_eq_true_eq] at hsf
    have hsk : lkRcSticky.toNat = 0x90000000 := rfl
    have hsd : lkRcStickyDrop.toNat = 0xA0000000 := rfl
    rw [lkIncRcN_sticky_frozen h 1 hsf.1 hsf.2,
      lkDecRc1_stickyDrop_frozen h hsf.1 (by omega)]
  · exact lkDecRc1_incRc1_cancel h hst
  · exact lkDecRc1_incRc1_cancel_mt h hmt

public theorem getD_eq_getElem {α : Type} {l : List α} {i : Nat} {d : α}
    (h : i < l.length) : l.getD i d = l[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

public theorem list_eq_replicate_of_all {α : Type} {xs : List α} {n : Nat} {v : α}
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

public theorem bv64_add1_of_lt16 (i : BitVec 64) (h : i.toNat < 16) :
    (i + 1#64).toNat = i.toNat + 1 :=
  bv64_add1_toNat (by omega)

private theorem region_to_array64 : ∀ (n : Nat) (p : BitVec 64) (cap : Nat) (F : Mem 64 → Prop)
    (m : Mem 64), n * 8 ≤ cap → cap ≤ 2 ^ 64 → (region p cap ⋆ F) m →
    ∃ xs : List (BitVec 64), xs.length = n ∧
      (array64 p xs ⋆ region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ F) m
  | 0, p, cap, F, m, _, _, hm =>
      ⟨[], rfl, by
        simp only [Nat.zero_mul, BitVec.add_zero, Nat.sub_zero, array64_nil, emp_sep]; exact hm⟩
  | n + 1, p, cap, F, m, hle, hfit, hm => by
      rw [region_split_at (p := p) (a := 8) (b := cap) (by omega) hfit] at hm
      obtain ⟨m1, m2, hmu, hd, hr, hrest⟩ :=
        sep_iff.mp (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) (cap - 8) ⋆ F)) m)
      obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) hr
      have hcell : (cell64 p v ⋆ (region (p + 8#64) (cap - 8) ⋆ F)) m :=
        sep_iff.mpr ⟨m1, m2, hmu, hd, hv, hrest⟩
      obtain ⟨xs, hxs_len, hrest⟩ := region_to_array64 n (p + 8#64) (cap - 8) (cell64 p v ⋆ F) m
        (by omega) (by omega) (sep_cast hcell (by ac_rfl))
      refine ⟨v :: xs, by simp [hxs_len], ?_⟩
      rw [array64_cons, show p + BitVec.ofNat 64 ((n + 1) * 8) =
        p + 8#64 + BitVec.ofNat 64 (n * 8) by
          rw [addr_off_add]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_comm],
        show cap - (n + 1) * 8 = cap - 8 - n * 8 by omega]
      framecalc using hrest

private theorem array64_to_region : ∀ (p : BitVec 64) (xs : List (BitVec 64))
    (F : Mem 64 → Prop) (m : Mem 64), xs.length * 8 ≤ 2 ^ 64 →
    (array64 p xs ⋆ F) m → (region p (xs.length * 8) ⋆ F) m
  | p, [], F, m, _, hm => by
      simp only [List.length_nil, Nat.zero_mul, region_zero]; exact hm
  | p, x :: xs, F, m, hfit, hm => by
      rw [array64_cons] at hm
      have h1 : (region p 8 ⋆ (array64 (p + 8#64) xs ⋆ F)) m :=
        sep_mono (fun _ => cell64_to_region8) (sep_cast hm (by ac_rfl))
      have h2 := array64_to_region (p + 8#64) xs (region p 8 ⋆ F) m
        (by simp at hfit; omega) (sep_cast h1 (by ac_rfl))
      have h3 : ((region p 8 ⋆ region (p + 8#64) (xs.length * 8)) ⋆ F) m :=
        sep_cast h2 (by ac_rfl)
      rw [region_merge_off (n := (x :: xs).length * 8) rfl (by simp; omega) hfit] at h3
      exact h3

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
        lkRcIsLastRef hdr.rc = false ∧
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
        lkRcBandOk hdr 5 ∧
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
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]; exact hspec
  · simp only [hskip, ↓reduceIte] at hspec; rcases hspec with ⟨hdr, R, hnotlast, hm, hQ⟩
    sym =>
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ ?_
        dsimp only [lkDecRefInlineSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        exact ⟨hdr, R, hnotlast, hm, hQ⟩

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
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]; sym => fsteps
  · simp only [hskip, ↓reduceIte] at hspec; rcases hspec with ⟨hdr, R, hm, hQ⟩
    sym =>
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hInc _ _ _ _ ?_
        dsimp only [lkIncSpec, vals, Arg.val]; simp only [hskip, ↓reduceIte]
        refine ⟨hdr, R, hm, fun m' hm' => ?_⟩; sym => fsteps; tactic => exact hm'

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
    have stepInc : ∀ {Q' : Post []}, Q' () m → lkIncSpec (o, ()) m Q' X := fun h => by
      dsimp only [lkIncSpec]; simp only [hskip, ↓reduceIte]; exact h
    have stepDec : ∀ {Q' : Post []}, Q' () m → lkDecRefInlineSpec (o, ()) m Q' X := fun h => by
      dsimp only [lkDecRefInlineSpec]; simp only [hskip, ↓reduceIte]; exact h
    have stepTake : ∀ {Q' : Post [i64]}, Q' (o, ()) m → lkTakeRefByValSpec (o, ()) m Q' X :=
      fun h => by dsimp only [lkTakeRefByValSpec]; simp only [hskip, ↓reduceIte]; exact h
    sym =>
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (stepInc ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (stepInc ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (stepInc ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (stepInc ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hDec _ _ _ _ (stepDec ?_)
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hBorrow _ _ _ _ ?_; dsimp only [lkBorrowRefConstSpec]
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (stepInc ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hTake _ _ _ _ (stepTake ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hDec _ _ _ _ (stepDec ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hDec _ _ _ _ (stepDec ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hDec _ _ _ _ (stepDec ?_)
      fsteps
  · simp only [hskip, ↓reduceIte] at hspec
    rcases hspec with ⟨hdr, R, hok0, hm, hQ⟩
    let h1 := lkIncRcN hdr 1; let h2 := lkIncRcN h1 1
    let h3 := lkIncRcN h2 1; let h4 := lkIncRcN h3 1
    have hok1 : lkRcBandOk h1 4 := lkRcBandOk_step (k := 4) hok0
    have hok2 : lkRcBandOk h2 3 := lkRcBandOk_step (k := 3) hok1
    have hok3 : lkRcBandOk h3 2 := lkRcBandOk_step (k := 2) hok2
    have hnl4 := lkRcIsLastRef_incRc1_false (lkRcBandOk_weaken (by omega) hok3)
    have hnl3 := lkRcIsLastRef_incRc1_false (lkRcBandOk_weaken (by omega) hok2)
    have hnl2 := lkRcIsLastRef_incRc1_false (lkRcBandOk_weaken (by omega) hok1)
    have hnl1 := lkRcIsLastRef_incRc1_false (lkRcBandOk_weaken (by omega) hok0)
    have hc4 := lkDecRc1_incRc1_cancel_any h3 (lkRcBandOk_weaken (by omega) hok3)
    have hc3 := lkDecRc1_incRc1_cancel_any h2 (lkRcBandOk_weaken (by omega) hok2)
    have hc2 := lkDecRc1_incRc1_cancel_any h1 (lkRcBandOk_weaken (by omega) hok1)
    have hc1 := lkDecRc1_incRc1_cancel_any hdr (lkRcBandOk_weaken (by omega) hok0)
    have sInc : ∀ (h : LeanObjHdr) {m0 Q'}, (LeanObjHdr.bytesRep.atPtr o h ⋆ R) m0 →
        (∀ m', (LeanObjHdr.bytesRep.atPtr o (lkIncRcN h 1) ⋆ R) m' → Q' () m') →
        lkIncSpec (o, ()) m0 Q' X := fun h {_ _} hm0 hk => by
      dsimp only [lkIncSpec]; simp only [hskip, ↓reduceIte]; exact ⟨h, R, hm0, hk⟩
    have sDec : ∀ (h h' : LeanObjHdr) {m0 Q'}, lkRcIsLastRef h.rc = false → lkDecRc1 h = h' →
        (LeanObjHdr.bytesRep.atPtr o h ⋆ R) m0 →
        (∀ m', (LeanObjHdr.bytesRep.atPtr o h' ⋆ R) m' → Q' () m') →
        lkDecRefInlineSpec (o, ()) m0 Q' X := fun h h' {_ _} hnl hce hm0 hk => by
      dsimp only [lkDecRefInlineSpec]; simp only [hskip, ↓reduceIte]
      exact ⟨h, R, hnl, hm0, fun m' hm' => hk m' (hce ▸ hm')⟩
    have sTake : ∀ (h h' : LeanObjHdr) {m0 Q'}, lkRcIsLastRef h.rc = false → lkDecRc1 h = h' →
        (LeanObjHdr.bytesRep.atPtr o h ⋆ R) m0 →
        (∀ m', (LeanObjHdr.bytesRep.atPtr o h' ⋆ R) m' → Q' (o, ()) m') →
        lkTakeRefByValSpec (o, ()) m0 Q' X := fun h h' {_ _} hnl hce hm0 hk => by
      dsimp only [lkTakeRefByValSpec]; simp only [hskip, ↓reduceIte]
      exact ⟨h, R, hnl, hm0, fun m' hm' => hk m' (hce ▸ hm')⟩
    sym =>
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (sInc hdr hm fun m1 hm1 => ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (sInc h1 hm1 fun m2 hm2 => ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (sInc h2 hm2 fun m3 hm3 => ?_)
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (sInc h3 hm3 fun m4 hm4 => ?_)
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ (sDec h4 h3 hnl4 hc4 hm4 fun m5 hm5 => ?_)
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hBorrow _ _ _ _ ?_; dsimp only [lkBorrowRefConstSpec]
      fsteps; ftactic => apply wp_call_of_spec; refine hInc _ _ _ _ (sInc h3 hm5 fun m6 hm6 => ?_)
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hTake _ _ _ _ (sTake h4 h3 hnl4 hc4 hm6 fun m7 hm7 => ?_)
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ (sDec h3 h2 hnl3 hc3 hm7 fun m8 hm8 => ?_)
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ (sDec h2 h1 hnl2 hc2 hm8 fun m9 hm9 => ?_)
      fsteps; ftactic =>
        apply wp_call_of_spec; refine hDec _ _ _ _ (sDec h1 hdr hnl1 hc1 hm9 fun m10 hm10 => ?_)
      fsteps; tactic => exact hm10

/-- `lk_objref_nrvo_make` bumps `rc` by exactly `1` via `lkIncRcN hdr 1` (no-op on
scalar/persistent/sticky) and returns `o` after stealing the NRVO `object_ref`. -/
theorem lk_objref_nrvo_make_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec_ref_inline" lkDecRefInlineSpec)
    (hMake : Γ.Has "lean__make_shared_ref" lkMakeSharedRefSpec) :
    ∀ xs m Q X, lkObjrefNrvoMakeSpec xs m Q X →
      Func.wp Γ lk_objref_nrvo_make.body xs m Q X := by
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

/-- Relational two-zone drop step matching `lk_dec`'s real 5-band RC and iterative worklist drop
(`LkWorklistDrop`): no-op on null/scalar/unmapped (including `H_persist`), full worklist child
drop when `lkRcIsLastRef o.hdr.rc = true` (`1` or `0xFFFFFFFF`), else `H.decSharedAt p`. -/
@[expose] def lkTwoZoneDropRel (H_persist : LkPersistMap) (H : LkHeapMap)
    (p : BitVec 64) (H' : LkHeapMap) : Prop :=
  if p = 0#64 ∨ isTaggedScalar p = true then H' = H
  else match H p with
  | none => H' = H
  | some o =>
    if lkRcIsLastRef o.hdr.rc = true then
      ∃ maxStack, LkWorklistDrop H_persist p o (H.erase p) [] LkHeapMap.empty maxStack H'
    else H' = H.decSharedAt p

/-- Two-zone share step on `LkHeapMap`: no-op on null/scalar/unmapped (including `H_persist`),
otherwise `H.incAtN p 1`. -/
@[expose] def lkTwoZoneShareStep (H : LkHeapMap) (p : BitVec 64) : LkHeapMap :=
  if p = 0#64 ∨ isTaggedScalar p = true then H else H.incAtN p 1

/-- Well-formedness of a handle `p` against two-zone `(H_heap, H_persist)`: null, tagged scalar,
persistent `.olean` object, or heap object satisfying 5-band `lkRcBandOk o.hdr 1`. -/
@[expose] def LkTwoZoneWf (H_persist : LkPersistMap) (H_heap : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨
  (H_heap p = none ∧ ∃ o, H_persist p = some o) ∨
  ∃ o, H_heap p = some o ∧ lkRcBandOk o.hdr 1

private theorem lkHeapMap_insert_insert_same (H : LkHeapMap) (p : BitVec 64)
    (o1 o2 : LkHeapObj) : (H.insert p o1).insert p o2 = H.insert p o2 := by
  funext q
  by_cases hq : q = p <;> simp [LkHeapMap.insert, hq]

theorem lkTwoZone_share_drop_cancel (H_persist : LkPersistMap)
    (H : LkHeapMap) (p : BitVec 64) (H' : LkHeapMap)
    (hwf : LkTwoZoneWf H_persist H p) (hSh : H' = lkTwoZoneShareStep H p) :
    lkTwoZoneDropRel H_persist H' p H := by
  subst hSh
  unfold lkTwoZoneShareStep lkTwoZoneDropRel
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp [hskip]
  · simp only [hskip, ↓reduceIte]
    rcases hwf with rfl | hsc | ⟨hnone, _⟩ | ⟨o, hmem, hok⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    · simp [LkHeapMap.incAtN, hnone]
    · simp only [LkHeapMap.incAtN, hmem, LkHeapMap.insert, ↓reduceIte]
      have hnl : lkRcIsLastRef (lkIncRcN o.hdr 1).rc = false := lkRcIsLastRef_incRc1_false hok
      simp only [hnl, Bool.false_eq_true, ↓reduceIte, LkHeapMap.decSharedAt, LkHeapMap.insert,
        ↓reduceIte]
      rw [lkDecRc1_incRc1_cancel_any o.hdr hok, lkHeapMap_insert_insert_same]
      exact (lkHeapMap_insert_self_eq hmem).symm

/-- Concrete `Rep.RcOwnedRep` instance over `LkTwoZoneInv rt H_heap H_persist`:
moved-from sentinel matches `m_obj = 1ULL` (`lk_box(0)`), `dropRel` matches `lk_dec`'s real
5-band `LkWorklistDrop` semantics, and `inc` + `dec` cancel on all valid 5-band objects. -/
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
  movedVal := fun p => p = 1#64
  dropRel := lkTwoZoneDropRel H_persist
  wf_moved := fun _ _ hm => Or.inr (Or.inl (by subst hm; exact isTaggedScalar_one))
  drop_moved_noop := fun _ _ hm => by subst hm; simp [lkTwoZoneDropRel, isTaggedScalar_one]
  copyRel? := some (fun H p H' p' => p' = p ∧ H' = lkTwoZoneShareStep H p)
  isScalar := fun p => isTaggedScalar p = true
  isPersistent := fun H p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ((H p = none ∧ ∃ o, H_persist p = some o) ∨ (∃ o, H p = some o ∧ o.hdr.rc = 0#32))
  isExcl := fun H p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ ∃ o, H p = some o ∧ lkRcIsLastRef o.hdr.rc = true
  shareRel := fun H p H' => H' = lkTwoZoneShareStep H p
  share_moved_noop := fun _ _ hm => by subst hm; simp [lkTwoZoneShareStep, isTaggedScalar_one]
  share_scalar_noop := fun _ _ hs => by simp [lkTwoZoneShareStep, hs]
  drop_scalar_noop := fun _ _ hs => by simp [lkTwoZoneDropRel, hs]
  share_persistent_noop := fun H p hp => by
    rcases hp with ⟨hne, hsc, ⟨hnone, _⟩ | ⟨o, hmem, h0⟩⟩
    · simp [lkTwoZoneShareStep, hne, hsc, LkHeapMap.incAtN, hnone]
    · simp only [lkTwoZoneShareStep, hne, hsc, Bool.false_eq_true, or_self, ↓reduceIte,
        LkHeapMap.incAtN, hmem, lkIncRcN_persistent_noop o.hdr 1 h0]
      exact (lkHeapMap_insert_self_eq hmem).symm
  drop_persistent_noop := fun H p hp => by
    rcases hp with ⟨hne, hsc, ⟨hnone, _⟩ | ⟨o, hmem, h0⟩⟩
    · simp [lkTwoZoneDropRel, hne, hsc, hnone]
    · have hnl : lkRcIsLastRef o.hdr.rc = false := by rw [h0]; decide
      simp only [lkTwoZoneDropRel, hne, hsc, Bool.false_eq_true, or_self, ↓reduceIte,
        hmem, hnl, LkHeapMap.decSharedAt, lkDecRc1_persistent_noop o.hdr h0]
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

private theorem lkTwoZone_focus_hdr {rt p : BitVec 64} {eo : LkHeapObj} {hdr' : LeanObjHdr}
    {H_heap : LkHeapMap} {H_persist : LkPersistMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hHp : H_heap p = some eo) (hrc' : hdr'.rc ≠ 0#32) (hwf' : eo.pay.Wf hdr' eo.cap)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m) :
    ∃ G : Mem 64 → Prop,
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ G) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ G) m' →
        (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') ∧
        (LkTwoZoneInv rt (H_heap.insert p { eo with hdr := hdr' }) H_persist ⋆ F) m' := by
  rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
  rcases sep_iff.mp (sep_cast hm1 (by ac_rfl) :
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) with
    ⟨mH, mR, hmEq, hdisjM, hHZ, hMR⟩
  rcases hHZ with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjQ, hdomH, hdomQ,
    hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hobjWf, hliveDom, hmH⟩
  have hp_mem : p ∈ addrs := (hdomH p).mp ⟨eo, hHp⟩
  have hwf_p := hobjWf p eo (Or.inl hHp)
  have hsplit := lkHeapObjsMem_split_mem H_heap hnd hp_mem hHp
  have hmFull : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      (if rm.delCap = 0 then emp
       else array64 rm.delStack ([] ++ dsRest) ⋆
            region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
      lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      (LkPersistMem H_persist ⋆ F)) m := by
    refine sep_cast (sep_iff.mpr ⟨mH, mR, hmEq, hdisjM, hmH, hMR⟩) (by ac_rfl)
  rw [hsplit] at hmFull
  unfold LkHeapObj.atPtr at hmFull
  let Frame := eo.pay.atPtr p eo.cap ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
    (if rm.delCap = 0 then emp
     else array64 rm.delStack ([] ++ dsRest) ⋆
          region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
    lkHeapObjsMem H_heap (addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem H_persist ⋆ F
  refine ⟨Frame, hwf_p.1, hwf_p.2.1, sep_cast hmFull (by dsimp only [Frame]; ac_rfl),
    fun m' hm' => ?_⟩
  have hcap_pres : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := by
    intro k ⟨cap, hld, hle⟩
    have hld1 := lkRtMetaMem_load_delCap (sep_cast hmFull (by ac_rfl) :
      (lkRtMetaMem rt rm ⋆ (LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p eo.cap ⋆
        MultiHeapInv rt regs live ⋆
        (if rm.delCap = 0 then emp
         else array64 rm.delStack ([] ++ dsRest) ⋆
              region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
        lkHeapObjsMem H_heap (addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem H_persist ⋆ F)) m)
    have hld2 := lkRtMetaMem_load_delCap (sep_cast hm' (by dsimp only [Frame]; ac_rfl) :
      (lkRtMetaMem rt rm ⋆ (LeanObjHdr.bytesRep.atPtr p hdr' ⋆ eo.pay.atPtr p eo.cap ⋆
        MultiHeapInv rt regs live ⋆
        (if rm.delCap = 0 then emp
         else array64 rm.delStack ([] ++ dsRest) ⋆
              region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
        lkHeapObjsMem H_heap (addrs.erase p) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem H_persist ⋆ F)) m')
    rw [hld1] at hld; cases hld; exact ⟨_, hld2, hle⟩
  refine ⟨hcap_pres, sep_pure_l.mpr ⟨fun q => ?_, ?_⟩⟩
  · by_cases hqp : q = p
    · subst hqp; exact Or.inr ((hdisjHP q).resolve_left (by simp [hHp]))
    · rw [lkHeapMap_insert_ne _ hqp]; exact hdisjHP q
  · let H' := H_heap.insert p { eo with hdr := hdr' }
    have hcongr := lkHeapObjsMem_congr (addrs.erase p) fun q hq =>
      (lkHeapMap_insert_ne H_heap (ne_of_mem_erase_nodup hnd hq) { eo with hdr := hdr' }).symm
    have hsplit' := lkHeapObjsMem_split_mem H' hnd hp_mem (lkHeapMap_insert_self _ _ _)
    have hm1' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (if rm.delCap = 0 then emp
         else array64 rm.delStack ([] ++ dsRest) ⋆
              region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)) ⋆
        lkHeapObjsMem H' addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
        (LkPersistMem H_persist ⋆ F)) m' := by
      rw [hsplit', ← hcongr]; unfold LkHeapObj.atPtr; dsimp only [Frame] at hm'
      exact sep_cast hm' (by ac_rfl)
    refine sep_cast
      (sep_mono (P' := LkHeapZoneInv rt H' [] LkHeapMap.empty) (fun m0 hm0 => ?_) hm1')
      (by ac_rfl)
    refine ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, fun q => Or.inr rfl,
      fun q => ?_, hdomQ, hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, fun q o hqo => ?_,
      fun q => ?_, hm0⟩
    · by_cases hqp : q = p
      · subst hqp; simp [H', lkHeapMap_insert_self, hp_mem]
      · simp [H', lkHeapMap_insert_ne _ hqp, hdomH q]
    · rcases hqo with h1 | h2
      · by_cases hqp : q = p
        · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
          subst h1
          exact ⟨hwf_p.1, hwf_p.2.1, hwf_p.2.2.1, hrc', hwf_p.2.2.2.2.1, hwf', hwf_p.2.2.2.2.2.2⟩
        · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1; exact hobjWf q o (Or.inl h1)
      · exact hobjWf q o (Or.inr h2)
    · rw [hliveDom q]; refine or4_iff_mpz_hdr (fun q0 o0 lc => ?_)
      constructor
      · rintro (h1 | h2)
        · by_cases hqp : q0 = p
          · subst hqp; rw [hHp, Option.some.injEq] at h1; subst h1
            exact ⟨{ eo with hdr := hdr' }, Or.inl (lkHeapMap_insert_self _ _ _), rfl⟩
          · exact ⟨o0, Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqp]; exact h1), rfl⟩
        · exact ⟨o0, Or.inr h2, rfl⟩
      · rintro (h1 | h2)
        · by_cases hqp : q0 = p
          · subst hqp; dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1
            subst h1; exact ⟨eo, Or.inl hHp, rfl⟩
          · dsimp only [H'] at h1
            exact ⟨o0, Or.inl (by rwa [lkHeapMap_insert_ne _ hqp] at h1), rfl⟩
        · exact ⟨o0, Or.inr h2, rfl⟩
where
  or4_iff_mpz_hdr {A B C : Prop} {H1 H2 Hq : LkHeapMap} {p : BitVec 64}
      (h : ∀ q o lc,
        ((H1 q = some o ∨ Hq q = some o) →
          ∃ o', (H2 q = some o' ∨ Hq q = some o') ∧ o'.pay = o.pay) ∧
        ((H2 q = some o ∨ Hq q = some o) →
          ∃ o', (H1 q = some o' ∨ Hq q = some o') ∧ o'.pay = o.pay)) :
      (A ∨ B ∨ C ∨ ∃ q o lc, (H1 q = some o ∨ Hq q = some o) ∧ o.pay.mpzBuf? = some (p, lc)) ↔
      (A ∨ B ∨ C ∨ ∃ q o lc, (H2 q = some o ∨ Hq q = some o) ∧ o.pay.mpzBuf? = some (p, lc)) := by
    constructor <;> rintro (h1 | h2 | h3 | ⟨q, o, lc, hqo, hmb⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨o', hqo', hpeq⟩ := (h q o lc).1 hqo
      exact Or.inr (Or.inr (Or.inr ⟨q, o', lc, hqo', by rwa [hpeq]⟩))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨o', hqo', hpeq⟩ := (h q o lc).2 hqo
      exact Or.inr (Or.inr (Or.inr ⟨q, o', lc, hqo', by rwa [hpeq]⟩))

private theorem lkHeapMap_decSharedAt_of_skip {rt p : BitVec 64} {H : LkHeapMap}
    {H_persist : LkPersistMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hskip : p = 0#64 ∨ isTaggedScalar p = true) (hm : (LkTwoZoneInv rt H H_persist ⋆ F) m) :
    H.decSharedAt p = H := by
  unfold LkHeapMap.decSharedAt
  cases hhp : H p with
  | none => rfl
  | some eo =>
    rcases sep_pure_l.mp hm with ⟨_, hm1⟩
    rcases sep_iff.mp (sep_cast hm1 (by ac_rfl) :
      (LkHeapZoneInv rt H [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) with
      ⟨_, _, _, _, hHZ, _⟩
    rcases hHZ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hobjWf, _, _⟩
    have ⟨hp0, hsc, _⟩ := hobjWf p eo (Or.inl hhp)
    rcases hskip with rfl | hsc'
    · exact absurd rfl hp0
    · rw [hsc] at hsc'; exact Bool.noConfusion hsc'

theorem lkIncSpec_twoZone {rt p : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hwf : LkTwoZoneWf H_persist H_heap p)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hk : ∀ m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneInv rt (lkTwoZoneShareStep H_heap p) H_persist ⋆ F) m' → Q () m') :
    lkIncSpec (p, ()) m Q X := by
  unfold lkIncSpec; unfold lkTwoZoneShareStep at hk
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp only [hskip, ↓reduceIte] at hk ⊢
    exact hk m (fun _ h => h) hm
  · simp only [hskip, ↓reduceIte] at hk ⊢
    rcases hwf with rfl | hsc | ⟨hnone, po, hPp⟩ | ⟨eo, hHp, _⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    · rcases sep_pure_l.mp hm with ⟨hdisjHP, hm1⟩
      rcases sep_iff.mp (sep_cast hm1 (by ac_rfl) :
        (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) with
        ⟨mH, mR, hmEq, hdisjM, hHZ, hMR⟩
      rcases hHZ with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjQ, hdomH, hdomQ,
        hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hobjWf, hliveDom, hmH⟩
      let dsMem := if rm.delCap = 0 then emp
        else array64 rm.delStack ([] ++ dsRest) ⋆
          region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)
      let hzBody := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ dsMem ⋆
        lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
      have hmFull : (LkPersistMem H_persist ⋆ (hzBody ⋆ F)) m :=
        sep_cast (sep_iff.mpr ⟨mH, mR, hmEq, hdisjM, hmH, hMR⟩)
          (by dsimp only [hzBody, dsMem]; ac_rfl)
      obtain ⟨_, _, hrc0, G, hmG, hClose⟩ := lkPersistMem_open hPp hmFull
      have hld1 := lkRtMetaMem_load_delCap (sep_cast hmFull (by dsimp only [hzBody]; ac_rfl) :
        (lkRtMetaMem rt rm ⋆ (LkPersistMem H_persist ⋆ MultiHeapInv rt regs live ⋆ dsMem ⋆
          lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m)
      refine ⟨po.hdr, G, hmG, fun m' hm' => ?_⟩
      rw [lkIncRcN_persistent_noop po.hdr 1 hrc0] at hm'
      have hmP' := hClose m' hm'
      have hld2 := lkRtMetaMem_load_delCap (sep_cast hmP' (by dsimp only [hzBody]; ac_rfl) :
        (lkRtMetaMem rt rm ⋆ (LkPersistMem H_persist ⋆ MultiHeapInv rt regs live ⋆ dsMem ⋆
          lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m')
      have hcap' : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m' := by
        intro k ⟨cap, hld, hle⟩; rw [hld1] at hld; cases hld; exact ⟨_, hld2, hle⟩
      have hmHZ' : (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m' :=
        sep_mono (fun m0 hm0 => ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, hqnd, hdisjQ,
          hdomH, hdomQ, hdelLen, hdelLe, hliveObjs, hcap0, hcapPos, hobjWf, hliveDom, hm0⟩)
          (sep_cast hmP' (by dsimp only [hzBody, dsMem]; ac_rfl))
      simp only [LkHeapMap.incAtN, hnone] at hk
      exact hk m' hcap' (sep_pure_l.mpr ⟨hdisjHP, sep_cast hmHZ' (by ac_rfl)⟩)
    · have hrc0 : eo.hdr.rc ≠ 0#32 := by
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        rcases sep_iff.mp (sep_cast hm1 (by ac_rfl) :
          (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) with
          ⟨_, _, _, _, hHZ, _⟩
        rcases hHZ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hobjWf, _, _⟩
        exact (hobjWf p eo (Or.inl hHp)).2.2.2.1
      have hwf_eo : eo.pay.Wf eo.hdr eo.cap := by
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        rcases sep_iff.mp (sep_cast hm1 (by ac_rfl) :
          (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m) with
          ⟨_, _, _, _, hHZ, _⟩
        rcases hHZ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hobjWf, _, _⟩
        exact (hobjWf p eo (Or.inl hHp)).2.2.2.2.2.1
      have hwf_inc : eo.pay.Wf (lkIncRcN eo.hdr 1) eo.cap := by
        have h1 : (lkIncRcN eo.hdr 1).tag = eo.hdr.tag ∧
            (lkIncRcN eo.hdr 1).other = eo.hdr.other := by
          unfold lkIncRcN
          split
          · exact ⟨rfl, rfl⟩
          · split
            · split <;> exact ⟨rfl, rfl⟩
            · split
              · exact ⟨rfl, rfl⟩
              · split <;> exact ⟨rfl, rfl⟩
        cases hp : eo.pay <;> rw [hp] at hwf_eo <;> unfold LkObjPayload.Wf at hwf_eo ⊢ <;>
          simp only [h1.1, h1.2] <;> exact hwf_eo
      obtain ⟨G, _, _, hmG, hRe⟩ := lkTwoZone_focus_hdr hHp (lkIncRcN_never_zero eo.hdr 1 hrc0)
        hwf_inc hm
      refine ⟨eo.hdr, G, hmG, fun m' hm' => ?_⟩
      obtain ⟨hcap', hm''⟩ := hRe m' hm'
      simp only [LkHeapMap.incAtN, hHp] at hk
      exact hk m' hcap' hm''

/-- WP bridge for `lkTwoZoneOwnedRep.shareRel`: compiled `lk_inc` executes `shareRel` over
`LkTwoZoneInv rt H_heap H_persist` for any 5-band well-formed handle `p` (scalar, persistent,
sticky, ST, or active MT). -/
theorem lkTwoZoneOwnedRep_share_wp (Γ : Env) (hIncN : Γ.Has "lk_inc_n" lkIncNSpec)
    (rt p : BitVec 64) (H_heap : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop)
    (m : Mem 64) (Q : Post []) (X : XPost)
    (hwf : LkTwoZoneWf H_persist H_heap p)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ H' m', (lkTwoZoneOwnedRep rt H_persist).shareRel H_heap p H' →
      (LkTwoZoneInv rt H' H_persist ⋆ F) m' → Q () m') :
    Func.wp Γ lk_inc.body (p, ()) m Q X :=
  lk_inc_wp Γ hIncN (p, ()) m Q X (lkIncSpec_twoZone hwf hm fun m' _ hm' =>
    hQ (lkTwoZoneShareStep H_heap p) m' rfl hm')

/-- Precondition certifying that `lk_dec(rt, p)` transitions `H ↦ H'` cleanly in memory `m`
(no-op on null/scalar/persistent, shared RC decrement, or full `LkWorklistDrop` with adequate
`LkHasDelCap`). -/
@[expose] def LkDecReady (rt : BitVec 64) (H_persist : LkPersistMap)
    (H : LkHeapMap) (p : BitVec 64) (H' : LkHeapMap) (m : Mem 64) : Prop :=
  if p = 0#64 ∨ isTaggedScalar p = true then H' = H
  else match H p with
  | none => H' = H ∧ ∃ po, H_persist p = some po
  | some eo =>
    if lkRcIsLastRef eo.hdr.rc = true then
      ∃ maxStack, LkHasDelCap rt maxStack m ∧
        LkWorklistDrop H_persist p eo (H.erase p) [] LkHeapMap.empty maxStack H'
    else H' = H.decSharedAt p

theorem lkDecReady_mono {rt p : BitVec 64} {H_persist : LkPersistMap}
    {H H' : LkHeapMap} {m m' : Mem 64}
    (hcap : ∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m')
    (h : LkDecReady rt H_persist H p H' m) : LkDecReady rt H_persist H p H' m' := by
  unfold LkDecReady at h ⊢
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp only [hskip, ↓reduceIte] at h ⊢; exact h
  · simp only [hskip, ↓reduceIte] at h ⊢
    cases hHp : H p with
    | none => rw [hHp] at h; exact h
    | some eo =>
      rw [hHp] at h
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · simp only [hlast, ↓reduceIte] at h ⊢
        rcases h with ⟨ms, hdc, hwl⟩; exact ⟨ms, hcap ms hdc, hwl⟩
      · simp only [hlast] at h ⊢; exact h

private theorem lkDecReady_of_wf_drop {rt p : BitVec 64} {H_persist : LkPersistMap}
    {H H' : LkHeapMap} {m : Mem 64}
    (hwf : LkTwoZoneWf H_persist H p) (hdrop : lkTwoZoneDropRel H_persist H p H')
    (hcap : ∀ eo, H p = some eo → lkRcIsLastRef eo.hdr.rc = true →
      ∃ maxStack, LkWorklistDrop H_persist p eo (H.erase p) [] LkHeapMap.empty maxStack H' ∧
        LkHasDelCap rt maxStack m) :
    LkDecReady rt H_persist H p H' m := by
  unfold LkDecReady; unfold lkTwoZoneDropRel at hdrop
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp only [hskip, ↓reduceIte] at hdrop ⊢; exact hdrop
  · simp only [hskip, ↓reduceIte] at hdrop ⊢
    rcases hwf with rfl | hsc | ⟨hnone, po, hPp⟩ | ⟨eo, hHp, _⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    · simp only [hnone] at hdrop ⊢; exact ⟨hdrop, po, hPp⟩
    · simp only [hHp] at hdrop ⊢
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · simp only [hlast, ↓reduceIte]
        obtain ⟨ms, hwl, hdc⟩ := hcap eo hHp hlast; exact ⟨ms, hdc, hwl⟩
      · simp only [hlast] at hdrop ⊢; exact hdrop

theorem lkDecSpec_of_ready {rt p : BitVec 64} {H_persist : LkPersistMap}
    {H H' : LkHeapMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hr : LkDecReady rt H_persist H p H' m)
    (hm : (LkTwoZoneInv rt H H_persist ⋆ F) m)
    (hk : ∀ r m', (∀ k, LkHasDelCap rt k m → LkHasDelCap rt k m') →
      (LkTwoZoneInv rt H' H_persist ⋆ F) m' → Q (r, ()) m') :
    lkDecSpec (rt, p, ()) m Q X := by
  refine ⟨H, H_persist, F, hm, ?_⟩
  unfold LkDecReady at hr
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · simp only [hskip, ↓reduceIte] at hr; subst hr
    have hnoop := lkHeapMap_decSharedAt_of_skip hskip hm
    right; left; refine ⟨hskip.elim Or.inl (Or.inr ∘ Or.inl), fun m' hc hm' => ?_⟩
    rw [hnoop] at hm'; exact hk 0#32 m' hc hm'
  · simp only [hskip, ↓reduceIte] at hr
    match hHp : H p with
    | none =>
      rw [hHp] at hr; rcases hr with ⟨rfl, po, hPp⟩
      left; exact ⟨po, hPp, hk 0#32 m (fun _ h => h) hm⟩
    | some eo =>
      rw [hHp] at hr
      by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
      · simp only [hlast, ↓reduceIte] at hr; rcases hr with ⟨ms, hdc, hwl⟩
        right; right; exact ⟨eo, H', ms, rfl, hlast, hwl, hdc, fun m' hc hm' => hk 1#32 m' hc hm'⟩
      · have hnl : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
        simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hr; subst hr
        right; left; exact ⟨Or.inr (Or.inr ⟨eo, rfl, hnl⟩), fun m' hc hm' => hk 0#32 m' hc hm'⟩

/-- WP bridge for `lkTwoZoneOwnedRep.dropRel`: compiled `lk_dec` executes `dropRel` (including
real iterative `LkWorklistDrop` child reclamation on last-ref ST/MT objects) over
`LkTwoZoneInv rt H_heap H_persist`. -/
theorem lkTwoZoneOwnedRep_drop_wp (Γ : Env)
    (hDropChildren : Γ.Has "lk_drop_children" lkDropChildrenSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (rt p : BitVec 64) (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap)
    (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hwf : LkTwoZoneWf H_persist H_heap p)
    (hdrop : (lkTwoZoneOwnedRep rt H_persist).dropRel H_heap p H_heap')
    (hcap : ∀ eo, H_heap p = some eo → lkRcIsLastRef eo.hdr.rc = true →
      ∃ maxStack,
        LkWorklistDrop H_persist p eo (H_heap.erase p) [] LkHeapMap.empty maxStack H_heap' ∧
        LkHasDelCap rt maxStack m)
    (hm : (LkTwoZoneInv rt H_heap H_persist ⋆ F) m)
    (hQ : ∀ r m', (LkTwoZoneInv rt H_heap' H_persist ⋆ F) m' → Q (r, ()) m') :
    Func.wp Γ lk_dec.body (rt, p, ()) m Q X :=
  lk_dec_wp Γ hDropChildren hFree (rt, p, ()) m Q X
    (lkDecSpec_of_ready (lkDecReady_of_wf_drop hwf hdrop hcap) hm fun r m' _ hm' => hQ r m' hm')

/-- `lk_scoped_objref_outlive(rt, o)`: proves `scoped_obj_ref::share()` creates an independent
owning `scoped_obj_ref` that outlives `owner` (`~owner` drops the shared copy without freeing)
and `~outer` frees `o` (and its entire subtree via `LkWorklistDrop` if `rc ∈ {1, 0xFFFFFFFF}`)
with `0` leak and exact `LkTwoZoneInv` restoration! -/
@[expose] def lkScopedObjrefOutliveSpec : Spec [i64, i64] [i64] :=
  fun (rt, o, ()) m Q _ =>
    ∃ (H_heap H_heap' : LkHeapMap) (H_persist : LkPersistMap) (F : Mem 64 → Prop),
      LkTwoZoneWf H_persist H_heap o ∧
      lkTwoZoneDropRel H_persist H_heap o H_heap' ∧
      (∀ eo, H_heap o = some eo → lkRcIsLastRef eo.hdr.rc = true →
        ∃ maxStack,
          LkWorklistDrop H_persist o eo (H_heap.erase o) [] LkHeapMap.empty maxStack H_heap' ∧
          LkHasDelCap rt maxStack m) ∧
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ∀ m', (LkTwoZoneInv rt H_heap' H_persist ⋆ F) m' → Q (o, ()) m'

theorem lk_scoped_objref_outlive_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecSpec) :
    ∀ xs m Q X, lkScopedObjrefOutliveSpec xs m Q X →
      Func.wp Γ lk_scoped_objref_outlive.body xs m Q X := by
  rintro ⟨rt, o, ⟨⟩⟩ m Q X ⟨H_heap, H_heap', H_persist, F, hwf, hdrop, hcap, hm, hQ⟩
  dsimp only [Func.wp, lk_scoped_objref_outlive, lk_scoped_objref_outlive_body]
  have hreadyFinal : LkDecReady rt H_persist H_heap o H_heap' m :=
    lkDecReady_of_wf_drop hwf hdrop hcap
  have hready1 : ∀ H m0, LkDecReady rt H_persist H 1#64 H m0 := fun H m0 => by
    unfold LkDecReady; simp [isTaggedScalar_one]
  have hreadyRestore : ∀ m0,
      LkDecReady rt H_persist (lkTwoZoneShareStep H_heap o) o H_heap m0 := fun m0 => by
    unfold LkDecReady
    by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
    · simp [lkTwoZoneShareStep, hskip]
    · simp only [hskip, ↓reduceIte]
      rcases hwf with rfl | hsc | ⟨hnone, po, hPp⟩ | ⟨eo, hHp, hok⟩
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · simp [lkTwoZoneShareStep, hskip, LkHeapMap.incAtN, hnone]; exact ⟨po, hPp⟩
      · have hsh : lkTwoZoneShareStep H_heap o =
            H_heap.insert o { eo with hdr := lkIncRcN eo.hdr 1 } := by
          simp [lkTwoZoneShareStep, hskip, LkHeapMap.incAtN, hHp]
        rw [hsh, lkHeapMap_insert_self]
        simp only [lkRcIsLastRef_incRc1_false hok, Bool.false_eq_true, ↓reduceIte]
        unfold LkHeapMap.decSharedAt; rw [lkHeapMap_insert_self]; dsimp only
        rw [lkDecRc1_incRc1_cancel_any eo.hdr hok, lkHeapMap_insert_insert_same]
        exact (lkHeapMap_insert_self_eq hHp).symm
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; refine hInc _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine lkIncSpec_twoZone hwf hm fun m1 hc1 hm1 => ?_
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
          refine lkDecSpec_of_ready (hready1 _ m1) hm1 fun _ m2 hc2 hm2 => ?_
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
              refine lkDecSpec_of_ready (hreadyRestore m2) hm2 fun _ m3 hc3 hm3 => ?_
              sym =>
                fsteps
                ftactic =>
                  apply wp_call_of_spec; refine hDec _ _ _ _ ?_; dsimp only [vals, Arg.val]
                  refine lkDecSpec_of_ready
                    (lkDecReady_mono (fun k hk => hc3 k (hc2 k (hc1 k hk))) hreadyFinal)
                    hm3 fun _ m4 _ hm4 => ?_
                  sym => fsteps; tactic => exact hm4

private theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h1 : SameRegionsGeom r1 r2) (h2 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 := by
  refine ⟨h2.1.trans h1.1, fun k hk1 hk3 => ?_⟩
  have hk2 : k < r2.length := by have := h1.1; omega
  have a := h1.2 k hk1 hk2; have b := h2.2 k hk2 hk3
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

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

/-- `lk_buf8_push(mh, b, val)`: appends `val` into inline storage (`size < cap`, `data = 0`),
existing heap storage (`size < cap`, `data ≠ 0`), or spills/doubles onto `C0MultiHeap`
(`size = cap`), with exact OOM rollback (`0#64`) leaving buffer and allocator intact. -/
@[expose] def lkBuf8PushSpec : Spec [i64, i64, i64] [i64] :=
  fun (mh, b, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (data size cap : BitVec 64)
      (inl heap : List (BitVec 64)) (heapCap : Nat) (R : Mem 64 → Prop),
      inl.length = 8 ∧ size.toNat ≤ cap.toNat ∧
      (data = 0#64 → cap.toNat = 8) ∧
      (data ≠ 0#64 → heap.length = cap.toNat ∧ cap.toNat * 8 ≤ heapCap ∧
        heapCap ≤ 2 ^ 64 ∧ live data = some heapCap) ∧
      let heapFoot :=
        if data = 0#64 then emp
        else array64 data heap ⋆
             region (data + BitVec.ofNat 64 (heap.length * 8)) (heapCap - heap.length * 8)
      (MultiHeapInv mh regs live ⋆ lkU64BufHdrMem b data size cap ⋆
       array64 (b + 24#64) inl ⋆ heapFoot ⋆ R) m ∧
      ∀ ok m',
        ((ok = 0#64 ∧ size = cap ∧
          (MultiHeapInv mh regs live ⋆ lkU64BufHdrMem b data size cap ⋆
           array64 (b + 24#64) inl ⋆ heapFoot ⋆ R) m') ∨
         (ok = 1#64 ∧
          if size.toNat < cap.toNat then
            let inl' := if data = 0#64 then inl.set size.toNat val else inl
            let heap' := if data = 0#64 then heap else heap.set size.toNat val
            let heapFoot' :=
              if data = 0#64 then emp
              else array64 data heap' ⋆
                   region (data + BitVec.ofNat 64 (heap'.length * 8)) (heapCap - heap'.length * 8)
            (MultiHeapInv mh regs live ⋆ lkU64BufHdrMem b data (size + 1#64) cap ⋆
             array64 (b + 24#64) inl' ⋆ heapFoot' ⋆ R) m'
          else
            ∃ (regs' : List RegionEntry) (next : BitVec 64) (newHeap : List (BitVec 64))
              (newAllocCap : Nat),
              let newCap := if cap = 0#64 then 8#64 else cap * 2#64
              let live' := if data = 0#64 then live.insert next newAllocCap
                           else (live.insert next newAllocCap).erase data
              SameRegionsGeom regs regs' ∧ next ≠ 0#64 ∧
              newHeap.length = newCap.toNat ∧ newCap.toNat * 8 ≤ newAllocCap ∧
              newAllocCap ≤ 2 ^ 64 ∧ live next = none ∧
              (∀ j, j < size.toNat → newHeap[j]? =
                if data = 0#64 then inl[j]? else heap[j]?) ∧
              newHeap[size.toNat]? = some val ∧
              (MultiHeapInv mh regs' live' ⋆ lkU64BufHdrMem b next (size + 1#64) newCap ⋆
               array64 (b + 24#64) inl ⋆ array64 next newHeap ⋆
               region (next + BitVec.ofNat 64 (newHeap.length * 8))
                 (newAllocCap - newHeap.length * 8) ⋆ R) m')) →
        Q (ok, ()) m'

theorem lk_buf8_push_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkBuf8PushSpec xs m Q X → Func.wp Γ lk_buf8_push.body xs m Q X := by
  rintro ⟨mh, b, val, ⟨⟩⟩ m Q X ⟨regs, live, data, size, cap, inl, heap, heapCap, R,
    hinl, hszLe, hdata0, hdataNe, hm, hQ⟩
  dsimp only [Func.wp, lk_buf8_push, lk_buf8_push_body]
  unfold lkU64BufHdrMem at hm
  by_cases hfull : size = cap
  · subst hfull
    let newCap := if size = 0#64 then 8#64 else size * 2#64
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_join_group
          (fun _ mJ =>
            ∃ (regsJ : List RegionEntry) (liveJ : AllocMap) (nextJ : BitVec 64)
              (xsJ : List (BitVec 64)) (capJ : Nat),
              SameRegionsGeom regs regsJ ∧ nextJ ≠ 0#64 ∧
              xsJ.length = newCap.toNat ∧ size.toNat < newCap.toNat ∧
              newCap.toNat * 8 ≤ capJ ∧ capJ ≤ 2 ^ 64 ∧
              live nextJ = none ∧
              liveJ = (if data = 0#64 then AllocMap.insert live nextJ capJ
                       else (AllocMap.insert live nextJ capJ).erase data) ∧
              (∀ j, j < size.toNat → xsJ[j]? = if data = 0#64 then inl[j]? else heap[j]?) ∧
              (MultiHeapInv mh regsJ liveJ ⋆ lkU64BufHdrMem b nextJ size newCap ⋆
               array64 (b + 24#64) inl ⋆ array64 nextJ xsJ ⋆
               region (nextJ + BitVec.ofNat 64 (xsJ.length * 8)) (capJ - xsJ.length * 8) ⋆ R) mJ)
          (fun _ _ mJ hJ => ?_) (fun J hJ => ?_)
        · rcases hJ with ⟨regsJ, liveJ, nextJ, xsJ, capJ, hgeomJ, hneJ, hlenJ, hltJ, hleJ, hfitJ,
            hnoneJ, hliveJ, hprefJ, hmJ⟩
          unfold lkU64BufHdrMem at hmJ
          have hidxJ : size.toNat < xsJ.length := by omega
          sym =>
            fsteps
            tactic =>
              rename_i pk hpk_eq hpk_len _ mEnd hmEnd
              right; refine ⟨rfl, ?_⟩
              rw [ite_eq_right (Nat.lt_irrefl _)]
              refine ⟨regsJ, nextJ, pk, capJ, hgeomJ, hneJ, by dsimp only [newCap] at hlenJ; omega,
                hleJ, hfitJ, hnoneJ, ?_, ?_, ?_⟩
              · intro j hj; subst hpk_eq
                rw [List.getElem?_set_ne (by omega)]; exact hprefJ j hj
              · subst hpk_eq; exact List.getElem?_set_self hidxJ
              · subst hliveJ hpk_eq; unfold lkU64BufHdrMem
                simp only [hlenJ] at hmEnd ⊢
                framecalc using hmEnd
        · let tailOld := if data = 0#64 then emp
            else array64 data heap ⋆
              region (data + BitVec.ofNat 64 (heap.length * 8)) (heapCap - heap.length * 8)
          have hld8 : loadVal m i64 (b + 8#64) = some size :=
            loadVal_cell64 (R := MultiHeapInv mh regs live ⋆ cell64 b data ⋆
              cell64 (b + 16#64) size ⋆ array64 (b + 24#64) inl ⋆ tailOld ⋆ R)
              (by dsimp only [tailOld]; framecalc using hm)
          have hld16 : loadVal m i64 (b + 16#64) = some size :=
            loadVal_cell64 (R := MultiHeapInv mh regs live ⋆ cell64 b data ⋆
              cell64 (b + 8#64) size ⋆ array64 (b + 24#64) inl ⋆ tailOld ⋆ R)
              (by dsimp only [tailOld]; framecalc using hm)
          refine FC.Head.head_wp_add rfl rfl ⟨size, hld8, FC.Head.head_wp_add rfl rfl ⟨size, hld16,
            FC.Head.head_wp_cmp_eq rfl rfl ⟨fun _ => ?_, fun hf => by simp at hf⟩⟩⟩
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m1 => v = newCap ∧ m1 = m) ?_ ?_
          rotate_left 1
          · intro J1 hJ1
            by_cases hs0 : size = 0#64
            · subst hs0; sym => fsteps; tactic => exact ⟨by simp [newCap], rfl⟩
            · sym => fsteps; tactic => exact ⟨by simp [newCap, hs0], rfl⟩
          intro _J1 v m1 ⟨hv, hm1⟩
          subst hv; subst hm1
          by_cases hbad : newCap.ult size = true ∨ (0x10000000#64 : BitVec 64).ult newCap = true
          · rcases hbad with hb1 | hb2
            · sym =>
                fsteps
                tactic => left; exact ⟨rfl, rfl, by unfold lkU64BufHdrMem; framecalc using hm⟩
            · by_cases hb1 : newCap.ult size = true
              · sym =>
                  fsteps
                  tactic => left; exact ⟨rfl, rfl, by unfold lkU64BufHdrMem; framecalc using hm⟩
              · have hnb1' : newCap.ult size = false := Bool.eq_false_iff.mpr hb1
                sym =>
                  fsteps
                  tactic => left; exact ⟨rfl, rfl, by unfold lkU64BufHdrMem; framecalc using hm⟩
          · have ⟨hnb1, hnb2⟩ := not_or.mp hbad
            have hnb1' : newCap.ult size = false := Bool.eq_false_iff.mpr hnb1
            have hnb2' : (0x10000000#64 : BitVec 64).ult newCap = false :=
              Bool.eq_false_iff.mpr hnb2
            have hnc_ge : size.toNat ≤ newCap.toNat := by
              unfold BitVec.ult at hnb1; simp at hnb1; omega
            have hnc_le : newCap.toNat ≤ 0x10000000 := by
              unfold BitVec.ult at hnb2; simp at hnb2; omega
            have hsz_lt_nc : size.toNat < newCap.toNat := by
              by_cases hs0 : size = 0#64
              · subst hs0; dsimp only [newCap]; simp
              · have hsp : 0 < size.toNat := by
                  have : size.toNat ≠ 0 := fun hz => hs0 (BitVec.eq_of_toNat_eq hz); omega
                have hmul2 : (size * 2#64).toNat = size.toNat * 2 := by
                  dsimp only [newCap] at hnc_ge hnc_le; simp only [hs0, ↓reduceIte] at hnc_ge hnc_le
                  have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
                  rw [BitVec.toNat_mul, h2] at hnc_ge hnc_le ⊢
                  by_cases hov : size.toNat * 2 < 2 ^ 64
                  · exact Nat.mod_eq_of_lt hov
                  · have : (size.toNat * 2) % 2 ^ 64 < size.toNat := by have := size.isLt; omega
                    omega
                dsimp only [newCap]; simp only [hs0, ↓reduceIte]; omega
            have hbytes : (newCap <<< (3 : Nat)).toNat = newCap.toNat * 8 := by
              rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; refine hMalloc _ _ _ _ ?_
                dsimp only [c0MheapMallocSpec, vals, Arg.val]
                refine ⟨regs, live,
                  cell64 b data ⋆ cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) size ⋆
                  array64 (b + 24#64) inl ⋆ tailOld ⋆ R,
                  by dsimp only [tailOld]; framecalc using hm, fun raw m1 hres => ?_⟩
                rcases hres with ⟨rfl, _, hm1⟩ |
                  ⟨regs1, newAllocCap, hgeom1, hrawNe, _, hrawLe, _, _, _, hrawFit, hrawNone, hm1⟩
                · sym =>
                    fsteps
                    tactic =>
                      left; exact ⟨rfl, rfl, by
                        unfold lkU64BufHdrMem; dsimp only [tailOld] at hm1; framecalc using hm1⟩
                · rw [hbytes] at hrawLe
                  let rawTail := region (raw + BitVec.ofNat 64 (newCap.toNat * 8))
                    (newAllocCap - newCap.toNat * 8)
                  let Fraw0 := MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆
                    cell64 b data ⋆ cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) size ⋆ R
                  let Fraw := Fraw0 ⋆ rawTail
                  obtain ⟨dstXs0, hdstLen, hm1a⟩ := region_to_array64 newCap.toNat raw newAllocCap
                    (Fraw0 ⋆ array64 (b + 24#64) inl ⋆ tailOld) m1 hrawLe (by omega)
                    (sep_cast hm1 (by dsimp only [Fraw0]; ac_rfl))
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (fun _ mC =>
                          ∃ (regsC : List RegionEntry) (liveC : AllocMap) (dsC : List (BitVec 64)),
                            SameRegionsGeom regs regsC ∧ dsC.length = newCap.toNat ∧
                            liveC = (if data = 0#64 then AllocMap.insert live raw newAllocCap
                                     else (AllocMap.insert live raw newAllocCap).erase data) ∧
                            (∀ j, j < size.toNat →
                              dsC[j]? = if data = 0#64 then inl[j]? else heap[j]?) ∧
                            (MultiHeapInv mh regsC liveC ⋆
                             cell64 b data ⋆ cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) size ⋆
                             array64 (b + 24#64) inl ⋆ array64 raw dsC ⋆ rawTail ⋆ R) mC)
                        (fun _ _ mC hC => ?_) (fun JC hJC => ?_)
                      · rcases hC with ⟨regsC, liveC, dsC, hgeomC, hdlenC, hliveC, hprefC, hmC⟩
                        sym =>
                          fsteps
                          tactic =>
                            rename_i m4 hm4
                            exact ⟨regsC, liveC, raw, dsC, newAllocCap, hgeomC, hrawNe, hdlenC,
                              hsz_lt_nc, hrawLe, by omega, hrawNone, hliveC, hprefC,
                              by unfold lkU64BufHdrMem; rw [hdlenC]; dsimp only [rawTail] at hm4
                                 framecalc using hm4⟩
                      · have hldB : loadVal m1 i64 b = some data :=
                          loadVal_cell64 (R := array64 raw dstXs0 ⋆ rawTail ⋆
                            MultiHeapInv mh regs1 (AllocMap.insert live raw newAllocCap) ⋆
                            cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) size ⋆
                            array64 (b + 24#64) inl ⋆ tailOld ⋆ R)
                            (by dsimp only [Fraw0, rawTail] at hm1a ⊢; framecalc using hm1a)
                        refine ⟨data, hldB,
                          FC.Head.head_wp_cmp_ne rfl rfl ⟨fun hne => ?_, fun heq => ?_⟩⟩
                        · have hd0 : data ≠ 0#64 := by simpa using hne
                          dsimp only [tailOld] at hm1a; simp only [hd0, ↓reduceIte] at hm1a
                          have ⟨hhLen, hhLe, hhFit, hhLive⟩ := hdataNe hd0
                          have hrawNeData : raw ≠ data := fun heq => by
                            subst heq; rw [hrawNone] at hhLive; nomatch hhLive
                          let oldTail := region (data + BitVec.ofNat 64 (heap.length * 8))
                            (heapCap - heap.length * 8)
                          refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
                            (fun s => (s.1, ())) (fun s => size.toNat - s.1.toNat)
                            (fun s => s.1.toNat ≤ size.toNat ∧ s.2.length = newCap.toNat ∧
                              ∀ j, j < s.1.toNat → s.2[j]? = heap[j]?)
                            (fun s => array64 data heap ⋆ array64 raw s.2)
                            (Fraw ⋆ array64 (b + 24#64) inl ⋆ oldTail)
                            (fun _L hL => hL (0#64, dstXs0) m1
                              ⟨Nat.zero_le _, hdstLen, fun _ h => by simp at h⟩
                              (by dsimp only [Fraw, Fraw0, rawTail, oldTail] at hm1a ⊢
                                  framecalc using hm1a))
                            fun _L ⟨i, ds⟩ m2 ⟨hile, hdlen, hall⟩ hm2 ih => ?_
                          dsimp only [Blocks.get, Fraw, Fraw0, rawTail, oldTail] at hm2
                          dsimp only [Blocks.get] at hile hdlen hall ⊢
                          by_cases hilt : i.toNat < size.toNat
                          · have hult : i.ult size = true := by unfold BitVec.ult; simp [hilt]
                            have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                rename_i m3 pk hpk_eq hpk_len hm3
                                refine ih (i + 1#64, pk) m3 (by dsimp only; omega)
                                  ⟨by dsimp only; omega, hpk_len.trans hdlen, fun j hj => by
                                    dsimp only at hj ⊢; subst hpk_eq
                                    by_cases hji : j = i.toNat
                                    · subst hji
                                      simp [List.getElem?_set_self (by omega : i.toNat < ds.length),
                                        List.getElem?_eq_getElem (by omega : i.toNat < heap.length)]
                                    · rw [List.getElem?_set_ne (Ne.symm hji)]
                                      exact hall j (by omega)⟩
                                  (by dsimp only [Fraw, Fraw0, rawTail, oldTail]
                                      framecalc using hm3)
                          · have hult : i.ult size = false := by unfold BitVec.ult; simp [hilt]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hm2_reg : (region data heapCap ⋆
                                    (Fraw ⋆ array64 (b + 24#64) inl ⋆ array64 raw ds)) m2 := by
                                  have h1 := array64_to_region data heap
                                    (oldTail ⋆ Fraw ⋆ array64 (b + 24#64) inl ⋆ array64 raw ds)
                                    m2 (by omega)
                                    (by dsimp only [Fraw, Fraw0, rawTail, oldTail]
                                        framecalc using hm2)
                                  have h2 : ((region data (heap.length * 8) ⋆ oldTail) ⋆
                                      (Fraw ⋆ array64 (b + 24#64) inl ⋆ array64 raw ds)) m2 :=
                                    sep_cast h1 (by ac_rfl)
                                  rw [region_merge_off (n := heapCap) rfl (by omega) hhFit] at h2
                                  exact h2
                                apply wp_call_of_spec; refine hFree _ _ _ _ ?_
                                dsimp only [c0MheapFreeSpec, vals, Arg.val]
                                refine ⟨regs1, AllocMap.insert live raw newAllocCap,
                                  cell64 b data ⋆ cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) size ⋆
                                  array64 (b + 24#64) inl ⋆ array64 raw ds ⋆ rawTail ⋆ R, ?_⟩
                                simp only [hd0, ↓reduceIte]
                                refine ⟨heapCap,
                                  by rw [AllocMap.insert_ne _ (Ne.symm hrawNeData)]; exact hhLive,
                                  by dsimp only [Fraw, Fraw0] at hm2_reg; framecalc using hm2_reg,
                                  fun regs2 m3 hgeom2 hm3 => ?_⟩
                                sym =>
                                  fsteps
                                  tactic =>
                                    exact ⟨regs2, (AllocMap.insert live raw newAllocCap).erase data,
                                      ds, sameRegionsGeom_trans hgeom1 hgeom2, hdlen, by simp [hd0],
                                      fun j hj => by simp [hd0, hall j (by omega)],
                                      by framecalc using hm3⟩
                        · have hd0 : data = 0#64 := by simpa using heq
                          subst hd0; dsimp only [tailOld] at hm1a
                          simp only [↓reduceIte, sep_emp] at hm1a
                          have hs8 := hdata0 rfl
                          refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64))
                            (fun s => (s.1, ())) (fun s => size.toNat - s.1.toNat)
                            (fun s => s.1.toNat ≤ size.toNat ∧ s.2.length = newCap.toNat ∧
                              ∀ j, j < s.1.toNat → s.2[j]? = inl[j]?)
                            (fun s => array64 (b + 24#64) inl ⋆ array64 raw s.2) Fraw
                            (fun _L hL => hL (0#64, dstXs0) m1
                              ⟨Nat.zero_le _, hdstLen, fun _ h => by simp at h⟩
                              (by dsimp only [Fraw, Fraw0, rawTail] at hm1a ⊢
                                  framecalc using hm1a))
                            fun _L ⟨i, ds⟩ m2 ⟨hile, hdlen, hall⟩ hm2 ih => ?_
                          dsimp only [Blocks.get, Fraw, Fraw0, rawTail] at hile hdlen hall hm2 ⊢
                          by_cases hilt : i.toNat < size.toNat
                          · have hult : i.ult size = true := by unfold BitVec.ult; simp [hilt]
                            have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat (by omega)
                            sym =>
                              fsteps_nogrp
                              tactic =>
                                rename_i m3 pk hpk_eq hpk_len hm3
                                refine ih (i + 1#64, pk) m3 (by dsimp only; omega)
                                  ⟨by dsimp only; omega, hpk_len.trans hdlen, fun j hj => by
                                    dsimp only at hj ⊢; subst hpk_eq
                                    by_cases hji : j = i.toNat
                                    · subst hji
                                      simp [List.getElem?_set_self (by omega : i.toNat < ds.length),
                                        List.getElem?_eq_getElem (by omega : i.toNat < inl.length)]
                                    · rw [List.getElem?_set_ne (Ne.symm hji)]
                                      exact hall j (by omega)⟩
                                  (by dsimp only [Fraw, Fraw0, rawTail]; framecalc using hm3)
                          · have hult : i.ult size = false := by unfold BitVec.ult; simp [hilt]
                            sym =>
                              fsteps
                              tactic =>
                                exact ⟨regs1, AllocMap.insert live raw newAllocCap, ds, hgeom1,
                                  hdlen, by simp, fun j hj => by simp [hall j (by omega)],
                                  by dsimp only [rawTail]; framecalc using hm2⟩
  · have hlt : size.toNat < cap.toNat := by
      have hne : size.toNat ≠ cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega
    by_cases hd0 : data = 0#64
    · subst hd0; simp only [↓reduceIte, sep_emp] at hm
      have hcap8 := hdata0 rfl
      have hszInl : size.toNat < inl.length := by omega
      have hst := store_array64 (a := b + 24#64) (xs := inl) (i := size.toNat) (v := val) (m := m)
        (R := MultiHeapInv mh regs live ⋆ cell64 b 0#64 ⋆ cell64 (b + 8#64) size ⋆
              cell64 (b + 16#64) cap ⋆ R) hszInl (by framecalc using hm)
      have haddr : b + 24#64 + BitVec.ofNat 64 (8 * size.toNat) = b + 24#64 + size * 8#64 := by
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      rw [haddr] at hst
      sym =>
        fsteps
        ftactic =>
          refine ⟨hst.1, ?_⟩
          have hm1 := hst.2
          sym =>
            fsteps
            tactic =>
              rename_i m2 hm2
              right; refine ⟨rfl, ?_⟩; simp only [hlt, ↓reduceIte, sep_emp]
              unfold lkU64BufHdrMem; framecalc using hm2
    · simp only [hd0, ↓reduceIte] at hm
      have ⟨hhLen, _, _, _⟩ := hdataNe hd0
      have hszH : size.toNat < heap.length := by omega
      sym =>
        fsteps
        tactic =>
          rename_i m1 pk hpk_len hpk_eq hm1
          right; refine ⟨rfl, ?_⟩; simp only [hlt, hd0, ↓reduceIte]
          subst hpk_eq; unfold lkU64BufHdrMem
          simp only [List.length_set] at hm1 ⊢; framecalc using hm1

theorem lk_buf8_init_wp (Γ : Env) :
    ∀ xs m Q X, lkBuf8InitSpec xs m Q X → Func.wp Γ lk_buf8_init.body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X ⟨d0, s0, c0, R, hm, hQ⟩
  unfold lkU64BufHdrMem at hm; dsimp only [Func.wp, lk_buf8_init, lk_buf8_init_body]
  sym => fsteps; tactic => unfold lkU64BufHdrMem; framecalc

theorem lk_buf8_get_wp (Γ : Env) :
    ∀ xs m Q X, lkBuf8GetSpec xs m Q X → Func.wp Γ lk_buf8_get.body xs m Q X := by
  rintro ⟨b, idx, ⟨⟩⟩ m Q X ⟨data, size, cap, inl, heap, R, hinl, hleInl, hleHeap, hm, hQ⟩
  unfold lkU64BufMem lkU64BufHdrMem at hm; dsimp only [Func.wp, lk_buf8_get, lk_buf8_get_body]
  by_cases hlt : idx.toNat < size.toNat
  · have hult : idx.ult size = true := by simp [BitVec.ult, hlt]
    by_cases hd : data = 0#64
    · subst hd; simp only [↓reduceIte, sep_emp] at hm
      have hidx8 : idx.toNat < inl.length := by have := hleInl rfl; omega
      have hget := getD_eq_getElem (d := 0#64) hidx8
      simp only [hlt, ↓reduceIte, hget] at hQ; sym => fsteps
    · simp only [hd, ↓reduceIte] at hm
      have ⟨hszH, _⟩ := hleHeap hd; have hidxH : idx.toNat < heap.length := by omega
      have hget := getD_eq_getElem (d := 0#64) hidxH
      simp only [hlt, hd, ↓reduceIte, hget] at hQ; sym => fsteps
  · have hult : idx.ult size = false := by simp [BitVec.ult, hlt]
    simp only [hlt, ↓reduceIte] at hQ; sym => fsteps

theorem lk_buf8_pop_wp (Γ : Env) :
    ∀ xs m Q X, lkBuf8PopSpec xs m Q X → Func.wp Γ lk_buf8_pop.body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X ⟨data, size, cap, inl, heap, R, hinl, hleInl, hleHeap, hm, hQ⟩
  unfold lkU64BufMem lkU64BufHdrMem at hm; dsimp only [Func.wp, lk_buf8_pop, lk_buf8_pop_body]
  by_cases hs : size = 0#64
  · subst hs; simp only [↓reduceIte] at hQ; sym => fsteps
  · simp only [hs, ↓reduceIte] at hQ
    have hpos : 0 < size.toNat := by
      have : size.toNat ≠ 0 := fun hz => hs (BitVec.eq_of_toNat_eq hz); omega
    have hsub : (size - 1#64).toNat = size.toNat - 1 := bv64_sub_toNat hpos
    by_cases hd : data = 0#64
    · subst hd; simp only [↓reduceIte, sep_emp] at hm
      have hidx8 : size.toNat - 1 < inl.length := by have := hleInl rfl; omega
      have hget := getD_eq_getElem (d := 0#64) hidx8; simp only [↓reduceIte, hget] at hQ
      sym =>
        fsteps
        tactic => unfold lkU64BufMem lkU64BufHdrMem; simp only [↓reduceIte, sep_emp]; framecalc
    · simp only [hd, ↓reduceIte] at hm
      have ⟨hszH, _⟩ := hleHeap hd; have hidxH : size.toNat - 1 < heap.length := by omega
      have hget := getD_eq_getElem (d := 0#64) hidxH; simp only [hd, ↓reduceIte, hget] at hQ
      sym =>
        fsteps
        tactic => unfold lkU64BufMem lkU64BufHdrMem; simp only [hd, ↓reduceIte]; framecalc

theorem lk_buf8_destroy_wp (Γ : Env) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkBuf8DestroySpec xs m Q X → Func.wp Γ lk_buf8_destroy.body xs m Q X := by
  rintro ⟨mh, b, ⟨⟩⟩ m Q X ⟨regs, live, data, size, cap, R, hspec⟩
  dsimp only [Func.wp, lk_buf8_destroy, lk_buf8_destroy_body]
  by_cases hd : data = 0#64
  · subst hd; simp only [↓reduceIte] at hspec; rcases hspec with ⟨hm, hQ⟩
    unfold lkU64BufHdrMem at hm; sym => fsteps; tactic => unfold lkU64BufHdrMem; framecalc
  · simp only [hd, ↓reduceIte] at hspec; rcases hspec with ⟨bufCap, hlive, hm, hQ⟩
    unfold lkU64BufHdrMem at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
        refine ⟨regs, live, cell64 b data ⋆ cell64 (b + 8#64) size ⋆ cell64 (b + 16#64) cap ⋆ R, ?_⟩
        simp only [hd, ↓reduceIte]
        refine ⟨bufCap, hlive, by framecalc using hm, fun regs' m1 hgeom hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m2 hm2; exact hQ regs' m2 hgeom (by unfold lkU64BufHdrMem; framecalc using hm2)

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

private theorem rbNode_off0 : ((0 : BitVec 32).setWidth 64 <<< 3) = 0#64 := by decide
private theorem rbNode_off1 : (8#64 : BitVec 64) + ((1 : BitVec 32).setWidth 64 <<< 3) = 16#64 := by
  decide
private theorem rbNode_off2 : (8#64 : BitVec 64) + ((2 : BitVec 32).setWidth 64 <<< 3) = 24#64 := by
  decide
private theorem rbNode_offK : (8#64 : BitVec 64) + (24 : BitVec 32).setWidth 64 = 32#64 := by
  decide

theorem lk_rb_find_or_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkRbFindOrSpec xs m Q X → Func.wp Γ lk_rb_find_or.body xs m Q X := by
  rintro ⟨t, key, dflt, ⟨⟩⟩ m Q X ⟨H, addrs, tree, R, _hnd, hdom, hreal0, hm, hQ⟩
  dsimp only [Func.wp, lk_rb_find_or, lk_rb_find_or_body]
  refine wp_while_record_pure (ts := [i64]) (α := RbTree × BitVec 64)
    (fun s => (s.2, ())) (fun s => rbTreeSize s.1)
    (fun s => s.1.Realizes H s.2 ∧ s.1.find key = tree.find key)
    (fun _ hL => hL (tree, t) ⟨hreal0, rfl⟩) fun _ ⟨sub, cur⟩ ⟨hreal, hfind⟩ ih => ?_
  dsimp only [Blocks.get]
  cases sub with
  | empty =>
    have hcur : cur = 1#64 := hreal; subst hcur
    rw [hfind.symm] at hQ; sym => fsteps
  | node isRed l ck v r =>
    rcases hreal with ⟨e, lp, rp, scalars, hne0, hsc, hp, _, _, hpay, _, hscEq, hl, hr⟩
    subst hscEq
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hsc
    obtain ⟨Rest, hcells⟩ := rbNode_focus_cells hp ((hdom cur).mp ⟨e, hp⟩) hpay hm
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ ?_
        dsimp only [lkCtorGetU64Spec, vals, Arg.val]
        refine ⟨ck, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
          cell64 (cur + 24#64) v ⋆ Rest,
          by rw [BitVec.add_assoc, rbNode_offK]; framecalc using hcells, ?_⟩
        by_cases heq : key = ck
        · rw [show tree.find key = some v by rw [← hfind]; simp [RbTree.find, heq]] at hQ
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; refine hGet _ _ _ _ ?_
              dsimp only [lkCtorGetSpec, vals, Arg.val]
              refine ⟨v, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
                cell64 (cur + 32#64) ck ⋆ Rest,
                by rw [BitVec.add_assoc, rbNode_off2]; framecalc using hcells, by sym => fsteps⟩
        · by_cases hlt : key < ck
          · have hult : key.ult ck = true := by simp [BitVec.ult, BitVec.lt_def.mp hlt]
            have hfl : l.find key = tree.find key := by rw [← hfind]; simp [RbTree.find, heq, hlt]
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; refine hGet _ _ _ _ ?_
                dsimp only [lkCtorGetSpec, vals, Arg.val]
                refine ⟨lp, cell64 (cur + 16#64) rp ⋆ cell64 (cur + 24#64) v ⋆
                  cell64 (cur + 32#64) ck ⋆ Rest,
                  by rw [rbNode_off0, BitVec.add_zero]; framecalc using hcells, ?_⟩
                sym => fsteps; tactic => exact ih (l, lp) (by dsimp [rbTreeSize]; omega) ⟨hl, hfl⟩
          · have hult : key.ult ck = false := by
              have hge : ¬ key.toNat < ck.toNat := fun h => hlt (BitVec.lt_def.mpr h)
              simp [BitVec.ult, hge]
            have hfr : r.find key = tree.find key := by rw [← hfind]; simp [RbTree.find, heq, hlt]
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; refine hGet _ _ _ _ ?_
                dsimp only [lkCtorGetSpec, vals, Arg.val]
                refine ⟨rp, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 24#64) v ⋆
                  cell64 (cur + 32#64) ck ⋆ Rest,
                  by rw [BitVec.add_assoc, rbNode_off1]; framecalc using hcells, ?_⟩
                sym => fsteps; tactic => exact ih (r, rp) (by dsimp [rbTreeSize]; omega) ⟨hr, hfr⟩

theorem lk_rb_contains_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkRbContainsSpec xs m Q X → Func.wp Γ lk_rb_contains.body xs m Q X := by
  rintro ⟨t, key, ⟨⟩⟩ m Q X ⟨H, addrs, tree, R, _hnd, hdom, hreal0, hm, hQ⟩
  dsimp only [Func.wp, lk_rb_contains, lk_rb_contains_body]
  refine wp_while_record_pure (ts := [i64]) (α := RbTree × BitVec 64)
    (fun s => (s.2, ())) (fun s => rbTreeSize s.1)
    (fun s => s.1.Realizes H s.2 ∧ s.1.find key = tree.find key)
    (fun _ hL => hL (tree, t) ⟨hreal0, rfl⟩) fun _ ⟨sub, cur⟩ ⟨hreal, hfind⟩ ih => ?_
  dsimp only [Blocks.get]
  cases sub with
  | empty =>
    have hcur : cur = 1#64 := hreal; subst hcur
    rw [hfind.symm] at hQ; sym => fsteps
  | node isRed l ck v r =>
    rcases hreal with ⟨e, lp, rp, scalars, hne0, hsc, hp, _, _, hpay, _, hscEq, hl, hr⟩
    subst hscEq
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hsc
    obtain ⟨Rest, hcells⟩ := rbNode_focus_cells hp ((hdom cur).mp ⟨e, hp⟩) hpay hm
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ ?_
        dsimp only [lkCtorGetU64Spec, vals, Arg.val]
        refine ⟨ck, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
          cell64 (cur + 24#64) v ⋆ Rest,
          by rw [BitVec.add_assoc, rbNode_offK]; framecalc using hcells, ?_⟩
        by_cases heq : key = ck
        · rw [show tree.find key = some v by rw [← hfind]; simp [RbTree.find, heq]] at hQ
          sym => fsteps
        · by_cases hlt : key < ck
          · have hult : key.ult ck = true := by simp [BitVec.ult, BitVec.lt_def.mp hlt]
            have hfl : l.find key = tree.find key := by rw [← hfind]; simp [RbTree.find, heq, hlt]
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; refine hGet _ _ _ _ ?_
                dsimp only [lkCtorGetSpec, vals, Arg.val]
                refine ⟨lp, cell64 (cur + 16#64) rp ⋆ cell64 (cur + 24#64) v ⋆
                  cell64 (cur + 32#64) ck ⋆ Rest,
                  by rw [rbNode_off0, BitVec.add_zero]; framecalc using hcells, ?_⟩
                sym => fsteps; tactic => exact ih (l, lp) (by dsimp [rbTreeSize]; omega) ⟨hl, hfl⟩
          · have hult : key.ult ck = false := by
              have hge : ¬ key.toNat < ck.toNat := fun h => hlt (BitVec.lt_def.mpr h)
              simp [BitVec.ult, hge]
            have hfr : r.find key = tree.find key := by rw [← hfind]; simp [RbTree.find, heq, hlt]
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; refine hGet _ _ _ _ ?_
                dsimp only [lkCtorGetSpec, vals, Arg.val]
                refine ⟨rp, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 24#64) v ⋆
                  cell64 (cur + 32#64) ck ⋆ Rest,
                  by rw [BitVec.add_assoc, rbNode_off1]; framecalc using hcells, ?_⟩
                sym => fsteps; tactic => exact ih (r, rp) (by dsimp [rbTreeSize]; omega) ⟨hr, hfr⟩

theorem lk_rb_find_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkRbFindSpec xs m Q X → Func.wp Γ lk_rb_find.body xs m Q X := by
  rintro ⟨t, key, outVal, ⟨⟩⟩ m Q X ⟨H, addrs, tree, oldOut, R, _hnd, hdom, hreal0, hbranch⟩
  dsimp only [Func.wp, lk_rb_find, lk_rb_find_body]
  refine wp_while_record_pure (ts := [i64]) (α := RbTree × BitVec 64)
    (fun s => (s.2, ())) (fun s => rbTreeSize s.1)
    (fun s => s.1.Realizes H s.2 ∧ s.1.find key = tree.find key)
    (fun _ hL => hL (tree, t) ⟨hreal0, rfl⟩) fun _ ⟨sub, cur⟩ ⟨hreal, hfind⟩ ih => ?_
  dsimp only [Blocks.get]
  cases sub with
  | empty =>
    have hcur : cur = 1#64 := hreal; subst hcur
    have hnone : tree.find key = none := hfind.symm
    by_cases hout : outVal = 0#64
    · simp only [hout, ↓reduceIte, hnone] at hbranch; have hQ := hbranch.2; sym => fsteps
    · simp only [hout, ↓reduceIte, hnone] at hbranch
      have hQ := hbranch.2 m hbranch.1; sym => fsteps
  | node isRed l ck v r =>
    rcases hreal with ⟨e, lp, rp, scalars, hne0, hsc, hp, _, _, hpay, _, hscEq, hl, hr⟩
    subst hscEq
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hsc
    have hmH : (lkHeapObjsMem H addrs ⋆
        (if outVal = 0#64 then R else cell64 outVal oldOut ⋆ R)) m := by
      by_cases hout : outVal = 0#64
      · simp only [hout, ↓reduceIte] at hbranch ⊢; exact hbranch.1
      · simp only [hout, ↓reduceIte] at hbranch ⊢; have h1 := hbranch.1; framecalc using h1
    obtain ⟨Rest, hcells⟩ := rbNode_focus_cells hp ((hdom cur).mp ⟨e, hp⟩) hpay hmH
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; refine hGetU64 _ _ _ _ ?_
        dsimp only [lkCtorGetU64Spec, vals, Arg.val]
        refine ⟨ck, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
          cell64 (cur + 24#64) v ⋆ Rest,
          by rw [BitVec.add_assoc, rbNode_offK]; framecalc using hcells, ?_⟩
        by_cases heq : key = ck
        · have hsome : tree.find key = some v := by rw [← hfind]; simp [RbTree.find, heq]
          by_cases hout : outVal = 0#64
          · simp only [hout, ↓reduceIte, hsome] at hbranch; have hQ := hbranch.2; sym => fsteps
          · simp only [hout, ↓reduceIte, hsome] at hbranch; rcases hbranch with ⟨hmOut, hQ⟩
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; refine hGet _ _ _ _ ?_
                dsimp only [lkCtorGetSpec, vals, Arg.val]
                refine ⟨v, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 16#64) rp ⋆
                  cell64 (cur + 32#64) ck ⋆ Rest,
                  by rw [BitVec.add_assoc, rbNode_off2]; framecalc using hcells, ?_⟩
                sym => fsteps; tactic => dsimp only [Option.getD]; framecalc
        · by_cases hlt : key < ck
          · have hult : key.ult ck = true := by simp [BitVec.ult, BitVec.lt_def.mp hlt]
            have hfl : l.find key = tree.find key := by rw [← hfind]; simp [RbTree.find, heq, hlt]
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; refine hGet _ _ _ _ ?_
                dsimp only [lkCtorGetSpec, vals, Arg.val]
                refine ⟨lp, cell64 (cur + 16#64) rp ⋆ cell64 (cur + 24#64) v ⋆
                  cell64 (cur + 32#64) ck ⋆ Rest,
                  by rw [rbNode_off0, BitVec.add_zero]; framecalc using hcells, ?_⟩
                sym => fsteps; tactic => exact ih (l, lp) (by dsimp [rbTreeSize]; omega) ⟨hl, hfl⟩
          · have hult : key.ult ck = false := by
              have hge : ¬ key.toNat < ck.toNat := fun h => hlt (BitVec.lt_def.mpr h)
              simp [BitVec.ult, hge]
            have hfr : r.find key = tree.find key := by rw [← hfind]; simp [RbTree.find, heq, hlt]
            sym =>
              fsteps
              ftactic =>
                apply wp_call_of_spec; refine hGet _ _ _ _ ?_
                dsimp only [lkCtorGetSpec, vals, Arg.val]
                refine ⟨rp, cell64 (cur + 8#64) lp ⋆ cell64 (cur + 24#64) v ⋆
                  cell64 (cur + 32#64) ck ⋆ Rest,
                  by rw [BitVec.add_assoc, rbNode_off1]; framecalc using hcells, ?_⟩
                sym => fsteps; tactic => exact ih (r, rp) (by dsimp [rbTreeSize]; omega) ⟨hr, hfr⟩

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
  · subst he; simp only [↓reduceIte] at hspec; rcases hspec with ⟨hm, hQ⟩
    unfold lkHmapHdrMem at hm; sym => fsteps; tactic => unfold lkHmapHdrMem; framecalc
  · simp only [he, ↓reduceIte] at hspec; rcases hspec with ⟨eCap, hlive, hm, hQ⟩
    unfold lkHmapHdrMem at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
        refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
          cell64 (p + 16#64) len ⋆ cell64 (p + 24#64) tombs ⋆ R, ?_⟩
        simp only [he, ↓reduceIte]
        refine ⟨eCap, hlive, by framecalc using hm, fun regs' m1 hgeom hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m2 hm2; exact hQ regs' m2 hgeom (by unfold lkHmapHdrMem; framecalc using hm2)

theorem lk_pset_init_wp (Γ : Env) :
    ∀ xs m Q X, lkPsetInitSpec xs m Q X → Func.wp Γ lk_pset_init.body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨e0, c0, l0, R, hm, hQ⟩
  unfold lkPsetHdrMem at hm; dsimp only [Func.wp, lk_pset_init, lk_pset_init_body]
  sym => fsteps; tactic => unfold lkPsetHdrMem; framecalc

theorem lk_pset_destroy_wp (Γ : Env) (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkPsetDestroySpec xs m Q X → Func.wp Γ lk_pset_destroy.body xs m Q X := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q X ⟨regs, live, entries, cap, len, R, hspec⟩
  dsimp only [Func.wp, lk_pset_destroy, lk_pset_destroy_body]
  by_cases he : entries = 0#64
  · subst he; simp only [↓reduceIte] at hspec; rcases hspec with ⟨hm, hQ⟩
    unfold lkPsetHdrMem at hm; sym => fsteps; tactic => unfold lkPsetHdrMem; framecalc
  · simp only [he, ↓reduceIte] at hspec; rcases hspec with ⟨eCap, hlive, hm, hQ⟩
    unfold lkPsetHdrMem at hm
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; refine hFree _ _ _ _ ?_; dsimp only [c0MheapFreeSpec, vals, Arg.val]
        refine ⟨regs, live, cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
          cell64 (p + 16#64) len ⋆ R, ?_⟩
        simp only [he, ↓reduceIte]
        refine ⟨eCap, hlive, by framecalc using hm, fun regs' m1 hgeom hm1 => ?_⟩
        sym => fsteps; tactic =>
          rename_i m2 hm2; exact hQ regs' m2 hgeom (by unfold lkPsetHdrMem; framecalc using hm2)

theorem lk_rcache16_init_wp (Γ : Env) :
    ∀ xs m Q X, lkRcache16InitSpec xs m Q X → Func.wp Γ lk_rcache16_init.body xs m Q X := by
  rintro ⟨c, ⟨⟩⟩ m Q X ⟨ks, vs, R, hks, hvs, hm, hQ⟩
  dsimp only [Func.wp, lk_rcache16_init, lk_rcache16_init_body]
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List (BitVec 64) × List (BitVec 64))
    (fun s => (s.1, ())) (fun s => 16 - s.1.toNat)
    (fun s => s.1.toNat ≤ 16 ∧ s.2.1.length = 16 ∧ s.2.2.length = 16 ∧
      ∀ j, j < s.1.toNat → s.2.1[j]? = some 0#64 ∧ s.2.2[j]? = some 1#64)
    (fun s => array64 c s.2.1 ⋆ array64 (c + 128#64) s.2.2) R
    (fun _ hL => hL (0#64, ks, vs) m
      ⟨Nat.zero_le _, hks, hvs, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩ (by framecalc using hm))
    fun _ ⟨i, ks', vs'⟩ m1 ⟨hi_le, hkl, hvl, hall⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hi_le hkl hvl hall hm1 ⊢
  by_cases hilt : i.toNat < 16
  · have hult : i.ult 16#64 = true := by simp [BitVec.ult, hilt]
    have hi1 := bv64_add1_of_lt16 i hilt
    sym =>
      fsteps_nogrp
      tactic =>
        rename_i m2 pk hpk_eq hpk_len hm2
        dsimp only [wp, vals, Arg.val]
        have hst := store_array64 (a := c + 128#64) (xs := vs') (i := i.toNat) (v := 1#64)
          (m := m2) (hi := by omega) (R := array64 c pk ⋆ R) (by framecalc using hm2)
        have haddr : c + 128#64 + BitVec.ofNat 64 (8 * i.toNat) = c + 128 + i * 8 := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
        rw [haddr] at hst; refine ⟨hst.1, ?_⟩
        dsimp only [Op.wp, OpCode.wp, vals, Arg.val]; have hst2 := hst.2
        refine ih (i + 1#64, ks'.set i.toNat 0#64, vs'.set i.toNat 1#64) _ (by dsimp only; omega)
          ⟨by dsimp only; omega, by simp [hkl], by simp [hvl], fun j hj => by
            dsimp only at hj ⊢; by_cases hji : j = i.toNat
            · subst hji; simp [hkl, hvl, hilt]
            · have ⟨hkj, hvj⟩ := hall j (by omega)
              simp [List.getElem?_set_ne (Ne.symm hji), hkj, hvj]⟩
          (by subst hpk_eq; framecalc using hst2)
  · have hult : i.ult 16#64 = false := by simp [BitVec.ult, hilt]
    have hksEq := list_eq_replicate_of_all hkl (fun j hj => (hall j (by omega)).1)
    have hvsEq := list_eq_replicate_of_all hvl (fun j hj => (hall j (by omega)).2)
    sym => fsteps_nogrp; tactic => rw [← hksEq, ← hvsEq]; exact hm1

theorem lk_rcache16_lookup_wp (Γ : Env)
    (hSlot : Γ.Has "lk_rcache16_slot" lkRcache16SlotSpec) :
    ∀ xs m Q X, lkRcache16LookupSpec xs m Q X → Func.wp Γ lk_rcache16_lookup.body xs m Q X := by
  rintro ⟨c, key, ⟨⟩⟩ m Q X ⟨ks, vs, R, hks, hvs, hm, hQ⟩
  dsimp only [Func.wp, lk_rcache16_lookup, lk_rcache16_lookup_body]
  by_cases hk0 : key = 0#64
  · subst hk0; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hQ; sym => fsteps
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; refine hSlot _ _ _ _ ?_
        dsimp only [lkRcache16SlotSpec, vals, Arg.val]
        have hlt := lkRcache16Slot_lt key
        have hkB : (lkRcache16Slot key).toNat < ks.length := by omega
        have hvB : (lkRcache16Slot key).toNat < vs.length := by omega
        have hgetK := getD_eq_getElem (d := 0#64) hkB
        have hgetV := getD_eq_getElem (d := 0#64) hvB
        by_cases hhit : ks[(lkRcache16Slot key).toNat]'hkB = key
        · simp only [hk0, not_false_eq_true, hgetK, hhit, and_self, ↓reduceIte, hgetV] at hQ
          sym => fsteps
        · simp only [hk0, not_false_eq_true, hgetK, hhit, and_false, ↓reduceIte] at hQ
          sym => fsteps

@[expose] def lkHashPair (a b : BitVec 64) : BitVec 64 :=
  lkHashU64 (a ^^^ (lkHashU64 b + 0x9e3779b97f4a7c15#64))

@[expose] def lkHashPairSpec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ => Q (lkHashPair a b, ()) m

theorem lk_hash_pair_wp (Γ : Env) (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec) :
    ∀ xs m Q X, lkHashPairSpec xs m Q X → Func.wp Γ lk_hash_pair.body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, lk_hash_pair, lk_hash_pair_body]
  unfold lkHashPairSpec lkHashPair at hQ
  sym =>
    fsteps
    ftactic =>
      apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
          sym => fsteps; tactic => exact hQ

/-- 24-byte triple slot memory (`LkHashEntry` / `LkPtrPairEntry`). -/
@[expose] def lkSlot24Cell (p : BitVec 64) (e : BitVec 64 × BitVec 64 × BitVec 64) :
    Mem 64 → Prop :=
  cell64 p e.1 ⋆ cell64 (p + 8#64) e.2.1 ⋆ cell64 (p + 16#64) e.2.2

@[expose] def lkSlot24Array (base : BitVec 64) :
    List (BitVec 64 × BitVec 64 × BitVec 64) → Mem 64 → Prop
  | [] => emp
  | e :: es => lkSlot24Cell base e ⋆ lkSlot24Array (base + 24#64) es

theorem lkSlot24Array_focus :
    ∀ (base : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
      (i : Nat) (hi : i < es.length) (m : Mem 64),
      lkSlot24Array base es m →
      ∃ R' : Mem 64 → Prop,
        (lkSlot24Cell (base + BitVec.ofNat 64 (i * 24)) (es[i]'hi) ⋆ R') m ∧
        ∀ e' m', (lkSlot24Cell (base + BitVec.ofNat 64 (i * 24)) e' ⋆ R') m' →
          lkSlot24Array base (es.set i e') m'
  | base, e :: rest, 0, _, m, hm =>
      ⟨lkSlot24Array (base + 24#64) rest,
        by simp only [Nat.zero_mul, BitVec.add_zero]; exact hm,
        fun e' m' hm' => by simp only [Nat.zero_mul, BitVec.add_zero] at hm'; exact hm'⟩
  | base, e :: rest, i + 1, hi, m, hm => by
      have hi' : i < rest.length := by simp at hi; omega
      obtain ⟨m1, m2, hmu, hd, hm1, hm2⟩ := sep_iff.mp hm
      obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus (base + 24#64) rest i hi' m2 hm2
      have haddr : base + 24#64 + BitVec.ofNat 64 (i * 24) =
          base + BitVec.ofNat 64 ((i + 1) * 24) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [Nat.add_mul, Nat.add_comm]
      rw [haddr] at hslot hClose
      refine ⟨lkSlot24Cell base e ⋆ R',
        sep_cast (sep_iff.mpr ⟨m1, m2, hmu, hd, hm1, hslot⟩) (by ac_rfl),
        fun e' m' hm' => ?_⟩
      obtain ⟨m1', m2', hmu', hd', hm1', hm2'⟩ :=
        sep_iff.mp (sep_cast hm' (by ac_rfl) :
          (lkSlot24Cell base e ⋆ (lkSlot24Cell (base + BitVec.ofNat 64 ((i + 1) * 24)) e' ⋆ R')) m')
      exact sep_iff.mpr ⟨m1', m2', hmu', hd', hm1', hClose e' m2' hm2'⟩

theorem lkSlot24Array_focus_frame {base : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {i : Nat} (hi : i < es.length)
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (lkSlot24Array base es ⋆ F) m) :
    ∃ R' : Mem 64 → Prop,
      (lkSlot24Cell (base + BitVec.ofNat 64 (i * 24)) (es[i]'hi) ⋆ R' ⋆ F) m ∧
      ∀ (F' : Mem 64 → Prop) e' m',
        (lkSlot24Cell (base + BitVec.ofNat 64 (i * 24)) e' ⋆ R' ⋆ F') m' →
        (lkSlot24Array base (es.set i e') ⋆ F') m' := by
  obtain ⟨mS, mF, hmu, hd, hmS, hmF⟩ := sep_iff.mp hm
  obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus base es i hi mS hmS
  refine ⟨R', sep_iff.mpr ⟨mS, mF, hmu, hd, hslot, hmF⟩, fun F' e' m' hm' => ?_⟩
  exact sep_mono (fun mS' hmS' => hClose e' mS' hmS') hm'

theorem bv64_and_sub1_lt (x cap : BitVec 64) (hne : cap ≠ 0#64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := by
    have : cap.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h); omega
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := bv64_sub_toNat hpos
  rw [BitVec.toNat_and, hsub]
  have hle : x.toNat &&& (cap.toNat - 1) ≤ cap.toNat - 1 := Nat.and_le_right
  omega

theorem bv64_mul24_eq (idx : BitVec 64) (h : idx.toNat < 2 ^ 59) :
    BitVec.ofNat 64 (idx.toNat * 24) = idx * 24#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl,
    Nat.mod_eq_of_lt (by omega)]

/-- Pure linear-probing lookup model matching `lk_hmap_find`, `lk_hmap_get_or`, and
`lk_hmap_erase` (with tombstone skip `state = 2` and stop-on-empty `state = 0`). -/
@[expose] def lkHmapProbeAux (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (mask key idx : BitVec 64) : Nat → Option (BitVec 64 × BitVec 64)
  | 0 => none
  | rem + 1 =>
    let e := es.getD idx.toNat (0#64, 0#64, 0#64)
    if e.2.2 = 0#64 then none
    else if e.2.2 = 1#64 ∧ e.1 = key then some (idx, e.2.1)
    else lkHmapProbeAux es mask key ((idx + 1#64) &&& mask) rem

@[expose] def lkHmapLookup (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (cap key : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if cap = 0#64 then none
  else lkHmapProbeAux es (cap - 1#64) key (lkHashU64 key &&& (cap - 1#64)) cap.toNat

@[expose] def lkHmapFindSpec : Spec [i64, i64, i64] [i32] :=
  fun (p, key, outVal, ()) m Q _ =>
    ∃ (entries cap len tombs oldOut : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (R : Mem 64 → Prop),
      let res := if cap = 0#64 ∨ entries = 0#64 then none else lkHmapLookup es cap key
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59) ∧
      let tabMem := if cap = 0#64 ∨ entries = 0#64 then emp else lkSlot24Array entries es
      (if outVal = 0#64 then
        (lkHmapHdrMem p entries cap len tombs ⋆ tabMem ⋆ R) m ∧
        Q (if res.isSome then 1#32 else 0#32, ()) m
       else
        (lkHmapHdrMem p entries cap len tombs ⋆ tabMem ⋆ cell64 outVal oldOut ⋆ R) m ∧
        ∀ m', (lkHmapHdrMem p entries cap len tombs ⋆ tabMem ⋆
          cell64 outVal ((res.map Prod.snd).getD oldOut) ⋆ R) m' →
          Q (if res.isSome then 1#32 else 0#32, ()) m')

@[expose] def lkHmapGetOrSpec : Spec [i64, i64, i64] [i64] :=
  fun (p, key, dflt, ()) m Q _ =>
    ∃ (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (R : Mem 64 → Prop),
      let res := if cap = 0#64 ∨ entries = 0#64 then none else lkHmapLookup es cap key
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59) ∧
      (lkHmapHdrMem p entries cap len tombs ⋆
        (if cap = 0#64 ∨ entries = 0#64 then emp else lkSlot24Array entries es) ⋆ R) m ∧
      Q ((res.map Prod.snd).getD dflt, ()) m

@[expose] def lkHmapEraseSpec : Spec [i64, i64] [i32] :=
  fun (p, key, ()) m Q _ =>
    ∃ (entries cap len tombs : BitVec 64)
      (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (R : Mem 64 → Prop),
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59) ∧
      let tabMem := if cap = 0#64 ∨ entries = 0#64 then emp else lkSlot24Array entries es
      (lkHmapHdrMem p entries cap len tombs ⋆ tabMem ⋆ R) m ∧
      match (if cap = 0#64 ∨ entries = 0#64 then none else lkHmapLookup es cap key) with
      | none => Q (0#32, ()) m
      | some (slotIdx, _) =>
        ∀ m', (lkHmapHdrMem p entries cap (len - 1#64) (tombs + 1#64) ⋆
          lkSlot24Array entries (es.set slotIdx.toNat (0#64, 0#64, 2#64)) ⋆ R) m' →
          Q (1#32, ()) m'

theorem lk_hmap_find_wp (Γ : Env) (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec) :
    ∀ xs m Q X, lkHmapFindSpec xs m Q X → Func.wp Γ lk_hmap_find.body xs m Q X := by
  rintro ⟨p, key, outVal, ⟨⟩⟩ m Q X ⟨entries, cap, len, tombs, oldOut, es, R, hlen, hbr⟩
  dsimp only [Func.wp, lk_hmap_find, lk_hmap_find_body]
  have hm0 : (lkHmapHdrMem p entries cap len tombs ⋆
      (if cap = 0#64 ∨ entries = 0#64 then emp else lkSlot24Array entries es) ⋆
      (if outVal = 0#64 then R else cell64 outVal oldOut ⋆ R)) m := by
    by_cases hout : outVal = 0#64
    · simp only [hout, ↓reduceIte] at hbr ⊢; exact hbr.1
    · simp only [hout, ↓reduceIte] at hbr ⊢; have h1 := hbr.1; framecalc using h1
  unfold lkHmapHdrMem at hm0
  by_cases hc0 : cap = 0#64
  · subst hc0; by_cases hout : outVal = 0#64
    · simp only [hout, true_or, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hbr
      have hQ := hbr.2; sym => fsteps
    · simp only [hout, true_or, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
        Option.map_none, Option.getD_none] at hbr
      have hQ := hbr.2 m hbr.1; sym => fsteps
  · by_cases he0 : entries = 0#64
    · subst he0; by_cases hout : outVal = 0#64
      · simp only [hout, or_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hbr
        have hQ := hbr.2; sym => fsteps
      · simp only [hout, or_true, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
          Option.map_none, Option.getD_none] at hbr
        have hQ := hbr.2 m hbr.1; sym => fsteps
    · have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
      simp only [hne, ↓reduceIte] at hm0
      have ⟨hesLen, hcapLt⟩ := hlen hc0 he0
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
                (fun s => s.2.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
                  lkHmapProbeAux es (cap - 1#64) key s.1 (cap.toNat - s.2.toNat) =
                    lkHmapLookup es cap key)
                (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
                  ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simp [lkHmapLookup, hc0]⟩)
                fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
              dsimp only [Blocks.get] at hsle hilt hpr ⊢
              by_cases hslt : step.toNat < cap.toNat
              · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
                have hidxB : idx.toNat < es.length := by omega
                obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame (m := m) hidxB
                  (F := cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
                    cell64 (p + 24#64) tombs ⋆
                    (if outVal = 0#64 then R else cell64 outVal oldOut ⋆ R))
                  (by framecalc using hm0)
                rw [bv64_mul24_eq idx (by omega)] at hslot; unfold lkSlot24Cell at hslot
                have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
                rw [hrem] at hpr; unfold lkHmapProbeAux at hpr
                rw [getD_eq_getElem hidxB] at hpr
                by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
                · simp only [hst0, ↓reduceIte] at hpr
                  by_cases hout : outVal = 0#64
                  · simp only [hout, hne, ↓reduceIte, ← hpr, Option.isSome_none,
                      Bool.false_eq_true] at hbr
                    have hQ := hbr.2; sym => fsteps
                  · simp only [hout, hne, ↓reduceIte, ← hpr, Option.isSome_none,
                      Bool.false_eq_true, Option.map_none, Option.getD_none] at hbr
                    have hQ := hbr.2 m hbr.1; sym => fsteps
                · simp only [hst0, ↓reduceIte] at hpr
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (fun _ mJ => mJ = m ∧
                          lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
                            (cap.toNat - (step.toNat + 1)) = lkHmapLookup es cap key)
                        (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J hJ => ?_)
                      · subst hmJ
                        have hs1 := bv64_add1_toNat (a := step) (by omega)
                        sym =>
                          fsteps
                          tactic =>
                            exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64)
                              (by dsimp only; omega)
                              ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0,
                                by simpa [hs1] using hpr'⟩
                      · by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
                        · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
                          · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr
                            by_cases hout : outVal = 0#64
                            · simp only [hout, hne, ↓reduceIte, ← hpr, Option.isSome_some] at hbr
                              have hQ := hbr.2; sym => fsteps
                            · simp only [hout, hne, ↓reduceIte, ← hpr, Option.isSome_some,
                                Option.map_some, Option.getD_some] at hbr
                              rcases hbr with ⟨hmOut, hQ⟩
                              sym => fsteps; tactic => framecalc
                          · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
                            sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                        · simp only [hst1, false_and, ↓reduceIte] at hpr
                          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
              · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
                have hzero : cap.toNat - step.toNat = 0 := by omega
                rw [hzero] at hpr; unfold lkHmapProbeAux at hpr
                by_cases hout : outVal = 0#64
                · simp only [hout, hne, ↓reduceIte, ← hpr, Option.isSome_none,
                    Bool.false_eq_true] at hbr
                  have hQ := hbr.2; sym => fsteps
                · simp only [hout, hne, ↓reduceIte, ← hpr, Option.isSome_none,
                    Bool.false_eq_true, Option.map_none, Option.getD_none] at hbr
                  have hQ := hbr.2 m hbr.1; sym => fsteps

theorem lk_hmap_get_or_wp (Γ : Env) (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec) :
    ∀ xs m Q X, lkHmapGetOrSpec xs m Q X → Func.wp Γ lk_hmap_get_or.body xs m Q X := by
  rintro ⟨p, key, dflt, ⟨⟩⟩ m Q X ⟨entries, cap, len, tombs, es, R, hlen, hm, hQ⟩
  dsimp only [Func.wp, lk_hmap_get_or, lk_hmap_get_or_body]
  unfold lkHmapHdrMem at hm
  by_cases hc0 : cap = 0#64
  · subst hc0; simp only [true_or, ↓reduceIte, Option.map_none, Option.getD_none] at hQ
    sym => fsteps
  · by_cases he0 : entries = 0#64
    · subst he0; simp only [or_true, ↓reduceIte, Option.map_none, Option.getD_none] at hQ
      sym => fsteps
    · have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
      simp only [hne, ↓reduceIte] at hm hQ
      have ⟨hesLen, hcapLt⟩ := hlen hc0 he0
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
                (fun s => s.2.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
                  lkHmapProbeAux es (cap - 1#64) key s.1 (cap.toNat - s.2.toNat) =
                    lkHmapLookup es cap key)
                (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
                  ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simp [lkHmapLookup, hc0]⟩)
                fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
              dsimp only [Blocks.get] at hsle hilt hpr ⊢
              by_cases hslt : step.toNat < cap.toNat
              · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
                have hidxB : idx.toNat < es.length := by omega
                obtain ⟨R', hslot, _⟩ := lkSlot24Array_focus_frame (m := m) hidxB
                  (F := cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
                    cell64 (p + 24#64) tombs ⋆ R) (by framecalc using hm)
                rw [bv64_mul24_eq idx (by omega)] at hslot; unfold lkSlot24Cell at hslot
                have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
                rw [hrem] at hpr; unfold lkHmapProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
                by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
                · simp only [hst0, ↓reduceIte] at hpr
                  rw [← hpr] at hQ; simp only [Option.map_none, Option.getD_none] at hQ
                  sym => fsteps
                · simp only [hst0, ↓reduceIte] at hpr
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (fun _ mJ => mJ = m ∧
                          lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
                            (cap.toNat - (step.toNat + 1)) = lkHmapLookup es cap key)
                        (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J hJ => ?_)
                      · subst hmJ
                        have hs1 := bv64_add1_toNat (a := step) (by omega)
                        sym =>
                          fsteps
                          tactic =>
                            exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64)
                              (by dsimp only; omega)
                              ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0,
                                by simpa [hs1] using hpr'⟩
                      · by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
                        · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
                          · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr
                            rw [← hpr] at hQ; simp only [Option.map_some, Option.getD_some] at hQ
                            sym => fsteps
                          · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
                            sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                        · simp only [hst1, false_and, ↓reduceIte] at hpr
                          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
              · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
                have hzero : cap.toNat - step.toNat = 0 := by omega
                rw [hzero] at hpr; unfold lkHmapProbeAux at hpr
                rw [← hpr] at hQ; simp only [Option.map_none, Option.getD_none] at hQ
                sym => fsteps

theorem lk_hmap_erase_wp (Γ : Env) (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec) :
    ∀ xs m Q X, lkHmapEraseSpec xs m Q X → Func.wp Γ lk_hmap_erase.body xs m Q X := by
  rintro ⟨p, key, ⟨⟩⟩ m Q X ⟨entries, cap, len, tombs, es, R, hlen, hm, hQ⟩
  dsimp only [Func.wp, lk_hmap_erase, lk_hmap_erase_body]
  unfold lkHmapHdrMem at hm
  by_cases hc0 : cap = 0#64
  · subst hc0; simp only [true_or, ↓reduceIte] at hQ; sym => fsteps
  · by_cases he0 : entries = 0#64
    · subst he0; simp only [or_true, ↓reduceIte] at hQ; sym => fsteps
    · have hne : ¬ (cap = 0#64 ∨ entries = 0#64) := fun h => h.elim hc0 he0
      simp only [hne, ↓reduceIte] at hm hQ
      have ⟨hesLen, hcapLt⟩ := hlen hc0 he0
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; refine hHash _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
                (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
                (fun s => s.2.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
                  lkHmapProbeAux es (cap - 1#64) key s.1 (cap.toNat - s.2.toNat) =
                    lkHmapLookup es cap key)
                (fun _ hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64)
                  ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc0, by simp [lkHmapLookup, hc0]⟩)
                fun _ ⟨idx, step⟩ ⟨hsle, hilt, hpr⟩ ih => ?_
              dsimp only [Blocks.get] at hsle hilt hpr ⊢
              by_cases hslt : step.toNat < cap.toNat
              · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
                have hidxB : idx.toNat < es.length := by omega
                obtain ⟨R', hslot, hClose⟩ := lkSlot24Array_focus_frame (m := m) hidxB
                  (F := cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
                    cell64 (p + 24#64) tombs ⋆ R) (by framecalc using hm)
                rw [bv64_mul24_eq idx (by omega)] at hslot hClose
                unfold lkSlot24Cell at hslot
                have hrem : cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 := by omega
                rw [hrem] at hpr; unfold lkHmapProbeAux at hpr; rw [getD_eq_getElem hidxB] at hpr
                by_cases hst0 : (es[idx.toNat]'hidxB).2.2 = 0#64
                · simp only [hst0, ↓reduceIte] at hpr; rw [← hpr] at hQ; dsimp only at hQ
                  sym => fsteps
                · simp only [hst0, ↓reduceIte] at hpr
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_group
                        (fun _ mJ => mJ = m ∧
                          lkHmapProbeAux es (cap - 1#64) key ((idx + 1#64) &&& (cap - 1#64))
                            (cap.toNat - (step.toNat + 1)) = lkHmapLookup es cap key)
                        (fun _ _ mJ ⟨hmJ, hpr'⟩ => ?_) (fun J hJ => ?_)
                      · subst hmJ
                        have hs1 := bv64_add1_toNat (a := step) (by omega)
                        sym =>
                          fsteps
                          tactic =>
                            exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64)
                              (by dsimp only; omega)
                              ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc0,
                                by simpa [hs1] using hpr'⟩
                      · by_cases hst1 : (es[idx.toNat]'hidxB).2.2 = 1#64
                        · by_cases hkeq : (es[idx.toNat]'hidxB).1 = key
                          · simp only [hst1, hkeq, and_self, ↓reduceIte] at hpr
                            rw [← hpr] at hQ; dsimp only at hQ
                            sym =>
                              fsteps
                              tactic =>
                                rename_i m1 hm1
                                have hm1' := hClose
                                  (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
                                   cell64 (p + 16#64) (len - 1#64) ⋆
                                   cell64 (p + 24#64) (tombs + 1#64) ⋆ R)
                                  (0#64, 0#64, 2#64) m1
                                  (by unfold lkSlot24Cell; framecalc using hm1)
                                unfold lkHmapHdrMem; framecalc using hm1'
                          · simp only [hst1, hkeq, and_false, ↓reduceIte] at hpr
                            sym => fsteps; tactic => exact ⟨rfl, hpr⟩
                        · simp only [hst1, false_and, ↓reduceIte] at hpr
                          sym => fsteps; tactic => exact ⟨rfl, hpr⟩
              · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
                have hzero : cap.toNat - step.toNat = 0 := by omega
                rw [hzero] at hpr; unfold lkHmapProbeAux at hpr; rw [← hpr] at hQ
                dsimp only at hQ; sym => fsteps

/-! ## 6. `XFree` Proofs for Container Specifications -/

theorem lkBorrowRefConstSpec_xfree : lkBorrowRefConstSpec.XFree := by xfree
theorem lkTakeRefByValSpec_xfree : lkTakeRefByValSpec.XFree := by xfree
theorem lkMakeSharedRefSpec_xfree : lkMakeSharedRefSpec.XFree := by xfree
theorem lkObjrefCopyRoundtripSpec_xfree : lkObjrefCopyRoundtripSpec.XFree := by xfree
theorem lkObjrefNrvoMakeSpec_xfree : lkObjrefNrvoMakeSpec.XFree := by xfree
theorem lkScopedObjrefOutliveSpec_xfree : lkScopedObjrefOutliveSpec.XFree := by xfree
theorem lkBuf8InitSpec_xfree : lkBuf8InitSpec.XFree := by xfree
theorem lkBuf8GetSpec_xfree : lkBuf8GetSpec.XFree := by xfree
theorem lkBuf8PopSpec_xfree : lkBuf8PopSpec.XFree := by xfree
theorem lkBuf8PushSpec_xfree : lkBuf8PushSpec.XFree := by xfree
theorem lkBuf8DestroySpec_xfree : lkBuf8DestroySpec.XFree := by xfree
theorem lkRbIsRedSpec_xfree : lkRbIsRedSpec.XFree := by xfree
theorem lkRbContainsSpec_xfree : lkRbContainsSpec.XFree := by xfree
theorem lkRbFindSpec_xfree : lkRbFindSpec.XFree := by xfree
theorem lkHmapInitSpec_xfree : lkHmapInitSpec.XFree := by xfree
theorem lkHmapDestroySpec_xfree : lkHmapDestroySpec.XFree := by xfree
theorem lkHmapFindSpec_xfree : lkHmapFindSpec.XFree := by xfree
theorem lkHmapGetOrSpec_xfree : lkHmapGetOrSpec.XFree := by xfree
theorem lkHmapEraseSpec_xfree : lkHmapEraseSpec.XFree := by xfree
theorem lkPsetInitSpec_xfree : lkPsetInitSpec.XFree := by xfree
theorem lkPsetDestroySpec_xfree : lkPsetDestroySpec.XFree := by xfree
theorem lkHashU64Spec_xfree : lkHashU64Spec.XFree := by xfree
theorem lkHashPairSpec_xfree : lkHashPairSpec.XFree := by xfree
theorem lkRcache16SlotSpec_xfree : lkRcache16SlotSpec.XFree := by xfree
theorem lkRcache16LookupSpec_xfree : lkRcache16LookupSpec.XFree := by xfree

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
