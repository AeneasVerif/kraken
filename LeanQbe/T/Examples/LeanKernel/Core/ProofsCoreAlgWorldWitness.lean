/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import Kraken.Separation

/-!
# Concrete Finite-`Mem 64` Inhabitant of `LkBaseWorld` & All World Ops
(`ProofsCoreAlgWorldWitness.lean`)

Constructs genuine, zero-`sorry`, `<= std3`, `C191`-clean concrete finite-`Mem 64` inhabitants of:
- `LkBaseWorld rt pool Unit` (`lkPersistBaseWorld`),
- `LkLevelWorldOps` (`lkPersistLevelWorldOps`),
- `LkExprWorldOps` (`lkPersistExprWorldOps`),
- `LkNameWorldOps` (`lkPersistNameWorldOps`),
- `lkLevelNormLtSpec` bridge (`lkPersist_level_norm_lt_ok`),
- `lkRtSlot_of_zero200` converting a concrete 1,600-byte zero array into `lkRtSlot rt`.

This mathematically refutes any vacuity of `LkBaseWorld` and all `33` `LkBaseWorld`-based WP
specifications by executing them on concrete finite `Mem 64` states in `Core/FullCert.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base

public section

/-! ## 1. Persistent-Object Footprint & Empty-`MultiHeap` Helpers -/

/-- Pointer `p` is null, a tagged scalar, or a persistent (`m_rc = 0`) object header in `mP`. -/
@[expose] def lkPersObjAt (mP : Mem 64) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨
  ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
    hdr.rc = 0#32 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) mP

theorem lkIncRcN_persist_eq {h : LeanObjHdr} (hrc : h.rc = 0#32) : lkIncRcN h 1 = h := by
  unfold lkIncRcN; rw [ite_eq_left (Or.inr hrc)]

theorem lkDecRc1_persist_eq {h : LeanObjHdr} (hrc : h.rc = 0#32) : lkDecRc1 h = h := by
  unfold lkDecRc1; rw [hrc]; simp [lkRcStickyDrop]

theorem lkRcIsLastRef_zero : lkRcIsLastRef 0#32 = false := by decide

theorem multiHeapInv_nil_insert_false {rt p : BitVec 64} {regs' : List RegionEntry} {cap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hgeom : SameRegionsGeom [] regs')
    (hm : (MultiHeapInv rt regs' (AllocMap.insert AllocMap.empty p cap) ⋆ F) m) : False := by
  have hnil : regs' = [] := List.eq_nil_of_length_eq_zero hgeom.1
  subst hnil
  obtain ⟨m1, _, _, _, ⟨st, _, _, hl, _⟩, _⟩ := sep_iff.mp hm
  have h1 := congrFun hl p
  simp [multiLive, AllocMap.empty, AllocMap.insert] at h1

theorem mh_nil_false_7 {rt p : BitVec 64} {regs' : List RegionEntry} {cap : Nat}
    {A B C D E G : Mem 64 → Prop} {m : Mem 64}
    (hgeom : SameRegionsGeom [] regs')
    (hm : (MultiHeapInv rt regs' (AllocMap.insert AllocMap.empty p cap) ⋆
        A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G) m) : False := by
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
  obtain ⟨m2, _, _, _, hm2, _⟩ := sep_iff.mp hm1
  obtain ⟨m3, _, _, _, hm3, _⟩ := sep_iff.mp hm2
  obtain ⟨m4, _, _, _, hm4, _⟩ := sep_iff.mp hm3
  obtain ⟨m5, _, _, _, hm5, _⟩ := sep_iff.mp hm4
  exact multiHeapInv_nil_insert_false hgeom hm5

theorem mh_nil_false_8 {rt p : BitVec 64} {regs' : List RegionEntry} {cap : Nat}
    {A B C D E G H : Mem 64 → Prop} {m : Mem 64}
    (hgeom : SameRegionsGeom [] regs')
    (hm : (MultiHeapInv rt regs' (AllocMap.insert AllocMap.empty p cap) ⋆
        A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H) m) : False := by
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
  exact mh_nil_false_7 hgeom hm1

theorem mh_nil_false_9 {rt p : BitVec 64} {regs' : List RegionEntry} {cap : Nat}
    {A B C D E G H I : Mem 64 → Prop} {m : Mem 64}
    (hgeom : SameRegionsGeom [] regs')
    (hm : (MultiHeapInv rt regs' (AllocMap.insert AllocMap.empty p cap) ⋆
        A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I) m) : False := by
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
  exact mh_nil_false_8 hgeom hm1

theorem mh_nil_false_10 {rt p : BitVec 64} {regs' : List RegionEntry} {cap : Nat}
    {A B C D E G H I J : Mem 64 → Prop} {m : Mem 64}
    (hgeom : SameRegionsGeom [] regs')
    (hm : (MultiHeapInv rt regs' (AllocMap.insert AllocMap.empty p cap) ⋆
        A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J) m) : False := by
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
  exact mh_nil_false_9 hgeom hm1

theorem mh_nil_false_11 {rt p : BitVec 64} {regs' : List RegionEntry} {cap : Nat}
    {A B C D E G H I J K : Mem 64 → Prop} {m : Mem 64}
    (hgeom : SameRegionsGeom [] regs')
    (hm : (MultiHeapInv rt regs' (AllocMap.insert AllocMap.empty p cap) ⋆
        A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ G ⋆ H ⋆ I ⋆ J ⋆ K) m) : False := by
  obtain ⟨m1, _, _, _, hm1, _⟩ := sep_iff.mp hm
  exact mh_nil_false_10 hgeom hm1

theorem add_off0 (p : BitVec 64) :
    p + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := bv64_add_off0_l p

theorem add_off1 (p : BitVec 64) :
    p + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := bv64_add_off1_l p

theorem add_off2 (p : BitVec 64) :
    p + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := bv64_add_off2_c p

theorem add_off3 (p : BitVec 64) :
    p + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := bv64_add_off3_c p

theorem bytesRep_hdr_persist_step {p : BitVec 64} {hdr : LeanObjHdr} {R Rest : Mem 64 → Prop}
    {mP m : Mem 64}
    (hP : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) mP)
    (hm : (Eq mP ⋆ Rest) m) :
    ∃ R' : Mem 64 → Prop,
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R') m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R') m' → (Eq mP ⋆ Rest) m' := by
  obtain ⟨mh, mr, huP, hdP, hmh, _⟩ := sep_iff.mp hP
  have h1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ Eq mr) mP :=
    sep_iff.mpr ⟨mh, mr, huP, hdP, hmh, rfl⟩
  have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ (Eq mr ⋆ Rest)) m := by
    have h2 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ Eq mr) ⋆ Rest) m :=
      sep_mono (fun _ hx => hx ▸ h1) hm
    fperm h2
  refine ⟨Eq mr ⋆ Rest, hm1, fun m' hm' => ?_⟩
  have hm2 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ Eq mr) ⋆ Rest) m' := by fperm hm'
  refine sep_mono (P' := Eq mP) (fun x hx => ?_) hm2
  obtain ⟨mh', mr', hu', _, hmh', hmr'⟩ := sep_iff.mp hx
  subst hmr'
  have heqH : mh' = mh := hmh'.symm.trans hmh
  rw [← hu', heqH, huP]

theorem lkPersObjAt_inc {p : BitVec 64} {mP : Mem 64} {Rest : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [] → Mem 64 → Prop} {X : XPost}
    (hp : lkPersObjAt mP p) (hm : (Eq mP ⋆ Rest) m)
    (hQ : ∀ m', (Eq mP ⋆ Rest) m' → Q () m') :
    lkIncSpec (p, ()) m Q X := by
  dsimp only [lkIncSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]; exact hQ m hm
  · rw [ite_eq_right hskip]
    rcases hp with h0 | hsc | ⟨hdr, R, hrc, hP⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · obtain ⟨R', hm', hback⟩ := bytesRep_hdr_persist_step hP hm
      refine ⟨hdr, R', hm', fun m' hm1 => ?_⟩
      rw [lkIncRcN_persist_eq hrc] at hm1
      exact hQ m' (hback m' hm1)

theorem lkPersObjAt_dec {rt p : BitVec 64} {mP : Mem 64} {Rest : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hp : lkPersObjAt mP p) (hm : (Eq mP ⋆ Rest) m)
    (hQ : ∀ r m', (Eq mP ⋆ Rest) m' → Q (r, ()) m') :
    lkDecCoreSpec (rt, p, ()) m Q X := by
  right; dsimp only [lkDecNonFreeSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]; exact hQ 0#32 m hm
  · rw [ite_eq_right hskip]
    rcases hp with h0 | hsc | ⟨hdr, R, hrc, hP⟩
    · exact absurd (Or.inl h0) hskip
    · exact absurd (Or.inr hsc) hskip
    · obtain ⟨R', hm', hback⟩ := bytesRep_hdr_persist_step hP hm
      refine ⟨hdr, R', by rw [hrc]; exact lkRcIsLastRef_zero, hm', fun m' hm1 => ?_⟩
      rw [lkDecRc1_persist_eq hrc] at hm1
      exact hQ 0#32 m' (hback m' hm1)

/-! ## 2. Persistent Realizations (`Name`, Explicit `Level`, `List`, `Expr`) in Finite `mP` -/

/-- Persistent `LkName` realization in `mP` (`m_rc = 0` on every node and leaf payload). -/
@[expose] def lkPersNameAt (NatAt : BitVec 64 → Nat → Prop) (mP : Mem 64) :
    LkName → BitVec 64 → Prop
  | .anonymous, p => p = 1#64
  | .str pre bs, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (pp sp ulen : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆
        cell64 (p + 16#64) sp ⋆ cell64 (p + 24#64) (LkName.str pre bs).hash ⋆ R) mP ∧
      lkPersNameAt NatAt mP pre pp ∧ lkStringFullAt sp bs ulen mP ∧ lkPersObjAt mP sp
  | .num pre k, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (pp kp nh : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 2#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆
        cell64 (p + 16#64) kp ⋆ cell64 (p + 24#64) (LkName.num pre k).hash ⋆ R) mP ∧
      lkPersNameAt NatAt mP pre pp ∧ NatAt kp k ∧
      lkNameNumHashPartAt kp nh mP ∧ lkPersObjAt mP kp

private theorem lkStringFullAt_to_memAt {o : BitVec 64} {bs : List UInt8} {ulen : BitVec 64}
    {m : Mem 64} (h : lkStringFullAt o bs ulen m) : lkStringMemAt o bs m :=
  let ⟨hl, F, hm⟩ := h
  ⟨hl, cell64 (o + 24#64) ulen ⋆ F, by fperm hm⟩

private theorem lkStringFullAt_lift_m {o : BitVec 64} {bs : List UInt8} {ulen : BitVec 64}
    {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m')
    (h : lkStringFullAt o bs ulen mR) : lkStringFullAt o bs ulen m' := by
  rcases h with ⟨hl, Fs, hm⟩
  have hm1 : ((cell64 (o + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (o + 24#64) ulen ⋆ bytes (o + 32#64) bs) ⋆ Fs) mR := by fperm hm
  have hm2 := sep_eq_lift hm1 hF
  exact ⟨hl, Fs ⋆ F, by fperm hm2⟩

private theorem lkNameNumHashPartAt_lift_m {o nh : BitVec 64} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') (h : lkNameNumHashPartAt o nh mR) :
    lkNameNumHashPartAt o nh m' := by
  dsimp only [lkNameNumHashPartAt] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact h
  · rw [ite_eq_right hsc] at h ⊢
    rcases h with ⟨msz, md, Fm, hbr⟩
    refine ⟨msz, md, Fm ⋆ F, ?_⟩
    by_cases h1 : msz = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      have hm1 : ((cell (t := i32) (o + 12#64) msz ⋆ cell64 (o + 16#64) md ⋆ cell64 md nh) ⋆
          Fm) mR := by fperm hbr
      have hm2 := sep_eq_lift hm1 hF
      fperm hm2
    · rw [ite_eq_right h1] at hbr ⊢
      exact ⟨sep_eq_lift hbr.1 hF, hbr.2⟩

theorem lkPersNameAt_to_memAt {NatAt : BitVec 64 → Nat → Prop} {mP : Mem 64} :
    ∀ {n : LkName} {p : BitVec 64}, lkPersNameAt NatAt mP n p → lkNameMemAt NatAt mP n p
  | .anonymous, _, h => h
  | .str _ _, _, ⟨_, hns, hdr, pp, sp, _, R, ht, _, hm, hpre, hs, _⟩ =>
    ⟨hns, hdr, pp, sp, R, ht, hm, lkPersNameAt_to_memAt hpre, lkStringFullAt_to_memAt hs⟩
  | .num _ _, _, ⟨_, hns, hdr, pp, kp, _, R, ht, _, hm, hpre, hk, _, _⟩ =>
    ⟨hns, hdr, pp, kp, R, ht, hm, lkPersNameAt_to_memAt hpre, hk⟩

theorem lkPersNameAt_pers {NatAt : BitVec 64 → Nat → Prop} {mP : Mem 64}
    {n : LkName} {p : BitVec 64} (h : lkPersNameAt NatAt mP n p) : lkPersObjAt mP p := by
  cases n with
  | anonymous => subst h; exact Or.inr (Or.inl (by decide))
  | str _ _ =>
    rcases h with ⟨_, _, hdr, pp, sp, _, R, _, hrc, hm, _, _, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) sp ⋆
      cell64 (p + 24#64) _ ⋆ R, hrc, by fperm hm⟩)
  | num _ _ =>
    rcases h with ⟨_, _, hdr, pp, kp, _, R, _, hrc, hm, _, _, _, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) pp ⋆ cell64 (p + 16#64) kp ⋆
      cell64 (p + 24#64) _ ⋆ R, hrc, by fperm hm⟩)

/-- Persistent explicit `LkLevel` realization in `mP` (`.zero` / `.succ` chains with `m_rc = 0`). -/
@[expose] def lkPersExpLevelAt (mP : Mem 64) : LkLevel → BitVec 64 → Prop
  | .zero, p => p = 1#64
  | .succ u, p =>
    isTaggedScalar p = false ∧ (LkLevel.succ u).DepthBounded ∧
    ∃ (hdr : LeanObjHdr) (up : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧ hdr.other = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkLevel.succ u).data ⋆ R) mP ∧
      lkPersExpLevelAt mP u up
  | _, _ => False

theorem lkPersExpLevelAt_depthBounded {mP : Mem 64} {u : LkLevel} {p : BitVec 64}
    (h : lkPersExpLevelAt mP u p) : u.DepthBounded := by
  cases u with
  | zero => unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
  | succ _ => exact h.2.1
  | max _ _ | imax _ _ | param _ | mvar _ => exact h.elim

theorem lkPersExpLevelAt_to_memAt {NatAt : BitVec 64 → Nat → Prop} {mP : Mem 64} :
    ∀ {u : LkLevel} {p : BitVec 64}, lkPersExpLevelAt mP u p → lkLevelMemAt NatAt mP u p
  | .zero, _, h => h
  | .succ _, _, ⟨hns, _, hdr, up, R, ht, ho, _, hm, hu⟩ =>
    ⟨hns, hdr, up, R, ht, ho, hm, lkPersExpLevelAt_to_memAt hu⟩

theorem lkPersExpLevelAt_pers {mP : Mem 64} {u : LkLevel} {p : BitVec 64}
    (h : lkPersExpLevelAt mP u p) : lkPersObjAt mP p := by
  cases u with
  | zero => subst h; exact Or.inr (Or.inl (by decide))
  | succ _ =>
    rcases h with ⟨_, _, hdr, up, R, _, _, hrc, hm, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) _ ⋆ R, hrc, by fperm hm⟩)
  | max _ _ | imax _ _ | param _ | mvar _ => exact h.elim

theorem lkPersExpLevelAt_getLevelOffset_zero {mP : Mem 64} :
    ∀ {u : LkLevel} {p : BitVec 64}, lkPersExpLevelAt mP u p → u.getLevelOffset = .zero
  | .zero, _, _ => rfl
  | .succ _, _, ⟨_, _, _, _, _, _, _, _, _, hu⟩ => by
    simp only [LkLevel.getLevelOffset]; exact lkPersExpLevelAt_getLevelOffset_zero hu

/-- Persistent `List` realization in `mP` (`m_rc = 0` on every `cons` cell). -/
@[expose] def lkPersListAt {α : Type} (Elem : α → BitVec 64 → Prop) (mP : Mem 64) :
    List α → BitVec 64 → Prop
  | [], p => p = 1#64
  | x :: xs, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (hp tp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp ⋆ R) mP ∧
      Elem x hp ∧ lkPersListAt Elem mP xs tp

theorem lkPersListAt_to_memAt {α : Type} {Elem : α → BitVec 64 → Prop}
    {Elem' : BitVec 64 → α → Prop} {mP : Mem 64}
    (hEl : ∀ x p, Elem x p → Elem' p x) :
    ∀ {xs : List α} {p : BitVec 64}, lkPersListAt Elem mP xs p → lkListMemAt Elem' mP xs p
  | [], _, h => h
  | _ :: _, _, ⟨hns, hdr, hp, tp, R, ht, _, hm, hx, htl⟩ =>
    ⟨hns, hdr, hp, tp, R, ht, hm, hEl _ _ hx, lkPersListAt_to_memAt hEl htl⟩

theorem lkPersListAt_pers {α : Type} {Elem : α → BitVec 64 → Prop} {mP : Mem 64}
    {xs : List α} {p : BitVec 64} (h : lkPersListAt Elem mP xs p) : lkPersObjAt mP p := by
  cases xs with
  | nil => subst h; exact Or.inr (Or.inl (by decide))
  | cons _ _ =>
    rcases h with ⟨_, hdr, hp, tp, R, _, hrc, hm, _, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp ⋆ R, hrc, by fperm hm⟩)

/-- Persistent `LkExpr` realization in `mP` (`m_rc = 0` on every node). -/
@[expose] def lkPersExprAt (NatAt : BitVec 64 → Nat → Prop)
    (IntAt : BitVec 64 → Int → Prop) (mP : Mem 64) : LkExpr → BitVec 64 → Prop
  | .bvar i, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ i < lkExprMaxBvr ∧
    ∃ (hdr : LeanObjHdr) (ip : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 0#8 ∧ hdr.other = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
        cell64 (p + 16#64) (LkExpr.bvar i).data ⋆ R) mP ∧
      NatAt ip i ∧ isTaggedScalar ip = true ∧ (lkUnbox ip).toNat = i
  | .fvar id, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧ hdr.other = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.fvar id).data ⋆ R) mP ∧
      lkPersNameAt NatAt mP id np
  | .mvar id, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 2#8 ∧ hdr.other = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.mvar id).data ⋆ R) mP ∧
      lkPersNameAt NatAt mP id np
  | .sort u, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (up : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 3#8 ∧ hdr.other = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkExpr.sort u).data ⋆ R) mP ∧
      lkPersExpLevelAt mP u up
  | .const nm us, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np usp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 4#8 ∧ hdr.other = 2#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) usp ⋆ cell64 (p + 24#64) (LkExpr.const nm us).data ⋆ R) mP ∧
      lkPersNameAt NatAt mP nm np ∧ lkPersListAt (lkPersExpLevelAt mP) mP us usp
  | .app f a, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (fp ap : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 5#8 ∧ hdr.other = 2#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fp ⋆
        cell64 (p + 16#64) ap ⋆ cell64 (p + 24#64) (LkExpr.app f a).data ⋆ R) mP ∧
      lkPersExprAt NatAt IntAt mP f fp ∧ lkPersExprAt NatAt IntAt mP a ap
  | .lam nm ty body bi, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 6#8 ∧ hdr.other = 3#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.lam nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) mP ∧
      lkPersNameAt NatAt mP nm np ∧
      lkPersExprAt NatAt IntAt mP ty tp ∧ lkPersExprAt NatAt IntAt mP body bp
  | .forallE nm ty body bi, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 7#8 ∧ hdr.other = 3#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) mP ∧
      lkPersNameAt NatAt mP nm np ∧
      lkPersExprAt NatAt IntAt mP ty tp ∧ lkPersExprAt NatAt IntAt mP body bp
  | .letE nm ty val body nondep, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np tp vp bp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 8#8 ∧ hdr.other = 4#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty val body nondep).data ⋆
        cell (t := i8) (p + 48#64) (if nondep then 1#8 else 0#8) ⋆ R) mP ∧
      lkPersNameAt NatAt mP nm np ∧
      lkPersExprAt NatAt IntAt mP ty tp ∧ lkPersExprAt NatAt IntAt mP val vp ∧
      lkPersExprAt NatAt IntAt mP body bp
  | .lit l, p =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (lp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 9#8 ∧ hdr.other = 1#8 ∧ hdr.rc = 0#32 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) lp ⋆
        cell64 (p + 16#64) (LkExpr.lit l).data ⋆ R) mP ∧
      lkLiteralMemAt NatAt mP l lp
  | .mdata _ _, _ => False
  | .proj _ _ _, _ => False

theorem lkPersExprAt_to_memAt {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64} :
    ∀ {e : LkExpr} {p : BitVec 64},
      lkPersExprAt NatAt IntAt mP e p → lkExprMemAt NatAt IntAt mP e p
  | .bvar _, _, ⟨_, hns, hlt, hdr, ip, R, ht, ho, _, hm, hn, hsc, hub⟩ =>
    ⟨hns, hlt, hdr, ip, R, ht, ho, hm, hn, hsc, hub⟩
  | .fvar _, _, ⟨_, hns, hdr, np, R, ht, ho, _, hm, hnm⟩ =>
    ⟨hns, hdr, np, R, ht, ho, hm, lkPersNameAt_to_memAt hnm⟩
  | .mvar _, _, ⟨_, hns, hdr, np, R, ht, ho, _, hm, hnm⟩ =>
    ⟨hns, hdr, np, R, ht, ho, hm, lkPersNameAt_to_memAt hnm⟩
  | .sort _, _, ⟨_, hns, hdr, up, R, ht, ho, _, hm, hu⟩ =>
    ⟨hns, hdr, up, R, ht, ho, hm, lkPersExpLevelAt_to_memAt hu⟩
  | .const _ _, _, ⟨_, hns, hdr, np, usp, R, ht, ho, _, hm, hnm, hus⟩ =>
    ⟨hns, hdr, np, usp, R, ht, ho, hm, lkPersNameAt_to_memAt hnm,
      lkPersListAt_to_memAt (fun _ _ h => lkPersExpLevelAt_to_memAt h) hus⟩
  | .app _ _, _, ⟨_, hns, hdr, fp, ap, R, ht, ho, _, hm, hf, ha⟩ =>
    ⟨hns, hdr, fp, ap, R, ht, ho, hm, lkPersExprAt_to_memAt hf, lkPersExprAt_to_memAt ha⟩
  | .lam _ _ _ _, _, ⟨_, hns, hdr, np, tp, bp, R, ht, ho, _, hm, hnm, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, lkPersNameAt_to_memAt hnm,
      lkPersExprAt_to_memAt hty, lkPersExprAt_to_memAt hb⟩
  | .forallE _ _ _ _, _, ⟨_, hns, hdr, np, tp, bp, R, ht, ho, _, hm, hnm, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, lkPersNameAt_to_memAt hnm,
      lkPersExprAt_to_memAt hty, lkPersExprAt_to_memAt hb⟩
  | .letE _ _ _ _ _, _, ⟨_, hns, hdr, np, tp, vp, bp, R, ht, ho, _, hm, hnm, hty, hv, hb⟩ =>
    ⟨hns, hdr, np, tp, vp, bp, R, ht, ho, hm, lkPersNameAt_to_memAt hnm,
      lkPersExprAt_to_memAt hty, lkPersExprAt_to_memAt hv, lkPersExprAt_to_memAt hb⟩
  | .lit _, _, ⟨_, hns, hdr, lp, R, ht, ho, _, hm, hl⟩ =>
    ⟨hns, hdr, lp, R, ht, ho, hm, hl⟩

theorem lkPersExprAt_pers {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64} {e : LkExpr} {p : BitVec 64}
    (h : lkPersExprAt NatAt IntAt mP e p) : lkPersObjAt mP p := by
  cases e with
  | bvar _ =>
    rcases h with ⟨_, _, _, hdr, ip, R, _, _, hrc, hm, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) ip ⋆ cell64 (p + 16#64) _ ⋆ R, hrc, by fperm hm⟩)
  | fvar _ | mvar _ | sort _ | lit _ =>
    rcases h with ⟨_, _, hdr, x, R, _, _, hrc, hm, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) _ ⋆ R, hrc, by fperm hm⟩)
  | const _ _ | app _ _ =>
    rcases h with ⟨_, _, hdr, x, y, R, _, _, hrc, hm, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) y ⋆
      cell64 (p + 24#64) _ ⋆ R, hrc, by fperm hm⟩)
  | lam _ _ _ bi | forallE _ _ _ bi =>
    rcases h with ⟨_, _, hdr, x, y, z, R, _, _, hrc, hm, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) y ⋆
      cell64 (p + 24#64) z ⋆ cell64 (p + 32#64) _ ⋆ cell (t := i8) (p + 40#64) bi.toU8 ⋆ R,
      hrc, by fperm hm⟩)
  | letE _ _ _ _ nd =>
    rcases h with ⟨_, _, hdr, x, y, z, w, R, _, _, hrc, hm, _⟩
    exact Or.inr (Or.inr ⟨hdr, cell64 (p + 8#64) x ⋆ cell64 (p + 16#64) y ⋆
      cell64 (p + 24#64) z ⋆ cell64 (p + 32#64) w ⋆ cell64 (p + 40#64) _ ⋆
      cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8) ⋆ R, hrc, by fperm hm⟩)
  | mdata _ _ | proj _ _ _ => exact h.elim

/-! ## 3. Concrete Finite-`Mem 64` Inhabitants (`LkBaseWorld`, `Level`/`Expr`/`Name` Ops) -/

/-- Concrete finite-`Mem 64` inhabitant of `LkBaseWorld rt pool Unit` backed by persistent `mP`
and `MultiHeapInv rt [] AllocMap.empty` (initialized by `lk_rt_init`). -/
@[expose] def lkPersistBaseWorld (rt pool : BitVec 64)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (mP : Mem 64)
    (hExprDet : LkExprMemDet NatAt IntAt mP) : LkBaseWorld rt pool Unit where
  Inv _ ext m :=
    ext = AllocMap.empty ∧
    ∃ rm : LkRtMeta, (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP) m
  Step _ _ := True
  step_refl _ := trivial
  step_trans _ _ := trivial
  RealN _ n p := lkPersNameAt NatAt mP n p
  RealL _ u p := lkPersExpLevelAt mP u p
  RealE _ e p := lkPersExprAt NatAt IntAt mP e p
  RealLList _ us p := lkPersListAt (lkPersExpLevelAt mP) mP us p
  RealNList _ ns p := ns = [] ∧ p = 1#64
  ValidObj _ p := lkPersObjAt mP p
  valid_zero _ := Or.inl rfl
  valid_scalar h := Or.inr (Or.inl h)
  valid_mono _ h := h
  valid_of_realN h := lkPersNameAt_pers h
  valid_of_realL h := lkPersExpLevelAt_pers h
  valid_of_realE h := lkPersExprAt_pers h
  valid_of_realLList h := lkPersListAt_pers h
  valid_of_realNList h := by rw [h.2]; exact Or.inr (Or.inl (by decide))
  realE_det h1 h2 := hExprDet _ _ _ (lkPersExprAt_to_memAt h1) (lkPersExprAt_to_memAt h2)
  realN_mono _ h := h
  realL_mono _ h := h
  realE_mono _ h := h
  realLList_mono _ h := h
  realNList_mono _ h := h
  malloc_ok := by
    intro s ext sz F m Q X hm hQ
    obtain ⟨m1, m2, hu, hd, ⟨rfl, rm, hm1⟩, hm2⟩ := sep_iff.mp hm
    have hm' : (MultiHeapInv rt [] AllocMap.empty ⋆ (lkRtMetaMem rt rm ⋆ Eq mP ⋆ F)) m := by
      have hc := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩; fperm hc
    dsimp only [c0MheapMallocSpec]
    refine ⟨[], AllocMap.empty, lkRtMetaMem rt rm ⋆ Eq mP ⋆ F, hm', fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm'⟩ | ⟨regs', cap, hgeom, _, _, _, _, _, _, _, _, hm'⟩
    · apply hQ 0#64 m' (Or.inl ⟨rfl, ?_⟩)
      have hsub : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP) ⋆ F) m' := by
        fperm hm'
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hsub
      exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, rm, hma⟩, hmb⟩
    · exact False.elim (multiHeapInv_nil_insert_false
        (F := region p cap ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) hgeom (by fperm hm'))
  realloc_ok := by
    intro s ext p oldCap bs nsz F m Q X hext _ _ hm _
    obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm
    obtain ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ := sep_iff.mp hm1
    simp [AllocMap.empty] at hext
  free_ok := by
    intro s ext p cap F m Q X _ hext hm _
    obtain ⟨_, _, _, _, hm1, _⟩ := sep_iff.mp hm
    obtain ⟨_, _, _, _, ⟨rfl, _⟩, _⟩ := sep_iff.mp hm1
    simp [AllocMap.empty] at hext
  inc_ok := by
    intro s ext p F m Q X hval hm hQ
    obtain ⟨m1, m2, hu, hd, ⟨rfl, rm, hm1⟩, hm2⟩ := sep_iff.mp hm
    have hm' : (Eq mP ⋆ (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)) m := by
      have hc := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩; fperm hc
    exact lkPersObjAt_inc hval hm' fun m' hm1' => by
      have hsub : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP) ⋆ F) m' := by
        fperm hm1'
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hsub
      exact hQ () m' trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, rm, hma⟩, hmb⟩)
  dec_ok := by
    intro s ext p F m Q X hval hm hQ
    obtain ⟨m1, m2, hu, hd, ⟨rfl, rm, hm1⟩, hm2⟩ := sep_iff.mp hm
    have hm' : (Eq mP ⋆ (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)) m := by
      have hc := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩; fperm hc
    exact lkPersObjAt_dec hval hm' fun r m' hm1' => by
      have hsub : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP) ⋆ F) m' := by
        fperm hm1'
      obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hsub
      exact hQ r () m' trivial (sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, rm, hma⟩, hmb⟩)

theorem inv_unpack_eq {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP} {s : Unit} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m) :
    ext = AllocMap.empty ∧
    ∃ rm : LkRtMeta, ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) m := by
  obtain ⟨m1, m2, hu, hd, ⟨rfl, rm, hm1⟩, hm2⟩ := sep_iff.mp hm
  have hc := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact ⟨rfl, rm, by fperm hc⟩

theorem inv_repack_eq {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    {hExprDet : LkExprMemDet NatAt IntAt mP} {rm : LkRtMeta} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m) :
    ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv () AllocMap.empty ⋆ F) m := by
  have hsub : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP) ⋆ F) m := by
    fperm hm
  obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hsub
  exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨rfl, rm, hma⟩, hmb⟩

theorem lkPersExpLevelAt_data {mP : Mem 64} {F : Mem 64 → Prop} {m : Mem 64}
    {u : LkLevel} {p : BitVec 64} (hF : (F ⋆ Eq mP) m) (hu : lkPersExpLevelAt mP u p) :
    lkLevelDataAt p u.data m := by
  dsimp only [lkLevelDataAt]
  cases u with
  | zero => subst hu; rw [ite_eq_left (by decide)]; decide
  | succ u' =>
    rcases hu with ⟨hns, _, hdr, up, R, _, hoth, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 16#64) (LkLevel.succ u').data) ⋆
        (cell64 (p + 8#64) up ⋆ R)) mP := by fperm hm
    have hm2 := sep_eq_lift hm1 hF
    refine ⟨hdr, cell64 (p + 8#64) up ⋆ R ⋆ F, ?_⟩
    rw [hoth, bv64_add_oth1]; fperm hm2
  | max _ _ | imax _ _ | param _ | mvar _ => exact hu.elim

theorem lkPersNameAt_hash {NatAt : BitVec 64 → Nat → Prop} {mP : Mem 64}
    {F : Mem 64 → Prop} {m : Mem 64} {n : LkName} {p : BitVec 64}
    (hF : (F ⋆ Eq mP) m) (hn : lkPersNameAt NatAt mP n p) : lkNameHashAt p n.hash m := by
  dsimp only [lkNameHashAt]
  cases n with
  | anonymous => subst hn; rw [ite_eq_left (by decide)]; rfl
  | str pre bs =>
    rcases hn with ⟨_, hns, hdr, pp, sp, _, R, _, _, hm, _, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : (cell64 (p + 24#64) (LkName.str pre bs).hash ⋆
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆
         cell64 (p + 16#64) sp ⋆ R)) mP := by fperm hm
    exact ⟨_, sep_eq_lift hm1 hF⟩
  | num pre k =>
    rcases hn with ⟨_, hns, hdr, pp, kp, _, R, _, _, hm, _, _, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : (cell64 (p + 24#64) (LkName.num pre k).hash ⋆
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) pp ⋆
         cell64 (p + 16#64) kp ⋆ R)) mP := by fperm hm
    exact ⟨_, sep_eq_lift hm1 hF⟩

theorem lkPersLevelList_data {mP : Mem 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hF : (F ⋆ Eq mP) m) :
    ∀ {us : List LkLevel} {p : BitVec 64},
      lkPersListAt (lkPersExpLevelAt mP) mP us p → lkLevelListMemAt p (us.map LkLevel.data) m
  | [], _, h => by subst h; unfold lkLevelListMemAt; simp; decide
  | u :: us, p, ⟨hns, hdr, hp, tp, R, _, _, hm, hu, htl⟩ => by
    unfold lkLevelListMemAt
    have hm1 : ((cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp) ⋆
        (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R)) mP := by fperm hm
    have hm2 := sep_eq_lift hm1 hF
    exact ⟨hns, hp, tp, LeanObjHdr.bytesRep.atPtr p hdr ⋆ R ⋆ F,
      by fperm hm2, lkPersExpLevelAt_data hF hu, lkPersLevelList_data hF htl⟩

theorem lkPersExpr_objData {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64} {F : Mem 64 → Prop} {m : Mem 64}
    {e : LkExpr} {p : BitVec 64}
    (hF : (F ⋆ Eq mP) m) (he : lkPersExprAt NatAt IntAt mP e p) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr e.data m := by
  obtain ⟨_, hdr, R, _, hmP⟩ := lkExprMemAt_hdr_data (lkPersExprAt_to_memAt he)
  have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data) ⋆ R) mP := by fperm hmP
  have hm2 := sep_eq_lift hm1 hF
  exact ⟨hdr, R ⋆ F, by fperm hm2⟩

theorem pers_dec_mheap {rt p : BitVec 64} {rm : LkRtMeta} {mP : Mem 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hp : lkPersObjAt mP p)
    (hm : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m)
    (hQ : ∀ r m', (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m' →
      Q (r, ()) m') :
    lkDecCoreSpec (rt, p, ()) m Q X :=
  lkPersObjAt_dec (Rest := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F) hp
    (by fperm hm) fun r m' hm' => hQ r m' (by fperm hm')

theorem pers_inc_mheap {rt p : BitVec 64} {rm : LkRtMeta} {mP : Mem 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [] → Mem 64 → Prop} {X : XPost}
    (hp : lkPersObjAt mP p)
    (hm : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m)
    (hQ : ∀ m', (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m' →
      Q () m') :
    lkIncSpec (p, ()) m Q X :=
  lkPersObjAt_inc (Rest := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F) hp
    (by fperm hm) fun m' hm' => hQ m' (by fperm hm')

private theorem lkListMemAt_lift_m {α : Type} {E1 E2 : BitVec 64 → α → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m')
    (hE : ∀ p x, E1 p x → E2 p x) :
    ∀ {xs : List α} {p : BitVec 64}, lkListMemAt E1 mR xs p → lkListMemAt E2 m' xs p
  | [], _, h => h
  | _ :: _, p, ⟨hns, hdr, hp, tp, R, ht, hm, hx, htl⟩ =>
    ⟨hns, hdr, hp, tp, R ⋆ F, ht, by
      have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆
        cell64 (p + 16#64) tp) ⋆ R) mR := by fperm hm
      have hm2 := sep_eq_lift hm1 hF
      fperm hm2, hE _ _ hx, lkListMemAt_lift_m hF hE htl⟩

/-- Concrete finite-`Mem 64` inhabitant of `LkLevelWorldOps` over `lkPersistBaseWorld`. -/
theorem lkPersistLevelWorldOps (rt pool : BitVec 64)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (mP : Mem 64)
    (hNatCompat : LkNatPairCompat NatAt mP)
    (hLevelDet : LkLevelMemDet NatAt mP) (hExprDet : LkExprMemDet NatAt IntAt mP) :
    LkLevelWorldOps (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet) where
  level_zero_ok _ := rfl
  level_zero_iff := by
    intro _ u p hu; cases u with
    | zero => subst hu; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => by decide⟩⟩
    | succ _ =>
      rcases hu with ⟨hns, _⟩
      exact ⟨⟨fun h => by subst h; exact absurd hns (by decide), fun h => nomatch h⟩,
        ⟨fun h => by rw [hns] at h; exact Bool.noConfusion h, fun h => nomatch h⟩⟩
    | max _ _ | imax _ _ | param _ | mvar _ => exact hu.elim
  list_level_nil_ok _ := rfl
  list_level_nil_iff := by
    intro _ us p hus; cases us with
    | nil => subst hus; exact ⟨fun _ => rfl, fun _ => by decide⟩
    | cons _ _ => exact ⟨fun h => by rw [hus.1] at h; exact Bool.noConfusion h, fun h => nomatch h⟩
  list_name_nil_iff := by
    intro _ ns p hns
    rcases hns with ⟨rfl, rfl⟩
    exact ⟨fun _ => rfl, fun _ => by decide⟩
  level_tag_ok := by
    intro s ext u p F m Q X hu hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    exact lkLevelMemAt_lift (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExpLevelAt_to_memAt (NatAt := NatAt) hu) hQ
  level_has_param_ok := by
    intro s ext u p F m Q X hu hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkLevelHasParamSpec]
    refine lkLevelMemAt_data_lift (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExpLevelAt_to_memAt (NatAt := NatAt) hu) ?_
    rw [(lkLevel_data_hasMVar_hasParam u).2]; exact hQ
  level_is_one_ok := by
    intro s ext u p F m Q X hu hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    exact ⟨NatAt, u, lkLevelMemAt_lift_m
      (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExpLevelAt_to_memAt hu), hQ⟩
  level_is_already_norm_cheap_ok := by
    intro s ext u p F m Q X hu hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    exact ⟨NatAt, u, lkLevelMemAt_lift_m
      (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExpLevelAt_to_memAt hu), hQ⟩
  level_get_offset_ok := by
    intro s ext u p F m Q X hu hm hlt hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    exact ⟨NatAt, u, hlt, lkLevelMemAt_lift_m
      (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExpLevelAt_to_memAt hu), hQ⟩
  level_get_level_offset_ok := by
    intro s ext u p F m Q X hu hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    refine ⟨NatAt, u, lkLevelMemAt_lift_m
      (F := MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ F)
      hF (lkPersExpLevelAt_to_memAt hu), fun bp hbp => ?_⟩
    have hz := lkPersExpLevelAt_getLevelOffset_zero hu
    rw [hz] at hbp
    exact hQ bp (by dsimp only [lkPersistBaseWorld]; rw [hz]; exact hbp)
  level_succ_arg_ok := by
    intro s ext u p F m Q X hu hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases hu with ⟨_, _, hdr, up, R, _, _, _, hmP, hu'⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) up ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) (LkLevel.succ u).data ⋆ R)) mP := by fperm hmP
    exact ⟨up, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ up hu'⟩
  level_max_lhs_ok h := h.elim
  level_max_rhs_ok h := h.elim
  level_imax_lhs_ok h := h.elim
  level_imax_rhs_ok h := h.elim
  level_param_name_ok h := h.elim
  list_level_hd_ok := by
    intro s ext u us p F m Q X hus hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases hus with ⟨_, hdr, hp, tp, R, _, _, hmP, hu, _⟩
    have hm1 : (cell64 (p + 8#64) hp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) tp ⋆ R)) mP := by fperm hmP
    exact ⟨hp, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ hp hu⟩
  list_level_tl_ok := by
    intro s ext u us p F m Q X hus hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases hus with ⟨_, hdr, hp, tp, R, _, _, hmP, _, htl⟩
    have hm1 : (cell64 (p + 16#64) tp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) hp ⋆ R)) mP := by fperm hmP
    exact ⟨tp, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ tp htl⟩
  list_name_hd_ok h := nomatch h.1
  list_name_tl_ok h := nomatch h.1
  level_lookup_param_ok := by
    intro s ext ps vs nm psp vsp nmp F m Q X hps hvs hnm hm hQ
    rcases hps with ⟨rfl, rfl⟩
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    have hvsP : lkListMemAt (fun p u => lkLevelMemAt NatAt mP u p) mP vs vsp :=
      lkPersListAt_to_memAt (fun _ _ h => lkPersExpLevelAt_to_memAt h) hvs
    have hvs' : lkListMemAt (fun p u => lkLevelMemAt NatAt m u p) m vs vsp :=
      lkListMemAt_lift_m hF (fun _ _ h => lkLevelMemAt_lift_m hF h) hvsP
    have hdet' : LkNameMemDet NatAt m :=
      lkNameMemDet_of_nat_det (lkNatPairCompat_lift_m hF hNatCompat).2
    refine ⟨NatAt, [], vs, nm, lkNatPairCompat_lift_m hF hNatCompat, hdet',
      rfl, hvs', lkNameMemAt_lift_m hF (lkPersNameAt_to_memAt hnm), ?_⟩
    exact hQ 0#64 rfl
  level_eq_ok := by
    intro s ext u v up vp F m Q X hu hv hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    obtain ⟨mA, mB, huM, hdM, hA, hB⟩ := sep_iff.mp
      (by fperm hF : (MultiHeapInv rt [] AllocMap.empty ⋆
        (lkRtMetaMem rt rm ⋆ F ⋆ Eq mP)) m)
    have hmR : (MultiHeapInv rt [] AllocMap.empty ⋆ Eq mB) m :=
      sep_iff.mpr ⟨mA, mB, huM, hdM, hA, rfl⟩
    have hFB : ((lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) mB := by fperm hB
    refine ⟨NatAt, u, v, [], AllocMap.empty, mB, hmR,
      lkNatPairCompat_lift_m hFB hNatCompat,
      lkLevelMemDet_of_nat_det (lkNatPairCompat_lift_m hFB hNatCompat).2,
      lkLevelMemAt_lift_m hFB (lkPersExpLevelAt_to_memAt hu),
      lkLevelMemAt_lift_m hFB (lkPersExpLevelAt_to_memAt hv),
      fun res regs' m' hgeom hm' hres => ?_⟩
    have hnil : regs' = [] := List.eq_nil_of_length_eq_zero hgeom.1
    subst hnil
    obtain ⟨ma', mb', hu', hd', hma', hmb'⟩ := sep_iff.mp hm'
    subst hmb'
    have hfull : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m' := by
      have hc := sep_iff.mpr ⟨ma', mB, hu', hd', hma', hB⟩; fperm hc
    exact hQ res m' (inv_repack_eq hfull) hres
  level_subsumes_ok := by
    intro s ext u v up vp F m Q X hu hv hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    obtain ⟨mA, mB, huM, hdM, hA, hB⟩ := sep_iff.mp
      (by fperm hF : (MultiHeapInv rt [] AllocMap.empty ⋆
        (lkRtMetaMem rt rm ⋆ F ⋆ Eq mP)) m)
    have hmR : (MultiHeapInv rt [] AllocMap.empty ⋆ Eq mB) m :=
      sep_iff.mpr ⟨mA, mB, huM, hdM, hA, rfl⟩
    have hFB : ((lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) mB := by fperm hB
    have huL := lkPersExpLevelAt_to_memAt (NatAt := NatAt) hu
    have hvL := lkPersExpLevelAt_to_memAt (NatAt := NatAt) hv
    refine ⟨NatAt, u, v, [], AllocMap.empty, mB,
      lkLevelMemAt_getOffset_lt hLevelDet huL, lkLevelMemAt_getOffset_lt hLevelDet hvL,
      hmR, lkNatPairCompat_lift_m hFB hNatCompat,
      lkLevelMemDet_of_nat_det (lkNatPairCompat_lift_m hFB hNatCompat).2,
      lkLevelMemAt_lift_m hFB huL, lkLevelMemAt_lift_m hFB hvL,
      fun res regs' m' hgeom hm' hres => ?_⟩
    have hnil : regs' = [] := List.eq_nil_of_length_eq_zero hgeom.1
    subst hnil
    obtain ⟨ma', mb', hu', hd', hma', hmb'⟩ := sep_iff.mp hm'
    subst hmb'
    have hfull : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m' := by
      have hc := sep_iff.mpr ⟨ma', mB, hu', hd', hma', hB⟩; fperm hc
    exact hQ res m' (inv_repack_eq hfull) hres
  level_is_never_zero_ok := by
    intro s ext u up F m Q X hu hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    obtain ⟨mA, mB, huM, hdM, hA, hB⟩ := sep_iff.mp
      (by fperm hF : (MultiHeapInv rt [] AllocMap.empty ⋆
        (lkRtMetaMem rt rm ⋆ F ⋆ Eq mP)) m)
    have hmR : (MultiHeapInv rt [] AllocMap.empty ⋆ Eq mB) m :=
      sep_iff.mpr ⟨mA, mB, huM, hdM, hA, rfl⟩
    have hFB : ((lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) mB := by fperm hB
    refine ⟨NatAt, u, [], AllocMap.empty, mB, hmR,
      lkLevelMemAt_lift_m hFB (lkPersExpLevelAt_to_memAt hu),
      fun res regs' m' hgeom hm' hres => ?_⟩
    have hnil : regs' = [] := List.eq_nil_of_length_eq_zero hgeom.1
    subst hnil
    obtain ⟨ma', mb', hu', hd', hma', hmb'⟩ := sep_iff.mp hm'
    subst hmb'
    have hfull : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m' := by
      have hc := sep_iff.mpr ⟨ma', mB, hu', hd', hma', hB⟩; fperm hc
    exact hQ res m' (inv_repack_eq hfull) hres
  level_mk_succ_ok := by
    intro s ext u up F m Q X hu hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkLevelMkSuccSpec]
    refine ⟨u.data, lkPersExpLevelAt_data hF hu, ?_⟩
    by_cases hbig : lkLevelMaxDepth < lkLvlDataDepth u.data + 1
    · rw [ite_eq_left hbig]
      exact pers_dec_mheap (lkPersExpLevelAt_pers hu) (by fperm hF) fun _ m1 hm1 =>
        hQ 0#64 () m1 trivial (inv_repack_eq hm1) (Or.inl rfl)
    · rw [ite_eq_right hbig]
      refine ⟨[], AllocMap.empty, rm, Eq mP ⋆ F, by fperm hF,
        fun m1 _ hm1 => pers_dec_mheap (lkPersExpLevelAt_pers hu) (by fperm hm1) fun _ m2 hm2 =>
          hQ 0#64 () m2 trivial (inv_repack_eq hm2) (Or.inl rfl),
        fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
          False.elim (mh_nil_false_7 hgeom hm')⟩
  level_mk_max_raw_ok := by
    intro s ext u v up vp F m Q X hu hv hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkLevelMkMaxRawSpec, lkLevelMkBinSpec]
    refine ⟨u.data, v.data, lkPersExpLevelAt_data hF hu, lkPersExpLevelAt_data hF hv, ?_⟩
    by_cases hbig : lkLevelMaxDepth < Nat.max (lkLvlDataDepth u.data) (lkLvlDataDepth v.data) + 1
    · rw [ite_eq_left hbig]
      exact pers_dec_mheap (lkPersExpLevelAt_pers hu) (by fperm hF) fun _ m1 hm1 =>
        pers_dec_mheap (lkPersExpLevelAt_pers hv) hm1 fun _ m2 hm2 =>
          hQ 0#64 () m2 trivial (inv_repack_eq hm2) (Or.inl rfl)
    · rw [ite_eq_right hbig]
      refine ⟨[], AllocMap.empty, rm, Eq mP ⋆ F, by fperm hF,
        fun m1 _ hm1 => pers_dec_mheap (lkPersExpLevelAt_pers hu) (by fperm hm1) fun _ m2 hm2 =>
          pers_dec_mheap (lkPersExpLevelAt_pers hv) hm2 fun _ m3 hm3 =>
            hQ 0#64 () m3 trivial (inv_repack_eq hm3) (Or.inl rfl),
        fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
          False.elim (mh_nil_false_8 hgeom hm')⟩
  level_mk_imax_raw_ok := by
    intro s ext u v up vp F m Q X hu hv hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkLevelMkIMaxRawSpec, lkLevelMkBinSpec]
    refine ⟨u.data, v.data, lkPersExpLevelAt_data hF hu, lkPersExpLevelAt_data hF hv, ?_⟩
    by_cases hbig : lkLevelMaxDepth < Nat.max (lkLvlDataDepth u.data) (lkLvlDataDepth v.data) + 1
    · rw [ite_eq_left hbig]
      exact pers_dec_mheap (lkPersExpLevelAt_pers hu) (by fperm hF) fun _ m1 hm1 =>
        pers_dec_mheap (lkPersExpLevelAt_pers hv) hm1 fun _ m2 hm2 =>
          hQ 0#64 () m2 trivial (inv_repack_eq hm2) (Or.inl rfl)
    · rw [ite_eq_right hbig]
      refine ⟨[], AllocMap.empty, rm, Eq mP ⋆ F, by fperm hF,
        fun m1 _ hm1 => pers_dec_mheap (lkPersExpLevelAt_pers hu) (by fperm hm1) fun _ m2 hm2 =>
          pers_dec_mheap (lkPersExpLevelAt_pers hv) hm2 fun _ m3 hm3 =>
            hQ 0#64 () m3 trivial (inv_repack_eq hm3) (Or.inl rfl),
        fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
          False.elim (mh_nil_false_8 hgeom hm')⟩
  level_mk_param_ok := by
    intro s ext nm np F m Q X hnm hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkLevelMkParamSpec, lkLevelMkNameLeafSpec]
    refine ⟨nm.hash, [], AllocMap.empty, rm, Eq mP ⋆ F, lkPersNameAt_hash hF hnm, by fperm hF,
      fun m1 _ hm1 => pers_dec_mheap (lkPersNameAt_pers hnm) (by fperm hm1) fun _ m2 hm2 =>
        hQ 0#64 () m2 trivial (inv_repack_eq hm2) (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_7 hgeom hm')⟩
  list_cons_level_ok := by
    intro s ext u us up usp F m Q X hu hus hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkListConsSpec]
    refine ⟨[], AllocMap.empty, rm, Eq mP ⋆ F, by fperm hF,
      fun m1 _ hm1 => pers_dec_mheap (lkPersExpLevelAt_pers hu) (by fperm hm1) fun _ m2 hm2 =>
        pers_dec_mheap (lkPersListAt_pers hus) hm2 fun _ m3 hm3 =>
          hQ 0#64 () m3 trivial (inv_repack_eq hm3) (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_7 hgeom hm')⟩

/-- `lkLevelNormLtSpec` bridge over `lkPersistBaseWorld` (proves `LkLevelNormLtOk` directly!). -/
theorem lkPersist_level_norm_lt_ok {rt pool : BitVec 64}
    {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop} {mP : Mem 64}
    (hNatCompat : LkNatPairCompat NatAt mP) (hExprDet : LkExprMemDet NatAt IntAt mP)
    {s : Unit} {ext : AllocMap} {u v : LkLevel} {up vp : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hu : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealL s u up)
    (hv : (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).RealL s v vp)
    (hm : ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m)
    (hQ : ∀ res m', ((lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet).Inv s ext ⋆ F) m' →
      (res = (if lkLevelNormLtLex u v then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkLevelNormLtSpec (rt, pool, up, vp, ()) m Q X := by
  obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
  obtain ⟨mA, mB, huM, hdM, hA, hB⟩ := sep_iff.mp
    (by fperm hF : (MultiHeapInv rt [] AllocMap.empty ⋆
      (lkRtMetaMem rt rm ⋆ F ⋆ Eq mP)) m)
  have hmR : (MultiHeapInv rt [] AllocMap.empty ⋆ Eq mB) m :=
    sep_iff.mpr ⟨mA, mB, huM, hdM, hA, rfl⟩
  have hFB : ((lkRtMetaMem rt rm ⋆ F) ⋆ Eq mP) mB := by fperm hB
  have hNC := lkNatPairCompat_lift_m hFB hNatCompat
  refine ⟨NatAt, u, v, [], AllocMap.empty, mB, hmR, hNC,
    lkNameMemDet_of_nat_det hNC.2, lkLevelMemDet_of_nat_det hNC.2,
    lkLevelMemAt_lift_m hFB (lkPersExpLevelAt_to_memAt hu),
    lkLevelMemAt_lift_m hFB (lkPersExpLevelAt_to_memAt hv),
    fun res regs' m' hgeom hm' hres => ?_⟩
  have hnil : regs' = [] := List.eq_nil_of_length_eq_zero hgeom.1
  subst hnil
  obtain ⟨ma', mb', hu', hd', hma', hmb'⟩ := sep_iff.mp hm'
  subst hmb'
  have hfull : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m' := by
    have hc := sep_iff.mpr ⟨ma', mB, hu', hd', hma', hB⟩; fperm hc
  exact hQ res m' (inv_repack_eq hfull) hres

/-- Concrete finite-`Mem 64` inhabitant of `LkNameWorldOps` over `lkPersistBaseWorld`. -/
@[expose] def lkPersistNameWorldOps (rt pool : BitVec 64)
    (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (mP : Mem 64)
    (hExprDet : LkExprMemDet NatAt IntAt mP) :
    LkNameWorldOps (lkPersistBaseWorld rt pool NatAt IntAt mP hExprDet) where
  RealS _ bs p := (∃ ulen, lkStringFullAt p bs ulen mP) ∧ lkPersObjAt mP p
  RealNat _ k p := NatAt p k ∧ (∃ nh, lkNameNumHashPartAt p nh mP) ∧ lkPersObjAt mP p
  realS_mono _ h := h
  realNat_mono _ h := h
  valid_of_realS h := h.2
  valid_of_realNat h := h.2.2
  name_anon_iff := by
    intro _ nm p hnm; cases nm with
    | anonymous =>
      subst hnm; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => by decide⟩⟩
    | str _ _ | num _ _ =>
      exact ⟨⟨fun h => by subst h; exact absurd hnm.2.1 (by decide), fun h => nomatch h⟩,
        ⟨fun h => by rw [hnm.2.1] at h; exact Bool.noConfusion h, fun h => nomatch h⟩⟩
  name_ne_zero := by
    intro _ nm p hnm; cases nm with
    | anonymous => subst hnm; decide
    | str _ _ | num _ _ => exact hnm.1
  name_tag_ok := by
    intro s ext nm p F m Q X hnm hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkObjTagSpec]
    cases nm with
    | anonymous => subst hnm; rw [ite_eq_left (by decide)]; exact hQ
    | str pre bs =>
      rcases hnm with ⟨_, hns, hdr, pp, sp, _, R, ht, _, hmP, _⟩
      rw [ite_eq_right (by simp [hns])]
      have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ (cell64 (p + 8#64) pp ⋆
          cell64 (p + 16#64) sp ⋆ cell64 (p + 24#64) (LkName.str pre bs).hash ⋆ R)) mP := by
        fperm hmP
      refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩; rw [ht]; exact hQ
    | num pre k =>
      rcases hnm with ⟨_, hns, hdr, pp, kp, _, R, ht, _, hmP, _⟩
      rw [ite_eq_right (by simp [hns])]
      have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ (cell64 (p + 8#64) pp ⋆
          cell64 (p + 16#64) kp ⋆ cell64 (p + 24#64) (LkName.num pre k).hash ⋆ R)) mP := by
        fperm hmP
      refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩; rw [ht]; exact hQ
  name_str_pre_ok := by
    intro s ext pre bs p F m Q X hnm hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases hnm with ⟨_, _, hdr, pp, sp, _, R, _, _, hmP, hpre, _, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) pp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) sp ⋆ cell64 (p + 24#64) (LkName.str pre bs).hash ⋆ R)) mP := by
      fperm hmP
    exact ⟨pp, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ pp hpre⟩
  name_str_val_ok := by
    intro s ext pre bs p F m Q X hnm hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases hnm with ⟨_, _, hdr, pp, sp, ulen, R, _, _, hmP, _, hs, hsp⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 16#64) sp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) pp ⋆ cell64 (p + 24#64) (LkName.str pre bs).hash ⋆ R)) mP := by
      fperm hmP
    exact ⟨sp, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ sp ⟨⟨ulen, hs⟩, hsp⟩⟩
  name_num_pre_ok := by
    intro s ext pre k p F m Q X hnm hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases hnm with ⟨_, _, hdr, pp, kp, _, R, _, _, hmP, hpre, _, _, _⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 8#64) pp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 16#64) kp ⋆ cell64 (p + 24#64) (LkName.num pre k).hash ⋆ R)) mP := by
      fperm hmP
    exact ⟨pp, _, by rw [add_off0]; exact sep_eq_lift hm1 hF, hQ pp hpre⟩
  name_num_val_ok := by
    intro s ext pre k p F m Q X hnm hm hQ
    obtain ⟨_, rm, hF⟩ := inv_unpack_eq hm
    rcases hnm with ⟨_, _, hdr, pp, kp, nh, R, _, _, hmP, _, hk, hnh, hkp⟩
    dsimp only [lkCtorGetSpec]
    have hm1 : (cell64 (p + 16#64) kp ⋆ (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64) pp ⋆ cell64 (p + 24#64) (LkName.num pre k).hash ⋆ R)) mP := by
      fperm hmP
    exact ⟨kp, _, by rw [add_off1]; exact sep_eq_lift hm1 hF, hQ kp ⟨hk, ⟨nh, hnh⟩, hkp⟩⟩
  string_append_ok := by
    intro s ext bsA bsB pa pb F m Q X hA hB hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    rcases hA.1 with ⟨ulenA, hSA⟩
    rcases hB.1 with ⟨ulenB, hSB⟩
    obtain ⟨mA, mB, huM, hdM, hAM, hBM⟩ := sep_iff.mp
      (by fperm hF : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm) ⋆
        (F ⋆ Eq mP)) m)
    have hmR : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mB) m := by
      have hc := sep_iff.mpr ⟨mA, mB, huM, hdM, hAM, rfl⟩; fperm hc
    have hSA' := lkStringFullAt_lift_m hBM hSA
    have hSB' := lkStringFullAt_lift_m hBM hSB
    dsimp only [lkStringAppendSpec]
    refine ⟨bsA, bsB, ulenA, ulenB, [], AllocMap.empty, rm, mB, hmR, hSA', hSB', ?_⟩
    by_cases hov : 0x0FFFFFFF < bsA.length ∨ 0x0FFFFFFF - bsA.length < bsB.length
    · rw [ite_eq_left hov]
      exact hQ 0#64 () m trivial hm (Or.inl rfl)
    · rw [ite_eq_right hov]
      rintro p m' (⟨rfl, _, hm'⟩ | ⟨regs', cap, hgeom, _, _, _, _, _, _, _, _, _, hm'⟩)
      · obtain ⟨ma', mb', hu', hd', hma', hmb'⟩ := sep_iff.mp
          (by fperm hm' : ((MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm) ⋆ Eq mB) m')
        subst hmb'
        have hfull : (MultiHeapInv rt [] AllocMap.empty ⋆ lkRtMetaMem rt rm ⋆ Eq mP ⋆ F) m' := by
          have hc := sep_iff.mpr ⟨ma', mB, hu', hd', hma', hBM⟩; fperm hc
        exact hQ 0#64 () m' trivial (inv_repack_eq hfull) (Or.inl rfl)
      · exact False.elim (multiHeapInv_nil_insert_false
          (F := lkRtMetaMem rt _ ⋆ LkHeapObj.atPtr p _ ⋆ Eq mB) hgeom (by fperm hm'))
  alloc_string_ok := by
    intro s ext sz ulen F m Q X hpos hle hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkAllocStringSpec]
    have hcond : ¬ (sz.toNat = 0 ∨ sz.toNat < sz.toNat ∨ 0x10000000 < sz.toNat) := by omega
    rw [ite_eq_right hcond]
    refine ⟨[], AllocMap.empty, rm, Eq mP ⋆ F, by fperm hF, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, _, hm'⟩ | ⟨regs', cap, hgeom, _, _, _, _, _, _, _, _, _, hm'⟩
    · exact hQ 0#64 m' (Or.inl ⟨rfl, inv_repack_eq (by fperm hm')⟩)
    · exact False.elim (mh_nil_false_10 hgeom hm')
  name_mk_str_ok := by
    intro s ext pre bs pp sp F m Q X hpre hs hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkNameMkStrSpec]
    rcases hs.1 with ⟨ulen, hSF⟩
    have hSAt : lkStringMemAt sp bs m :=
      lkStringFullAt_to_memAt (lkStringFullAt_lift_m hF hSF)
    refine ⟨pre.hash, bs, [], AllocMap.empty, rm, Eq mP ⋆ F, lkPersNameAt_hash hF hpre, hSAt,
      by fperm hF,
      fun m1 _ hm1 => pers_dec_mheap (lkPersNameAt_pers hpre) (by fperm hm1) fun _ m2 hm2 =>
        pers_dec_mheap hs.2 hm2 fun _ m3 hm3 =>
          hQ 0#64 () m3 trivial (inv_repack_eq hm3) (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_8 hgeom hm')⟩
  name_mk_num_ok := by
    intro s ext pre k pp kp F m Q X hpre hk hm hQ
    obtain ⟨rfl, rm, hF⟩ := inv_unpack_eq hm
    dsimp only [lkNameMkNumSpec]
    rcases hk.2.1 with ⟨nh, hnh⟩
    refine ⟨pre.hash, nh, [], AllocMap.empty, rm, Eq mP ⋆ F, lkPersNameAt_hash hF hpre,
      lkNameNumHashPartAt_lift_m hF hnh, by fperm hF,
      fun m1 _ hm1 => pers_dec_mheap (lkPersNameAt_pers hpre) (by fperm hm1) fun _ m2 hm2 =>
        pers_dec_mheap hk.2.2 hm2 fun _ m3 hm3 =>
          hQ 0#64 () m3 trivial (inv_repack_eq hm3) (Or.inl rfl),
      fun p m' ⟨regs', cap, hgeom, _, _, _, _, _, _, hm'⟩ =>
        False.elim (mh_nil_false_8 hgeom hm')⟩

/-! ## 4. Concrete 1,600-Byte `lkRtSlot` Constructor -/

private theorem list_replicate_add_local {α : Type} (a b : Nat) (v : α) :
    List.replicate (a + b) v = List.replicate a v ++ List.replicate b v := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem array64_replicate_append (base : BitVec 64) (a b : Nat) (v : BitVec 64) :
    array64 base (List.replicate (a + b) v) =
      (array64 base (List.replicate a v) ⋆
        array64 (base + BitVec.ofNat 64 (8 * a)) (List.replicate b v)) := by
  rw [list_replicate_add_local, array64_append, List.length_replicate]

private theorem array64_zero_eq_bytes64 (base : BitVec 64) :
    ∀ (xs : List (BitVec 64)) {m : Mem 64},
      (bytes64 xs).length ≤ 2 ^ 64 →
      Eq ((bytes64 xs).At base) m → array64 base xs m
  | [], _, _, hm => by
    subst hm; unfold array64 bytes64; rw [List.flatMap_nil]
    exact emp_iff.mpr (list_At_nil_eq_empty base)
  | x :: xs, m, hlen, hm => by
    have h1 : bytes64 (x :: xs) = Int.toBytes 8 x.toInt ++ bytes64 xs := rfl
    rw [h1] at hm hlen
    have hlx : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 _
    rw [List.length_append] at hlen
    rw [eq_append_At base (Int.toBytes 8 x.toInt) (bytes64 xs) hlen, hlx] at hm
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
    refine sep_iff.mpr ⟨m1, m2, hu, hd, hm1,
      array64_zero_eq_bytes64 (base + 8#64) xs (by omega) hm2⟩

/-- A concrete 1,600-byte zero block `(bytes64 (List.replicate 200 0#64)).At rt` satisfies
`lkRtSlot rt` (ready for `lk_rt_init_sound`). -/
theorem lkRtSlot_of_zero200 (rt : BitVec 64) :
    lkRtSlot rt ((bytes64 (List.replicate 200 0#64)).At rt) := by
  have ha : array64 rt (List.replicate 200 0#64) ((bytes64 (List.replicate 200 0#64)).At rt) :=
    array64_zero_eq_bytes64 rt _ (by rw [bytes64_length, List.length_replicate]; decide) rfl
  have h1 := array64_replicate_append rt 1 199 0#64
  rw [show (200 : Nat) = 1 + 199 by decide, h1] at ha
  rw [show (199 : Nat) = 1 + 198 by decide, array64_replicate_append (rt + 8#64) 1 198 0#64,
    show rt + 8#64 + 8#64 = rt + 16#64 from by rw [BitVec.add_assoc]; rfl] at ha
  rw [show (198 : Nat) = 64 + 134 by decide, array64_replicate_append (rt + 16#64) 64 134 0#64,
    show rt + 16#64 + BitVec.ofNat 64 (8 * 64) = rt + 528#64 from by
      rw [BitVec.add_assoc]; rfl] at ha
  rw [show (134 : Nat) = 64 + 70 by decide, array64_replicate_append (rt + 528#64) 64 70 0#64,
    show rt + 528#64 + BitVec.ofNat 64 (8 * 64) = rt + 1040#64 from by
      rw [BitVec.add_assoc]; rfl] at ha
  rw [show (70 : Nat) = 64 + 6 by decide, array64_replicate_append (rt + 1040#64) 64 6 0#64,
    show rt + 1040#64 + BitVec.ofNat 64 (8 * 64) = rt + 1552#64 from by
      rw [BitVec.add_assoc]; rfl] at ha
  have hrep1 : ∀ p, array64 p (List.replicate 1 0#64) = cell64 p 0#64 := fun p => by
    simp [array64, sep_emp]
  have hrep6 : array64 (rt + 1552#64) (List.replicate 6 0#64) =
      (cell64 (rt + 1552#64) 0#64 ⋆ cell64 (rt + 1560#64) 0#64 ⋆ cell64 (rt + 1568#64) 0#64 ⋆
       cell64 (rt + 1576#64) 0#64 ⋆ cell64 (rt + 1584#64) 0#64 ⋆ cell64 (rt + 1592#64) 0#64) := by
    have h60 : rt + 1552#64 + 8#64 = rt + 1560#64 := by rw [BitVec.add_assoc]; rfl
    have h68 : rt + 1560#64 + 8#64 = rt + 1568#64 := by rw [BitVec.add_assoc]; rfl
    have h76 : rt + 1568#64 + 8#64 = rt + 1576#64 := by rw [BitVec.add_assoc]; rfl
    have h84 : rt + 1576#64 + 8#64 = rt + 1584#64 := by rw [BitVec.add_assoc]; rfl
    have h92 : rt + 1584#64 + 8#64 = rt + 1592#64 := by rw [BitVec.add_assoc]; rfl
    change (cell64 (rt + 1552#64) 0#64 ⋆
      (cell64 (rt + 1552#64 + 8#64) 0#64 ⋆
      (cell64 (rt + 1552#64 + 8#64 + 8#64) 0#64 ⋆
      (cell64 (rt + 1552#64 + 8#64 + 8#64 + 8#64) 0#64 ⋆
      (cell64 (rt + 1552#64 + 8#64 + 8#64 + 8#64 + 8#64) 0#64 ⋆
      (cell64 (rt + 1552#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 0#64 ⋆ emp)))))) = _
    rw [h60, h68, h76, h84, h92, sep_emp]
    funext m'; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hrep1, hrep1, hrep6] at ha
  refine ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, ?_⟩
  have hsplit : ((cell64 rt 0#64 ⋆ cell64 (rt + 8#64) 0#64 ⋆
      array64 (rt + 16#64) (List.replicate 64 0#64) ⋆
      array64 (rt + 528#64) (List.replicate 64 0#64) ⋆
      array64 (rt + 1040#64) (List.replicate 64 0#64)) ⋆
      (cell64 (rt + 1552#64) 0#64 ⋆ cell64 (rt + 1560#64) 0#64 ⋆
       cell64 (rt + 1568#64) 0#64 ⋆ cell64 (rt + 1576#64) 0#64 ⋆
       cell64 (rt + 1584#64) 0#64 ⋆ cell64 (rt + 1592#64) 0#64))
      ((bytes64 (List.replicate 200 0#64)).At rt) := by fperm ha
  have hms := sep_mono (P' := mheapSlot rt) (fun _ hx =>
    ⟨0#64, 0#64, List.replicate 64 0#64, List.replicate 64 0#64, List.replicate 64 0#64,
     by simp [mheapMaxRegions], by simp [mheapMaxRegions], by simp [mheapMaxRegions], hx⟩)
    hsplit
  fperm hms

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgWorldWitness
