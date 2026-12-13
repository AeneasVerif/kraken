/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: `Core/Level.lean` Certification (`ProofsCoreAlgLevel.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for
`Core/Level.lean`:
- `lk_list_len`, `lk_level_mk_one`, `lk_level_is_one`
- `lk_level_get_offset`, `lk_level_get_level_offset`
- `lk_level_is_explicit`, `lk_level_is_already_norm_cheap`, `lk_level_lookup_param`
- `lk_level_is_never_zero`, `lk_level_is_always_zero`, `lk_level_normalizes_to_zero`
- `lk_level_eq`, `lk_level_list_eq`, `lk_level_subsumes`, `lk_level_get_undef_param`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open scoped LeanQbe.T.FC

public section

/-! ## 1. Direct Memory Views (`lkListMemAt`, `lkLevelMemAt`) & Stack Array Helpers -/

theorem bv64_add_off0_l (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

theorem bv64_add_off1_l (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

theorem bv64_add_oth1 (p : BitVec 64) :
    p + 8#64 + ((1#8 : BitVec 8).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

theorem bv64_add_oth2 (p : BitVec 64) :
    p + 8#64 + ((2#8 : BitVec 8).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

theorem sep_eq_lift {P R0 F : Mem 64 → Prop} {mR m' : Mem 64}
    (h1 : (P ⋆ R0) mR) (h2 : (F ⋆ Eq mR) m') : (P ⋆ (R0 ⋆ F)) m' := by
  have h3 : (Eq mR ⋆ F) m' := sep_cast h2 (by ac_rfl)
  have h4 : ((P ⋆ R0) ⋆ F) m' := sep_mono (fun _ h => h ▸ h1) h3
  exact sep_cast h4 (by ac_rfl)

/-- Unconditional cached `hasMVar` and `hasParam` flags in `LkLevel.data`. -/
theorem lkLevel_data_hasMVar_hasParam (u : LkLevel) :
    lkLvlDataHasMVar u.data = u.structHasMVar ∧
    lkLvlDataHasParam u.data = u.structHasParam := by
  induction u with
  | zero => exact ⟨by decide, by decide⟩
  | mvar _ =>
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
  | param _ =>
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
  | succ u ih =>
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
    rw [ih.1, ih.2]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
  | max u v ihu ihv =>
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
    rw [ihu.1, ihu.2, ihv.1, ihv.2]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩
  | imax u v ihu ihv =>
    simp only [LkLevel.data, LkLevel.structHasMVar, LkLevel.structHasParam]
    rw [ihu.1, ihu.2, ihv.1, ihv.2]
    exact ⟨lkLvlDataHasMVar_mkData _ _ _ _, lkLvlDataHasParam_mkData _ _ _ _⟩

/-- Direct memory view of a `List α` encoded as Lean `List` ctors (`nil = 1`, `cons = tag 1`). -/
@[expose] def lkListMemAt {α : Type} (Elem : BitVec 64 → α → Prop) (m : Mem 64) :
    List α → BitVec 64 → Prop
  | [], p => p = 1#64
  | x :: xs, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (hp tp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆ cell64 (p + 16#64) tp ⋆ R) m ∧
      Elem hp x ∧ lkListMemAt Elem m xs tp

/-- Direct memory view of `LkLevel` parameterized by `NatAt`. -/
@[expose] def lkLevelMemAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    LkLevel → BitVec 64 → Prop
  | .zero, p => p = 1#64
  | .succ u, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (up : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkLevel.succ u).data ⋆ R) m ∧
      lkLevelMemAt NatAt m u up
  | .max u v, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (up vp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 2#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆
        cell64 (p + 24#64) (LkLevel.max u v).data ⋆ R) m ∧
      lkLevelMemAt NatAt m u up ∧ lkLevelMemAt NatAt m v vp
  | .imax u v, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (up vp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 3#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆
        cell64 (p + 24#64) (LkLevel.imax u v).data ⋆ R) m ∧
      lkLevelMemAt NatAt m u up ∧ lkLevelMemAt NatAt m v vp
  | .param n, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 4#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.param n).data ⋆ R) m ∧
      lkNameMemAt NatAt m n np
  | .mvar n, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 5#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkLevel.mvar n).data ⋆ R) m ∧
      lkNameMemAt NatAt m n np

/-- Functional determinism of `lkLevelMemAt` (follows from `TwoZone` canonical pointer sharing). -/
@[expose] def LkLevelMemDet (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) : Prop :=
  ∀ p u1 u2, lkLevelMemAt NatAt m u1 p → lkLevelMemAt NatAt m u2 p → u1 = u2

/-- Cheap already-normalized check matching `lk_level_is_already_norm_cheap`. -/
@[expose] def lkLevelIsAlreadyNormCheap : LkLevel → Bool
  | .zero => true
  | .param _ => true
  | .mvar _ => true
  | .succ u => lkLevelIsAlreadyNormCheap u
  | .max _ _ => false
  | .imax _ _ => false

/-- Structural node count of `LkLevel` (termination measure for worklist DFS loops). -/
@[expose] def lkLevelSize : LkLevel → Nat
  | .zero => 1
  | .param _ => 1
  | .mvar _ => 1
  | .succ u => lkLevelSize u + 1
  | .max u v => lkLevelSize u + lkLevelSize v + 1
  | .imax u v => lkLevelSize u + lkLevelSize v + 1

theorem lkLevelSize_pos (u : LkLevel) : 0 < lkLevelSize u := by
  cases u <;> simp [lkLevelSize]

abbrev lkLevelTag : LkLevel → BitVec 32
  | .zero => 0#32
  | .succ _ => 1#32
  | .max _ _ => 2#32
  | .imax _ _ => 3#32
  | .param _ => 4#32
  | .mvar _ => 5#32

theorem lkLevelMemAt_tag {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {u : LkLevel} {p : BitVec 64} (h : lkLevelMemAt NatAt m u p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (lkLevelTag u, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  dsimp only [lkObjTagSpec]
  cases u with
  | zero =>
    subst h
    have hsc : isTaggedScalar 1#64 = true := by decide
    rw [ite_eq_left hsc]; exact hQ
  | succ _ =>
    rcases h with ⟨hns, hdr, up, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) _ ⋆ R, by sep_ac hm, ?_⟩
    rw [htag]; exact hQ
  | max _ _ =>
    rcases h with ⟨hns, hdr, up, vp, R, htag, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆ R,
      by sep_ac hm, ?_⟩
    rw [htag]; exact hQ
  | imax _ _ =>
    rcases h with ⟨hns, hdr, up, vp, R, htag, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆ R,
      by sep_ac hm, ?_⟩
    rw [htag]; exact hQ
  | param _ =>
    rcases h with ⟨hns, hdr, np, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _ ⋆ R, by sep_ac hm, ?_⟩
    rw [htag]; exact hQ
  | mvar _ =>
    rcases h with ⟨hns, hdr, np, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _ ⋆ R, by sep_ac hm, ?_⟩
    rw [htag]; exact hQ

theorem lkLevelMemAt_data {NatAt : BitVec 64 → Nat → Prop} {m : Mem 64}
    {u : LkLevel} {p : BitVec 64} (h : lkLevelMemAt NatAt m u p)
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (u.data, ()) m) :
    lkLevelDataSpec (p, ()) m Q X := by
  dsimp only [lkLevelDataSpec]
  cases u with
  | zero =>
    subst h
    have hsc : isTaggedScalar 1#64 = true := by decide
    rw [ite_eq_left hsc]
    have hd : LkLevel.zero.data = 2221#64 := by decide
    rwa [hd] at hQ
  | succ u' =>
    rcases h with ⟨hns, hdr, up, R, _, hoth, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, (LkLevel.succ u').data, cell64 (p + 8#64) up ⋆ R, ?_, hQ⟩
    rw [hoth, bv64_add_oth1]; sep_ac hm
  | max u1 u2 =>
    rcases h with ⟨hns, hdr, up, vp, R, _, hoth, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, (LkLevel.max u1 u2).data, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R,
      ?_, hQ⟩
    rw [hoth, bv64_add_oth2]; sep_ac hm
  | imax u1 u2 =>
    rcases h with ⟨hns, hdr, up, vp, R, _, hoth, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, (LkLevel.imax u1 u2).data, cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R,
      ?_, hQ⟩
    rw [hoth, bv64_add_oth2]; sep_ac hm
  | param n =>
    rcases h with ⟨hns, hdr, np, R, _, hoth, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, (LkLevel.param n).data, cell64 (p + 8#64) np ⋆ R, ?_, hQ⟩
    rw [hoth, bv64_add_oth1]; sep_ac hm
  | mvar n =>
    rcases h with ⟨hns, hdr, np, R, _, hoth, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, (LkLevel.mvar n).data, cell64 (p + 8#64) np ⋆ R, ?_, hQ⟩
    rw [hoth, bv64_add_oth1]; sep_ac hm

theorem lkLevelMemAt_lift {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {u : LkLevel} {p : BitVec 64}
    (hu : lkLevelMemAt NatAt mR u p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (lkLevelTag u, ()) m') :
    lkObjTagSpec (p, ()) m' Q X := by
  dsimp only [lkObjTagSpec]
  cases u with
  | zero =>
    subst hu; rw [ite_eq_left (by decide)]; exact hQ
  | succ _ =>
    rcases hu with ⟨hns, hdr, up, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) _ ⋆ R)) mR := sep_cast hm (by ac_rfl)
    refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
    rw [htag]; exact hQ
  | max _ _ =>
    rcases hu with ⟨hns, hdr, up, vp, R, htag, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆ R)) mR :=
      sep_cast hm (by ac_rfl)
    refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
    rw [htag]; exact hQ
  | imax _ _ =>
    rcases hu with ⟨hns, hdr, up, vp, R, htag, _, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ cell64 (p + 24#64) _ ⋆ R)) mR :=
      sep_cast hm (by ac_rfl)
    refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
    rw [htag]; exact hQ
  | param _ =>
    rcases hu with ⟨hns, hdr, np, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _ ⋆ R)) mR := sep_cast hm (by ac_rfl)
    refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
    rw [htag]; exact hQ
  | mvar _ =>
    rcases hu with ⟨hns, hdr, np, R, htag, _, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _ ⋆ R)) mR := sep_cast hm (by ac_rfl)
    refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
    rw [htag]; exact hQ

theorem lkLevelMemAt_data_lift {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') {u : LkLevel} {p : BitVec 64}
    (hu : lkLevelMemAt NatAt mR u p)
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (u.data, ()) m') :
    lkLevelDataSpec (p, ()) m' Q X := by
  dsimp only [lkLevelDataSpec]
  cases u with
  | zero =>
    subst hu; rw [ite_eq_left (by decide)]
    have hd : LkLevel.zero.data = 2221#64 := by decide
    rwa [hd] at hQ
  | succ u' =>
    rcases hu with ⟨hns, hdr, up, R, _, hoth, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 16#64) (LkLevel.succ u').data) ⋆
        (cell64 (p + 8#64) up ⋆ R)) mR := sep_cast hm (by ac_rfl)
    have hm2 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 16#64) (LkLevel.succ u').data ⋆
        ((cell64 (p + 8#64) up ⋆ R) ⋆ F)) m' := sep_cast (sep_eq_lift hm1 hF) (by ac_rfl)
    refine ⟨hdr, (LkLevel.succ u').data, (cell64 (p + 8#64) up ⋆ R) ⋆ F, ?_, hQ⟩
    rw [hoth, bv64_add_oth1]; exact hm2
  | max u1 u2 =>
    rcases hu with ⟨hns, hdr, up, vp, R, _, hoth, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 24#64) (LkLevel.max u1 u2).data) ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R)) mR := sep_cast hm (by ac_rfl)
    have hm2 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 24#64) (LkLevel.max u1 u2).data ⋆
        ((cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R) ⋆ F)) m' :=
      sep_cast (sep_eq_lift hm1 hF) (by ac_rfl)
    refine ⟨hdr, (LkLevel.max u1 u2).data,
      (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R) ⋆ F, ?_, hQ⟩
    rw [hoth, bv64_add_oth2]; exact hm2
  | imax u1 u2 =>
    rcases hu with ⟨hns, hdr, up, vp, R, _, hoth, hm, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 24#64) (LkLevel.imax u1 u2).data) ⋆
        (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R)) mR := sep_cast hm (by ac_rfl)
    have hm2 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 24#64) (LkLevel.imax u1 u2).data ⋆
        ((cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R) ⋆ F)) m' :=
      sep_cast (sep_eq_lift hm1 hF) (by ac_rfl)
    refine ⟨hdr, (LkLevel.imax u1 u2).data,
      (cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) vp ⋆ R) ⋆ F, ?_, hQ⟩
    rw [hoth, bv64_add_oth2]; exact hm2
  | param n =>
    rcases hu with ⟨hns, hdr, np, R, _, hoth, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 16#64) (LkLevel.param n).data) ⋆
        (cell64 (p + 8#64) np ⋆ R)) mR := sep_cast hm (by ac_rfl)
    have hm2 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 16#64) (LkLevel.param n).data ⋆
        ((cell64 (p + 8#64) np ⋆ R) ⋆ F)) m' := sep_cast (sep_eq_lift hm1 hF) (by ac_rfl)
    refine ⟨hdr, (LkLevel.param n).data, (cell64 (p + 8#64) np ⋆ R) ⋆ F, ?_, hQ⟩
    rw [hoth, bv64_add_oth1]; exact hm2
  | mvar n =>
    rcases hu with ⟨hns, hdr, np, R, _, hoth, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 16#64) (LkLevel.mvar n).data) ⋆
        (cell64 (p + 8#64) np ⋆ R)) mR := sep_cast hm (by ac_rfl)
    have hm2 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 16#64) (LkLevel.mvar n).data ⋆
        ((cell64 (p + 8#64) np ⋆ R) ⋆ F)) m' := sep_cast (sep_eq_lift hm1 hF) (by ac_rfl)
    refine ⟨hdr, (LkLevel.mvar n).data, (cell64 (p + 8#64) np ⋆ R) ⋆ F, ?_, hQ⟩
    rw [hoth, bv64_add_oth1]; exact hm2

/-! ### `bytes64` Growable-Stack Lemmas -/

theorem bytes64_append (xs ys : List (BitVec 64)) :
    bytes64 (xs ++ ys) = bytes64 xs ++ bytes64 ys := by
  simp [bytes64, List.flatMap_append]

theorem bytes64_singleton (x : BitVec 64) :
    bytes64 [x] = Int.toBytes 8 x.toInt := by
  simp [bytes64]

theorem bytes_to_region_sep {a : BitVec 64} {bs : List UInt8} {n : Nat}
    {A B : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = n) (h : (A ⋆ bytes a bs ⋆ B) m) :
    (A ⋆ region a n ⋆ B) m := by
  have h1 : (bytes a bs ⋆ (A ⋆ B)) m := sep_cast h (by ac_rfl)
  have h2 : (region a n ⋆ (A ⋆ B)) m := sep_mono (fun _ hb => hlen ▸ bytes_to_region hb) h1
  exact sep_cast h2 (by ac_rfl)

theorem list_exists_snoc {α : Type} :
    ∀ {xs : List α}, xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
    let ⟨init, last, heq⟩ := list_exists_snoc (xs := y :: rest) (by simp)
    ⟨x :: init, last, by simp [heq]⟩

theorem region_sep_unpack {a : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region a n ⋆ F) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ F) m := by
  obtain ⟨bs, h1⟩ := sep_ex_l.mp h
  obtain ⟨hlen, h2⟩ := sep_pure_l.mp h1
  exact ⟨bs, hlen, sep_mono (P' := bytes a bs) (fun _ hx => hx.symm) h2⟩

theorem bytes8_to_cell64 {a : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (hl : bs.length = 8) (h : bytes a bs m) : ∃ v : BitVec 64, cell64 a v m := by
  have hr : region a 8 m := hl ▸ bytes_to_region h
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) hr
  exact ⟨v, hv⟩

theorem cell64_eq_bytes (a v : BitVec 64) :
    cell64 a v = bytes a (Int.toBytes 8 v.toInt) := rfl

theorem bytes_u64_push_split {stk : BitVec 64} {xs : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (htail : 8 ≤ tail.length) (hfit : 8 * xs.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 xs ++ tail) ⋆ F) m) :
    ∃ v0 : BitVec 64,
      (cell64 (stk + BitVec.ofNat 64 (8 * xs.length)) v0 ⋆
        (bytes stk (bytes64 xs) ⋆
         bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) (tail.drop 8) ⋆ F)) m := by
  have hlen1 : (bytes64 xs).length = 8 * xs.length := bytes64_length xs
  have hlen_tot : (bytes64 xs ++ tail).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlen1]; omega
  rw [bytes_append_split stk (bytes64 xs) tail (8 * xs.length) hlen1 hlen_tot] at hm
  rw [bytes_prefix (stk + BitVec.ofNat 64 (8 * xs.length)) tail 8 htail (by omega)] at hm
  have hadd : stk + BitVec.ofNat 64 (8 * xs.length) + BitVec.ofNat 64 8 =
      stk + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
  rw [hadd] at hm
  have hhm : (bytes (stk + BitVec.ofNat 64 (8 * xs.length)) (tail.take 8) ⋆
      (bytes stk (bytes64 xs) ⋆
        bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) (tail.drop 8) ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  exact sep_ex_l.mp (sep_mono (fun _ h => bytes8_to_cell64 (List.length_take_of_le htail) h) hhm)

theorem bytes_u64_push_merge {stk x : BitVec 64} {xs : List (BitVec 64)}
    {tail' : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * (xs.length + 1) + tail'.length ≤ 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (8 * xs.length)) x ⋆
        (bytes stk (bytes64 xs) ⋆
         bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) tail' ⋆ F)) m) :
    (bytes stk (bytes64 (xs ++ [x]) ++ tail') ⋆ F) m := by
  have hlen1 : (bytes64 xs).length = 8 * xs.length := bytes64_length xs
  have hlenx : (Int.toBytes 8 x.toInt).length = 8 := Int.toBytes_length 8 x.toInt
  have hlen2 : (bytes64 (xs ++ [x])).length = 8 * (xs.length + 1) := by
    rw [bytes64_length, List.length_append, List.length_singleton]
  rw [cell64_eq_bytes] at hm
  have hm1 : ((bytes stk (bytes64 xs) ⋆
      bytes (stk + BitVec.ofNat 64 (8 * xs.length)) (Int.toBytes 8 x.toInt)) ⋆
      (bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) tail' ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hm2 : (bytes stk (bytes64 (xs ++ [x])) ⋆
      (bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) tail' ⋆ F)) m :=
    sep_mono (P' := bytes stk (bytes64 (xs ++ [x]))) (fun _ h => by
      rw [bytes64_append, bytes64_singleton]
      exact bytes_append_imp_len stk (bytes64 xs) (Int.toBytes 8 x.toInt) (8 * xs.length)
        hlen1 (by omega) _ h) hm1
  have hm3 : ((bytes stk (bytes64 (xs ++ [x])) ⋆
      bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) tail') ⋆ F) m :=
    sep_cast hm2 (by ac_rfl)
  exact sep_mono (P' := bytes stk (bytes64 (xs ++ [x]) ++ tail')) (fun _ h =>
    bytes_append_imp_len stk (bytes64 (xs ++ [x])) tail' (8 * (xs.length + 1))
      hlen2 (by omega) _ h) hm3

theorem bytes_u64_pop_split {stk x : BitVec 64} {xs : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * (xs.length + 1) + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (xs ++ [x]) ++ tail) ⋆ F) m) :
    (cell64 (stk + BitVec.ofNat 64 (8 * xs.length)) x ⋆
      (bytes stk (bytes64 xs) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) tail ⋆ F)) m := by
  have hlen1 : (bytes64 xs).length = 8 * xs.length := bytes64_length xs
  have hlen2 : (bytes64 (xs ++ [x])).length = 8 * (xs.length + 1) := by
    rw [bytes64_length, List.length_append, List.length_singleton]
  have hlen_tot : (bytes64 (xs ++ [x]) ++ tail).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlen2]; omega
  rw [bytes_append_split stk (bytes64 (xs ++ [x])) tail (8 * (xs.length + 1)) hlen2 hlen_tot] at hm
  rw [bytes64_append, bytes64_singleton] at hm
  have hlen_x : (bytes64 xs ++ Int.toBytes 8 x.toInt).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlen1, Int.toBytes_length]; omega
  rw [bytes_append_split stk (bytes64 xs) (Int.toBytes 8 x.toInt) (8 * xs.length) hlen1 hlen_x]
    at hm
  rw [← cell64_eq_bytes] at hm
  exact sep_cast hm (by ac_rfl)

theorem bytes_u64_pop_merge {stk x : BitVec 64} {xs : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : 8 * (xs.length + 1) + tail.length ≤ 2 ^ 64)
    (hm : (cell64 (stk + BitVec.ofNat 64 (8 * xs.length)) x ⋆
      (bytes stk (bytes64 xs) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (xs.length + 1))) tail ⋆ F)) m) :
    (bytes stk (bytes64 xs ++ (Int.toBytes 8 x.toInt ++ tail)) ⋆ F) m := by
  have h1 := bytes_u64_push_merge hfit hm
  rwa [bytes64_append, bytes64_singleton, List.append_assoc] at h1

theorem bytes_u64_realloc_eq {xs : List (BitVec 64)} {tail bs' : List UInt8}
    {oldCap newSz : Nat}
    (hpre : bs'.take (min oldCap newSz) = (bytes64 xs ++ tail).take (min oldCap newSz))
    (hle1 : 8 * xs.length ≤ oldCap) (hle2 : 8 * xs.length ≤ newSz) :
    bs' = bytes64 xs ++ bs'.drop (8 * xs.length) := by
  have hle : 8 * xs.length ≤ min oldCap newSz := Nat.le_min.mpr ⟨hle1, hle2⟩
  have htake : bs'.take (8 * xs.length) = bytes64 xs := by
    have h1 := congrArg (List.take (8 * xs.length)) hpre
    rw [List.take_take, List.take_take, Nat.min_eq_left hle] at h1
    rw [h1, List.take_append_of_le_length (by rw [bytes64_length]; exact Nat.le_refl _),
      show 8 * xs.length = (bytes64 xs).length from (bytes64_length xs).symm, List.take_length]
  conv => lhs; rw [← List.take_append_drop (8 * xs.length) bs']
  rw [htake]

theorem bv64_mul8_eq (k : BitVec 64) (_h : k.toNat < 2 ^ 61) :
    k * (8 : BitVec 64) = BitVec.ofNat 64 (8 * k.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm k.toNat 8]

theorem lkStackFreeSpec {rt stk : BitVec 64} {regs : List RegionEntry} {live0 : AllocMap}
    {rawCap : Nat} {bs : List UInt8} {mR m2 : Mem 64} {Q : Post []} {X : XPost}
    (hstk0 : stk ≠ 0#64) (hlive : live0 stk = none) (hlenBs : bs.length = rawCap)
    (hm2 : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ bytes stk bs ⋆ Eq mR) m2)
    (hCont : ∀ regs' m3, SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m3 → Q () m3) :
    c0MheapFreeSpec (rt, stk, ()) m2 Q X := by
  dsimp only [c0MheapFreeSpec]
  refine ⟨regs, AllocMap.insert live0 stk rawCap, Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  have hliveStk : (AllocMap.insert live0 stk rawCap) stk = some rawCap := by simp [AllocMap.insert]
  have heraseStk : (AllocMap.insert live0 stk rawCap).erase stk = live0 := by
    funext p; unfold AllocMap.erase AllocMap.insert
    by_cases hp : p = stk
    · subst hp; simp [hlive]
    · simp [hp]
  refine ⟨rawCap, hliveStk, bytes_to_region_sep hlenBs hm2, fun regs' m3 hgeom' hm3 => ?_⟩
  rw [heraseStk] at hm3; exact hCont regs' m3 hgeom' hm3

theorem lkStackPopPrep {α : Type} {rt stk top : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List (BitVec 64 × α)} {tail : List UInt8}
    {mR m2 : Mem 64}
    (htopZ : top ≠ 0#64) (hstlen : st.length = top.toNat) (htopLt61 : top.toNat < 2 ^ 61)
    (htotLen : 8 * st.length + tail.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm2 : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ Eq mR) m2) :
    ∃ (stInit : List (BitVec 64 × α)) (pLast : BitVec 64) (lLast : α),
      st = stInit ++ [(pLast, lLast)] ∧
      (top - 1#64).toNat = stInit.length ∧
      stk + ((top - 1#64) * (8 : BitVec 64)) =
        stk + BitVec.ofNat 64 (8 * (stInit.map Prod.fst).length) ∧
      8 * stInit.length + (Int.toBytes 8 pLast.toInt ++ tail).length = rawCap ∧
      (cell64 (stk + BitVec.ofNat 64 (8 * (stInit.map Prod.fst).length)) pLast ⋆
        (bytes stk (bytes64 (stInit.map Prod.fst)) ⋆
         bytes (stk + BitVec.ofNat 64 (8 * ((stInit.map Prod.fst).length + 1))) tail ⋆
         (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m2 ∧
      (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
        bytes stk (bytes64 (stInit.map Prod.fst) ++ (Int.toBytes 8 pLast.toInt ++ tail)) ⋆
        Eq mR) m2 := by
  have htopPos : 0 < top.toNat := by
    cases Nat.eq_zero_or_pos top.toNat with
    | inl h0 => exact absurd (BitVec.eq_of_toNat_eq h0) htopZ
    | inr hp => exact hp
  have hstNe : st ≠ [] := fun h => by subst h; simp at hstlen; omega
  obtain ⟨stInit, ⟨pLast, lLast⟩, hstEq⟩ := list_exists_snoc hstNe
  subst hstEq
  have hinitLen : stInit.length = top.toNat - 1 := by
    simp only [List.length_append, List.length_singleton] at hstlen; omega
  have htopSub : (top - 1#64).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  have haddr : stk + ((top - 1#64) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (stInit.map Prod.fst).length) := by
    rw [bv64_mul8_eq (top - 1#64) (by rw [htopSub]; omega), htopSub, List.length_map]
  have hm2_st : (bytes stk (bytes64 ((stInit.map Prod.fst) ++ [pLast]) ++ tail) ⋆
      (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)) m2 := by
    have h1 : (bytes stk (bytes64 ((stInit ++ [(pLast, lLast)]).map Prod.fst) ++ tail) ⋆
        (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)) m2 :=
      sep_cast hm2 (by ac_rfl)
    simpa [List.map_append] using h1
  have hfit' : 8 * (stInit.map Prod.fst).length + 8 + tail.length ≤ 2 ^ 64 := by
    rw [List.length_map]; simp only [List.length_append, List.length_singleton] at htotLen; omega
  have hm2_pop := bytes_u64_pop_split (stk := stk) (x := pLast) (xs := stInit.map Prod.fst)
    (tail := tail) (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by omega) hm2_st
  have hpopMem := bytes_u64_pop_merge (stk := stk) (x := pLast) (xs := stInit.map Prod.fst)
    (tail := tail) (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by omega) hm2_pop
  refine ⟨stInit, pLast, lLast, rfl, htopSub, haddr, ?_, hm2_pop, sep_cast hpopMem (by ac_rfl)⟩
  rw [List.length_append, Int.toBytes_length]
  simp only [List.length_append, List.length_singleton] at htotLen; omega

theorem lkStackReallocArith {cap : BitVec 64} (hcapPos : 0 < cap.toNat)
    (hcapLe : cap.toNat ≤ 0x02000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧
    (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat = 8 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) <<< (3 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hule : (cap <<< (1 : BitVec 64)).ule cap = false := by
    apply Bool.eq_false_iff.mpr; unfold BitVec.ule; rw [hncap]; simp; omega
  have hnewSz : ((cap <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat = 8 * (2 * cap.toNat) := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (3 : BitVec 64).toNat = 3 from rfl,
      hncap, Nat.shiftLeft_eq, Nat.mul_comm _ 8, Nat.mod_eq_of_lt (by omega)]
  have hne : (cap <<< (1 : BitVec 64)) <<< (3 : BitVec 64) ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h; rw [hnewSz] at ht
    change 8 * (2 * cap.toNat) = 0 at ht; omega
  exact ⟨hncap, hule, hnewSz, hne⟩

theorem lkStackReallocFinish {rt stk np cap : BitVec 64} {regs' : List RegionEntry}
    {live0 : AllocMap} {rawCap newCap : Nat} {xs : List (BitVec 64)} {tail bs' : List UInt8}
    {mR m3 : Mem 64}
    (hlive : live0 stk = none) (hxle : 8 * xs.length ≤ rawCap)
    (hnewSz : ((cap <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat = 8 * (2 * cap.toNat))
    (hxle2 : xs.length ≤ cap.toNat)
    (hnewLe : ((cap <<< (OfNat.ofNat 1 : BitVec 64)) <<< (OfNat.ofNat 3 : BitVec 64)).toNat ≤
      newCap)
    (hbsLen' : bs'.length = newCap)
    (hlive' : (AllocMap.insert live0 stk rawCap).erase stk np = none)
    (hpre' : bs'.take (min rawCap
      ((cap <<< (OfNat.ofNat 1 : BitVec 64)) <<< (OfNat.ofNat 3 : BitVec 64)).toNat) =
      (bytes64 xs ++ tail).take (min rawCap
      ((cap <<< (OfNat.ofNat 1 : BitVec 64)) <<< (OfNat.ofNat 3 : BitVec 64)).toNat))
    (hm3 : (MultiHeapInv rt regs'
      (((AllocMap.insert live0 stk rawCap).erase stk).insert np newCap) ⋆
      bytes np bs' ⋆ Eq mR) m3) :
    live0 np = none ∧ 8 * (2 * cap.toNat) ≤ newCap ∧
    8 * xs.length + (bs'.drop (8 * xs.length)).length = newCap ∧
    (MultiHeapInv rt regs' (AllocMap.insert live0 np newCap) ⋆
      bytes np (bytes64 xs ++ bs'.drop (8 * xs.length)) ⋆ Eq mR) m3 := by
  have heraseStk : (AllocMap.insert live0 stk rawCap).erase stk = live0 := by
    funext p; unfold AllocMap.erase AllocMap.insert
    by_cases hp : p = stk
    · subst hp; simp [hlive]
    · simp [hp]
  rw [heraseStk] at hlive' hm3
  have hnewLe' : 8 * (2 * cap.toNat) ≤ newCap := by
    change ((cap <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat ≤ newCap at hnewLe
    rwa [hnewSz] at hnewLe
  have hbsEq : bs' = bytes64 xs ++ bs'.drop (8 * xs.length) :=
    bytes_u64_realloc_eq hpre' hxle
      (by change _ ≤ ((cap <<< (1 : BitVec 64)) <<< (3 : BitVec 64)).toNat; rw [hnewSz]; omega)
  refine ⟨hlive', hnewLe', by rw [List.length_drop, hbsLen']; omega, ?_⟩
  rw [← hbsEq]; exact hm3

theorem lkCtorGet0_bin_lift {cur ap bp d : BitVec 64} {hdr : LeanObjHdr}
    {R F : Mem 64 → Prop} {mR m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcell : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) ap ⋆
      cell64 (cur + 16#64) bp ⋆ cell64 (cur + 24#64) d ⋆ R) mR)
    (hF : (F ⋆ Eq mR) m') (hQ : Q (ap, ()) m') :
    lkCtorGetSpec (cur, (0 : BitVec 32), ()) m' Q X := by
  dsimp only [lkCtorGetSpec]
  have h1 : (cell64 (cur + 8#64) ap ⋆ (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 16#64) bp ⋆ cell64 (cur + 24#64) d ⋆ R)) mR := sep_cast hcell (by ac_rfl)
  exact ⟨ap, _, by rw [bv64_add_off0_l]; exact sep_eq_lift h1 hF, hQ⟩

theorem lkCtorGet1_bin_lift {cur ap bp d : BitVec 64} {hdr : LeanObjHdr}
    {R F : Mem 64 → Prop} {mR m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hcell : (LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) ap ⋆
      cell64 (cur + 16#64) bp ⋆ cell64 (cur + 24#64) d ⋆ R) mR)
    (hF : (F ⋆ Eq mR) m') (hQ : Q (bp, ()) m') :
    lkCtorGetSpec (cur, (1 : BitVec 32), ()) m' Q X := by
  dsimp only [lkCtorGetSpec]
  have h1 : (cell64 (cur + 16#64) bp ⋆ (LeanObjHdr.bytesRep.atPtr cur hdr ⋆
      cell64 (cur + 8#64) ap ⋆ cell64 (cur + 24#64) d ⋆ R)) mR := sep_cast hcell (by ac_rfl)
  exact ⟨bp, _, by rw [bv64_add_off1_l]; exact sep_eq_lift h1 hF, hQ⟩

theorem lkStackPushPrep {α : Type} {rt stk top : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List (BitVec 64 × α)} {tail : List UInt8}
    {mR m3 : Mem 64}
    (hstlen : st.length = top.toNat) (htopLt61 : top.toNat < 2 ^ 61)
    (htail8 : 8 ≤ tail.length) (htotLen : 8 * st.length + tail.length = rawCap)
    (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm3 : (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ Eq mR) m3) :
    ∃ v0 : BitVec 64,
      stk + (top * (8 : BitVec 64)) = stk + BitVec.ofNat 64 (8 * (st.map Prod.fst).length) ∧
      (cell64 (stk + BitVec.ofNat 64 (8 * (st.map Prod.fst).length)) v0 ⋆
        (bytes stk (bytes64 (st.map Prod.fst)) ⋆
         bytes (stk + BitVec.ofNat 64 (8 * ((st.map Prod.fst).length + 1))) (tail.drop 8) ⋆
         (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m3 := by
  obtain ⟨v0, hsp⟩ := bytes_u64_push_split (stk := stk) (xs := st.map Prod.fst) (tail := tail)
    (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    htail8 (by rw [List.length_map]; omega) (sep_cast hm3 (by ac_rfl))
  refine ⟨v0, ?_, hsp⟩
  rw [bv64_mul8_eq top htopLt61, ← hstlen, List.length_map]

theorem lkStackPushFinish {α : Type} {rt stk bp : BitVec 64} {b : α} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List (BitVec 64 × α)} {tail : List UInt8}
    {mR m4 : Mem 64}
    (htail8 : 8 ≤ tail.length) (htotLen : 8 * st.length + tail.length = rawCap)
    (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hm4 : (cell64 (stk + BitVec.ofNat 64 (8 * (st.map Prod.fst).length)) bp ⋆
      (bytes stk (bytes64 (st.map Prod.fst)) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * ((st.map Prod.fst).length + 1))) (tail.drop 8) ⋆
       (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m4) :
    (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 ((st ++ [(bp, b)]).map Prod.fst) ++ tail.drop 8) ⋆ Eq mR) m4 := by
  have hm := bytes_u64_push_merge (stk := stk) (x := bp) (xs := st.map Prod.fst)
    (tail' := tail.drop 8)
    (F := MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR)
    (by rw [List.length_map, List.length_drop]; omega) hm4
  simpa [List.map_append] using (sep_cast hm (by ac_rfl) :
    (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (st.map Prod.fst ++ [bp]) ++ tail.drop 8) ⋆ Eq mR) m4)

/-! ## 2. Non-Allocating `List` & `Level` WP Proofs -/

@[expose] def lkListLenSpec : Spec [i64] [i64] :=
  fun (l, ()) m Q _ =>
    ∃ (α : Type) (Elem : BitVec 64 → α → Prop) (xs : List α),
      xs.length < 2 ^ 64 ∧ lkListMemAt Elem m xs l ∧
      Q (BitVec.ofNat 64 xs.length, ()) m

theorem lk_list_len_wp (Γ : Env) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkListLenSpec xs m Q X → Func.wp Γ lk_list_len.body xs m Q X := by
  dsimp [lk_list_len]; rintro ⟨l0, ⟨⟩⟩ m Q X ⟨α, Elem, xs0, hfit, hmem0, hQ0⟩
  unfold Func.wp lk_list_len_body
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List α)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.length)
    (fun s => lkListMemAt Elem m s.2.2 s.1 ∧ s.2.1.toNat + s.2.2.length = xs0.length)
    (fun _ => Eq m) emp
    (fun _L hL => hL (l0, 0#64, xs0) m ⟨hmem0, by simp⟩ (by rw [sep_emp]))
    fun _L ⟨cur, n, xs⟩ m1 ⟨hmem, hsum⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hmem hsum ⊢
  cases xs with
  | nil =>
    subst hmem
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hneq : n = BitVec.ofNat 64 xs0.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; simp at hsum; exact hsum
    rw [← hneq] at hQ0; clear ih; sym => fsteps
  | cons x rest =>
    rcases hmem with ⟨hns, hdr, hp, tp, R, _, hcell, _, hrest⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨tp, LeanObjHdr.bytesRep.atPtr cur hdr ⋆ cell64 (cur + 8#64) hp ⋆ R,
          by rw [bv64_add_off1_l]; sep_ac hcell, ?_⟩
        have hn1 : (n + 1#64).toNat = n.toNat + 1 := by
          have hl : (x :: rest).length = rest.length + 1 := rfl
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hsum' : (n + 1#64).toNat + rest.length = xs0.length := by
          have hl : (x :: rest).length = rest.length + 1 := rfl
          rw [hn1]; omega
        exact ih (tp, n + 1#64, rest) m (by simp) ⟨hrest, hsum'⟩ (by rw [sep_emp])

@[expose] def lkLevelMkOneSpec : Spec [i64] [i64] :=
  fun (rt, ()) m Q X => lkLevelMkSuccSpec (rt, 1#64, ()) m Q X

theorem lk_level_mk_one_wp (Γ : Env)
    (hSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccSpec) :
    ∀ xs m Q X, lkLevelMkOneSpec xs m Q X → Func.wp Γ lk_level_mk_one.body xs m Q X := by
  dsimp [lk_level_mk_one]; rintro ⟨rt, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_level_mk_one_body; dsimp only [lkLevelMkOneSpec] at hspec
  apply wp_call_of_spec; apply hSucc; exact hspec

@[expose] def lkLevelIsOneSpec : Spec [i64] [i32] :=
  fun (u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel),
      lkLevelMemAt NatAt m lu u ∧
      Q (if lu == .succ .zero then 1#32 else 0#32, ()) m

private theorem lkLevel_beq_one_false {lu : LkLevel}
    (hne : lu ≠ .succ .zero) : (lu == .succ .zero) = false :=
  beq_false_of_ne hne

theorem lk_level_is_one_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelIsOneSpec xs m Q X → Func.wp Γ lk_level_is_one.body xs m Q X := by
  dsimp [lk_level_is_one]; rintro ⟨u, ⟨⟩⟩ m Q X ⟨NatAt, lu, hu, hQ⟩
  unfold Func.wp lk_level_is_one_body
  cases lu with
  | zero =>
    subst hu
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    rw [lkLevel_beq_one_false (by intro h; cases h)] at hQ
    simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    sym => fsteps
  | succ u' =>
    have hu_full : lkLevelMemAt NatAt m (.succ u') u := hu
    rcases hu with ⟨hns, hdr, up, R, _, _, hm, hu'⟩
    have hand := (isTaggedScalar_false_iff_and1_eq u).mp hns
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hu_full ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨up, LeanObjHdr.bytesRep.atPtr u hdr ⋆
              cell64 (u + 16#64) (LkLevel.succ u').data ⋆ R,
              by rw [bv64_add_off0_l]; sep_ac hm, ?_⟩
            cases u' with
            | zero =>
              subst hu'
              simp only [beq_self_eq_true, ↓reduceIte] at hQ
              sym => fsteps
            | succ _ | max _ _ | imax _ _ | param _ | mvar _ =>
              have hne : up ≠ 1#64 := fun heq => by
                subst heq; exact absurd hu'.1 (by decide)
              rw [lkLevel_beq_one_false (by intro h; cases h)] at hQ
              simp only [Bool.false_eq_true, ↓reduceIte] at hQ
              sym => fsteps
  | max _ _ | imax _ _ | param _ | mvar _ =>
    have hu_full := hu
    have hand := (isTaggedScalar_false_iff_and1_eq u).mp hu.1
    rw [lkLevel_beq_one_false (by intro h; cases h)] at hQ
    simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hu_full ?_
        sym => fsteps

@[expose] def lkLevelGetOffsetSpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel),
      lu.getOffset < 2 ^ 64 ∧ lkLevelMemAt NatAt m lu u ∧
      Q (BitVec.ofNat 64 lu.getOffset, ()) m

theorem lk_level_get_offset_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelGetOffsetSpec xs m Q X → Func.wp Γ lk_level_get_offset.body xs m Q X := by
  dsimp [lk_level_get_offset]; rintro ⟨u0, ⟨⟩⟩ m Q X ⟨NatAt, lu0, hfit, hu0, hQ0⟩
  unfold Func.wp lk_level_get_offset_body
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.getOffset)
    (fun s => lkLevelMemAt NatAt m s.2.2 s.1 ∧ s.2.1.toNat + s.2.2.getOffset = lu0.getOffset)
    (fun _ => Eq m) emp
    (fun _L hL => hL (u0, 0#64, lu0) m ⟨hu0, by simp⟩ (by rw [sep_emp]))
    fun _L ⟨cur, k, lu⟩ m1 ⟨hlu, hsum⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlu hsum ⊢
  cases lu with
  | zero =>
    subst hlu
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hkeq : k = BitVec.ofNat 64 lu0.getOffset := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; simp [LkLevel.getOffset] at hsum; exact hsum
    rw [← hkeq] at hQ0; clear ih; sym => fsteps
  | succ u' =>
    have hlu_full : lkLevelMemAt NatAt m (.succ u') cur := hlu
    rcases hlu with ⟨hns, hdr, up, R, _, _, hm, hu'⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨up, LeanObjHdr.bytesRep.atPtr cur hdr ⋆
              cell64 (cur + 16#64) (LkLevel.succ u').data ⋆ R,
              by rw [bv64_add_off0_l]; sep_ac hm, ?_⟩
            have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by rw [LkLevel.getOffset] at hsum; omega)]
            exact ih (up, k + 1#64, u') m (by simp [LkLevel.getOffset])
              ⟨hu', by dsimp only; rw [hk1]; rw [LkLevel.getOffset] at hsum; omega⟩
              (by rw [sep_emp])
  | max _ _ | imax _ _ | param _ | mvar _ =>
    have hlu_full := hlu
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlu.1
    have hkeq : k = BitVec.ofNat 64 lu0.getOffset := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; simp [LkLevel.getOffset] at hsum; exact hsum
    rw [← hkeq] at hQ0; clear ih
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym => fsteps

@[expose] def lkLevelGetLevelOffsetSpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel),
      lkLevelMemAt NatAt m lu u ∧
      ∀ p, lkLevelMemAt NatAt m lu.getLevelOffset p → Q (p, ()) m

theorem lk_level_get_level_offset_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelGetLevelOffsetSpec xs m Q X →
      Func.wp Γ lk_level_get_level_offset.body xs m Q X := by
  dsimp [lk_level_get_level_offset]; rintro ⟨u0, ⟨⟩⟩ m Q X ⟨NatAt, lu0, hu0, hQ0⟩
  unfold Func.wp lk_level_get_level_offset_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkLevel)
    (fun s => (s.1, ())) (fun s => s.2.getOffset)
    (fun s => lkLevelMemAt NatAt m s.2 s.1 ∧ s.2.getLevelOffset = lu0.getLevelOffset)
    (fun _ => Eq m) emp
    (fun _L hL => hL (u0, lu0) m ⟨hu0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, lu⟩ m1 ⟨hlu, hlo⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlu hlo ⊢
  cases lu with
  | zero =>
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    have hQ : Q (cur, ()) m := hQ0 cur (hlo ▸ hlu)
    subst hlu; clear ih; sym => fsteps; tactic => exact hQ
  | succ u' =>
    have hlu_full : lkLevelMemAt NatAt m (.succ u') cur := hlu
    rcases hlu with ⟨hns, hdr, up, R, _, _, hm, hu'⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨up, LeanObjHdr.bytesRep.atPtr cur hdr ⋆
              cell64 (cur + 16#64) (LkLevel.succ u').data ⋆ R,
              by rw [bv64_add_off0_l]; sep_ac hm, ?_⟩
            exact ih (up, u') m (by simp [LkLevel.getOffset]) ⟨hu', hlo⟩ (by rw [sep_emp])
  | max _ _ | imax _ _ | param _ | mvar _ =>
    have hlu_full := hlu
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlu.1
    have hQ : Q (cur, ()) m := hQ0 cur (hlo ▸ hlu)
    clear ih
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym => fsteps; tactic => exact hQ

@[expose] def lkLevelIsExplicitSpec : Spec [i64] [i32] :=
  fun (u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel),
      lkLevelMemAt NatAt m lu u ∧
      Q (if lu.isExplicit then 1#32 else 0#32, ()) m

theorem lk_level_is_explicit_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec)
    (hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec) :
    ∀ xs m Q X, lkLevelIsExplicitSpec xs m Q X → Func.wp Γ lk_level_is_explicit.body xs m Q X := by
  dsimp [lk_level_is_explicit]; rintro ⟨u0, ⟨⟩⟩ m Q X ⟨NatAt, lu0, hu0, hQ0⟩
  unfold Func.wp lk_level_is_explicit_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkLevel)
    (fun s => (s.1, ())) (fun s => s.2.getOffset)
    (fun s => lkLevelMemAt NatAt m s.2 s.1 ∧ s.2.isExplicit = lu0.isExplicit)
    (fun _ => Eq m) emp
    (fun _L hL => hL (u0, lu0) m ⟨hu0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, lu⟩ m1 ⟨hlu, hexp⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlu hexp ⊢
  cases lu with
  | zero =>
    subst hlu
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [LkLevel.isExplicit] at hexp
    rw [← hexp] at hQ0; simp only [↓reduceIte] at hQ0
    clear ih; sym => fsteps
  | succ u' =>
    have hlu_full : lkLevelMemAt NatAt m (.succ u') cur := hlu
    rcases hlu with ⟨hns, hdr, up, R, _, _, hm, hu'⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨up, LeanObjHdr.bytesRep.atPtr cur hdr ⋆
              cell64 (cur + 16#64) (LkLevel.succ u').data ⋆ R,
              by rw [bv64_add_off0_l]; sep_ac hm, ?_⟩
            apply wp_call_of_spec; apply hHM; dsimp only [vals, Arg.val, lkLevelHasMVarSpec]
            refine lkLevelMemAt_data hu' ?_
            obtain ⟨hmv, hpm⟩ := lkLevel_data_hasMVar_hasParam u'
            rw [hmv]
            cases hmvv : u'.structHasMVar with
            | true =>
              simp only [↓reduceIte]
              simp only [LkLevel.isExplicit, hmvv, Bool.not_true, Bool.false_and] at hexp
              rw [← hexp] at hQ0; simp only [Bool.false_eq_true, ↓reduceIte] at hQ0
              clear ih; sym => fsteps
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hHP; dsimp only [vals, Arg.val, lkLevelHasParamSpec]
                  refine lkLevelMemAt_data hu' ?_
                  rw [hpm]
                  cases hpmv : u'.structHasParam with
                  | true =>
                    simp only [↓reduceIte]
                    simp only [LkLevel.isExplicit, hmvv, hpmv, Bool.not_true, Bool.not_false,
                      Bool.true_and, Bool.false_and] at hexp
                    rw [← hexp] at hQ0; simp only [Bool.false_eq_true, ↓reduceIte] at hQ0
                    clear ih; sym => fsteps
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    simp only [LkLevel.isExplicit, hmvv, hpmv, Bool.not_false, Bool.true_and]
                      at hexp
                    have hih := ih (up, u') m (by simp [LkLevel.getOffset]) ⟨hu', hexp⟩
                      (by rw [sep_emp])
                    clear ih; sym => fsteps
  | max _ _ | imax _ _ | param _ | mvar _ =>
    have hlu_full := hlu
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlu.1
    simp only [LkLevel.isExplicit] at hexp
    rw [← hexp] at hQ0; simp only [Bool.false_eq_true, ↓reduceIte] at hQ0
    clear ih
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym => fsteps

@[expose] def lkLevelIsAlreadyNormCheapSpec : Spec [i64] [i32] :=
  fun (u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel),
      lkLevelMemAt NatAt m lu u ∧
      Q (if lkLevelIsAlreadyNormCheap lu then 1#32 else 0#32, ()) m

theorem lk_level_is_already_norm_cheap_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelIsAlreadyNormCheapSpec xs m Q X →
      Func.wp Γ lk_level_is_already_norm_cheap.body xs m Q X := by
  dsimp [lk_level_is_already_norm_cheap]; rintro ⟨u0, ⟨⟩⟩ m Q X ⟨NatAt, lu0, hu0, hQ0⟩
  unfold Func.wp lk_level_is_already_norm_cheap_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkLevel)
    (fun s => (s.1, ())) (fun s => s.2.getOffset)
    (fun s => lkLevelMemAt NatAt m s.2 s.1 ∧
      lkLevelIsAlreadyNormCheap s.2 = lkLevelIsAlreadyNormCheap lu0)
    (fun _ => Eq m) emp
    (fun _L hL => hL (u0, lu0) m ⟨hu0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, lu⟩ m1 ⟨hlu, hch⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlu hch ⊢
  cases lu with
  | zero =>
    subst hlu
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [lkLevelIsAlreadyNormCheap] at hch
    rw [← hch] at hQ0; simp only [↓reduceIte] at hQ0
    clear ih; sym => fsteps
  | succ u' =>
    have hlu_full : lkLevelMemAt NatAt m (.succ u') cur := hlu
    rcases hlu with ⟨hns, hdr, up, R, _, _, hm, hu'⟩
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym =>
          fsteps
          ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨up, LeanObjHdr.bytesRep.atPtr cur hdr ⋆
              cell64 (cur + 16#64) (LkLevel.succ u').data ⋆ R,
              by rw [bv64_add_off0_l]; sep_ac hm, ?_⟩
            exact ih (up, u') m (by simp [LkLevel.getOffset]) ⟨hu', hch⟩ (by rw [sep_emp])
  | param _ | mvar _ =>
    have hlu_full := hlu
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlu.1
    simp only [lkLevelIsAlreadyNormCheap] at hch
    rw [← hch] at hQ0; simp only [↓reduceIte] at hQ0
    clear ih
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym => fsteps
  | max _ _ | imax _ _ =>
    have hlu_full := hlu
    have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlu.1
    simp only [lkLevelIsAlreadyNormCheap] at hch
    rw [← hch] at hQ0; simp only [Bool.false_eq_true, ↓reduceIte] at hQ0
    clear ih
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkLevelMemAt_tag hlu_full ?_
        sym => fsteps

@[expose] def lkLevelLookupParamSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_pool, ps, vs, target, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (pns : List LkName) (lvs : List LkLevel) (tn : LkName),
      LkNatPairCompat NatAt m ∧ LkNameMemDet NatAt m ∧
      lkListMemAt (fun p n => lkNameMemAt NatAt m n p) m pns ps ∧
      lkListMemAt (fun p u => lkLevelMemAt NatAt m u p) m lvs vs ∧
      lkNameMemAt NatAt m tn target ∧
      match lkLookupParam pns lvs tn with
      | none => Q (0#64, ()) m
      | some u => ∀ vp, lkLevelMemAt NatAt m u vp → Q (vp, ()) m

theorem lk_level_lookup_param_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) :
    ∀ xs m Q X, lkLevelLookupParamSpec xs m Q X →
      Func.wp Γ lk_level_lookup_param.body xs m Q X := by
  dsimp [lk_level_lookup_param]
  rintro ⟨pool, ps0, vs0, target, ⟨⟩⟩ m Q X
    ⟨NatAt, pns0, lvs0, tn, hCompat, hDet, hps0, hvs0, ht, hQ0⟩
  unfold Func.wp lk_level_lookup_param_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkName × List LkLevel)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s =>
      lkListMemAt (fun p n => lkNameMemAt NatAt m n p) m s.2.2.1 s.1 ∧
      lkListMemAt (fun p u => lkLevelMemAt NatAt m u p) m s.2.2.2 s.2.1 ∧
      lkLookupParam s.2.2.1 s.2.2.2 tn = lkLookupParam pns0 lvs0 tn)
    (fun _ => Eq m) emp
    (fun _L hL => hL (ps0, vs0, pns0, lvs0) m ⟨hps0, hvs0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨ps, vs, pns, lvs⟩ m1 ⟨hps, hvs, hlk⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hps hvs hlk ⊢
  cases pns with
  | nil =>
    subst hps
    have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
    simp only [lkLookupParam] at hlk
    rw [← hlk] at hQ0; dsimp only at hQ0; clear ih; sym => fsteps
  | cons p pns' =>
    rcases hps with ⟨hnsp, hdrP, hpp, tpp, RP, _, hmP, hpm, hpt⟩
    have handp := (isTaggedScalar_false_iff_and1_eq ps).mp hnsp
    cases lvs with
    | nil =>
      subst hvs
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [lkLookupParam] at hlk
      rw [← hlk] at hQ0; dsimp only at hQ0; clear ih; sym => fsteps
    | cons v lvs' =>
      rcases hvs with ⟨hnsv, hdrV, hpv, tpv, RV, _, hmV, hvm, hvt⟩
      have handv := (isTaggedScalar_false_iff_and1_eq vs).mp hnsv
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          refine ⟨hpp, LeanObjHdr.bytesRep.atPtr ps hdrP ⋆ cell64 (ps + 16#64) tpp ⋆ RP,
            by rw [bv64_add_off0_l]; sep_ac hmP, ?_⟩
          apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, lkNameEqSpec]
          refine ⟨NatAt, p, tn, hCompat, hDet, hpm, ht, ?_⟩
          cases heq : (p == tn) with
          | true =>
            simp only [↓reduceIte]
            simp only [lkLookupParam, heq, ↓reduceIte] at hlk
            rw [← hlk] at hQ0
            have hQv := hQ0 hpv hvm
            clear ih
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨hpv, LeanObjHdr.bytesRep.atPtr vs hdrV ⋆ cell64 (vs + 16#64) tpv ⋆ RV,
                  by rw [bv64_add_off0_l]; sep_ac hmV, hQv⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [lkLookupParam, heq, Bool.false_eq_true, ↓reduceIte] at hlk
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨tpp, LeanObjHdr.bytesRep.atPtr ps hdrP ⋆ cell64 (ps + 8#64) hpp ⋆ RP,
                  by rw [bv64_add_off1_l]; sep_ac hmP, ?_⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                refine ⟨tpv, LeanObjHdr.bytesRep.atPtr vs hdrV ⋆ cell64 (vs + 8#64) hpv ⋆ RV,
                  by rw [bv64_add_off1_l]; sep_ac hmV, ?_⟩
                exact ih (tpp, tpv, pns', lvs') m (by simp) ⟨hpt, hvt, hlk⟩ (by rw [sep_emp])

/-! ## 3. Growable-Stack `Level` Predicates (`is_never_zero`, `is_always_zero`) -/

@[expose] def lkListSizeSum : List (BitVec 64 × LkLevel) → Nat
  | [] => 0
  | (_, u) :: rest => lkLevelSize u + lkListSizeSum rest

theorem lkListSizeSum_append (xs ys : List (BitVec 64 × LkLevel)) :
    lkListSizeSum (xs ++ ys) = lkListSizeSum xs + lkListSizeSum ys := by
  induction xs with
  | nil => simp [lkListSizeSum]
  | cons x xs ih => simp [lkListSizeSum, ih, Nat.add_assoc]

@[expose] def lkAnyNeverZero : List (BitVec 64 × LkLevel) → Bool
  | [] => false
  | (_, u) :: rest => u.isNeverZero || lkAnyNeverZero rest

theorem lkAnyNeverZero_append (xs ys : List (BitVec 64 × LkLevel)) :
    lkAnyNeverZero (xs ++ ys) = (lkAnyNeverZero xs || lkAnyNeverZero ys) := by
  induction xs with
  | nil => simp [lkAnyNeverZero]
  | cons x xs ih => simp [lkAnyNeverZero, ih, Bool.or_assoc]

@[expose] def lkAllAlwaysZero : List (BitVec 64 × LkLevel) → Bool
  | [] => true
  | (_, u) :: rest => u.isAlwaysZero && lkAllAlwaysZero rest

theorem lkAllAlwaysZero_append (xs ys : List (BitVec 64 × LkLevel)) :
    lkAllAlwaysZero (xs ++ ys) = (lkAllAlwaysZero xs && lkAllAlwaysZero ys) := by
  induction xs with
  | nil => simp [lkAllAlwaysZero]
  | cons x xs ih => simp [lkAllAlwaysZero, ih, Bool.and_assoc]

@[expose] def lkLevelIsNeverZeroSpec : Spec [i64, i64] [i32] :=
  fun (rt, u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (lu : LkLevel)
      (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      lkLevelMemAt NatAt mR lu u ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lu.isNeverZero then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lk_level_is_never_zero_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkLevelIsNeverZeroSpec xs m Q X →
      Func.wp Γ lk_level_is_never_zero.body xs m Q X := by
  dsimp [lk_level_is_never_zero]
  rintro ⟨rt, u0, ⟨⟩⟩ m0 Q X ⟨NatAt, lu0, regs0, live0, mR, hm0, hlu0, hQ0⟩
  unfold Func.wp lk_level_is_never_zero_body
  have hQ0_same : ∀ res, (res = (if lu0.isNeverZero then 1#32 else 0#32) ∨ res = 2#32) →
      Q (res, ()) m0 := fun res hres => hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0 hres
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkLevel)
    (fun s => (s.1, ())) (fun s => lkLevelSize s.2)
    (fun s => lkLevelMemAt NatAt mR s.2 s.1 ∧ s.2.isNeverZero = lu0.isNeverZero)
    (fun _ => Eq m0) emp
    (fun _L hL => hL (u0, lu0) m0 ⟨hlu0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur0, lc0⟩ m1 ⟨hlc0, hnz0⟩ hm1 ih0 => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hlc0 hnz0 ⊢
  refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m' ∧ ∀ a b, lc0 ≠ .imax a b)
    (fun _J _ m' ⟨hm', hnotImax⟩ => ?_) (fun J hJ => ?_)
  · subst hm'
    dsimp only [Blocks.get]
    cases lc0 with
    | imax a b => exact absurd rfl (hnotImax a b)
    | zero =>
      subst hlc0
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      simp only [LkLevel.isNeverZero] at hnz0
      have hQ : Q (0#32, ()) m0 := hQ0_same 0#32 (Or.inl (by rw [← hnz0]; rfl))
      sym => fsteps; tactic => exact hQ
    | succ _ =>
      have hlc_full := hlc0
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hlc0.1
      simp only [LkLevel.isNeverZero] at hnz0
      have hQ : Q (1#32, ()) m0 := hQ0_same 1#32 (Or.inl (by rw [← hnz0]; rfl))
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym => fsteps; tactic => exact hQ
    | param _ | mvar _ =>
      have hlc_full := hlc0
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hlc0.1
      simp only [LkLevel.isNeverZero] at hnz0
      have hQ : Q (0#32, ()) m0 := hQ0_same 0#32 (Or.inl (by rw [← hnz0]; rfl))
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym => fsteps; tactic => exact hQ
    | max a0 b0 =>
      have hlc_full : lkLevelMemAt NatAt mR (.max a0 b0) cur0 := hlc0
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hlc0.1
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
              refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
              rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1, _, _, _, hfit1,
                hlive1, hm1⟩)
              · have hQ : Q (2#32, ()) m1 :=
                  hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1 (Or.inr rfl)
                sym => fsteps; tactic => exact hQ
              · have hm1_reg : (region raw ac1 ⋆
                    (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1 :=
                  sep_cast hm1 (by ac_rfl)
                obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack hm1_reg
                have hcap1_le : 128 ≤ ac1 := by
                  simpa [show ((16 : BitVec 64) <<< (3 : BitVec 64)).toNat = 128 by decide]
                    using hac1
                have hm1' : (MultiHeapInv rt regs1 (AllocMap.insert live0 raw ac1) ⋆
                    bytes raw (bytes64 [] ++ bs1) ⋆ Eq mR) m1 := sep_cast hm1r (by ac_rfl)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_while_record (ts := [i64, i64, i64, i64])
                      (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × LkLevel ×
                        List (BitVec 64 × LkLevel) × List RegionEntry × Nat × List UInt8)
                      (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ()))
                      (fun s => lkLevelSize s.2.2.2.2.1 + lkListSizeSum s.2.2.2.2.2.1)
                      (fun s =>
                        let (cur, cap, stk, top, lc, st, regs, rawCap, tail) := s
                        SameRegionsGeom regs0 regs ∧
                        stk ≠ 0#64 ∧ live0 stk = none ∧
                        st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧
                        0 < cap.toNat ∧ cap.toNat ≤ 0x02000000 ∧ 8 * cap.toNat ≤ rawCap ∧
                        8 * st.length + tail.length = rawCap ∧
                        stk.toNat + rawCap < 2 ^ 64 ∧
                        lkLevelMemAt NatAt mR lc cur ∧
                        (∀ e ∈ st, lkLevelMemAt NatAt mR e.2 e.1) ∧
                        (lc.isNeverZero || lkAnyNeverZero st) = lu0.isNeverZero)
                      (fun s =>
                        let (_, _, stk, _, _, st, regs, rawCap, tail) := s
                        MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                          bytes stk (bytes64 (st.map Prod.fst) ++ tail) ⋆ Eq mR)
                      emp
                      (fun _L2 hL2 => hL2 (cur0, 16#64, raw, 0#64, .max a0 b0, [], regs1, ac1, bs1)
                        m1
                        ⟨hgeom1, hraw0, hlive1, rfl, by decide, by decide, by decide, hcap1_le,
                          by simp [hbs1Len], hfit1, hlc_full, fun _ h => by simp at h,
                          by simpa [lkAnyNeverZero] using hnz0⟩
                        (by rw [sep_emp]; exact hm1'))
                      fun _L2 ⟨cur, cap, stk, top, lc, st, regs, rawCap, tail⟩ m2
                        ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe, hrawCap, htotLen,
                         hfit, hlc, hstMem, hinv⟩ hm2 ih => ?_
                    rw [sep_emp] at hm2
                    simp only [Blocks.get]
                    have hlenBs : (bytes64 (st.map Prod.fst) ++ tail).length = rawCap := by
                      rw [List.length_append, bytes64_length, List.length_map]; omega
                    have hm2_R : ((MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
                        bytes stk (bytes64 (st.map Prod.fst) ++ tail)) ⋆ Eq mR) m2 :=
                      sep_cast hm2 (by ac_rfl)
                    t_wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                    refine wp_join_state (ts := [i64, i64, i64, i64]) (α := Unit)
                      (fun _ => (cur, cap, stk, top, ()))
                      (fun _ m' => m2 = m' ∧ lc.isNeverZero = false)
                      (fun _Jp _ m' ⟨hm', hlcF⟩ => ?_) (fun Jp hJp => ?_)
                    · subst hm'
                      by_cases htopZ : top = 0#64
                      · subst htopZ
                        have hstNil : st = [] := List.eq_nil_of_length_eq_zero hstlen
                        subst hstNil
                        have hluF : lu0.isNeverZero = false := by
                          simpa [hlcF, lkAnyNeverZero] using hinv.symm
                        clear ih
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hFree
                            refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                              fun regs' m3 hgeom' hm3 => ?_
                            have hQ3 : Q (0#32, ()) m3 :=
                              hQ0 0#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom')
                                hm3 (Or.inl (by rw [hluF]; rfl))
                            sym => fsteps; tactic => exact hQ3
                      · obtain ⟨stInit, pLast, lLast, hstEq, htopSub, haddr, htailLen', hm2_pop,
                            hpopMem'⟩ :=
                          lkStackPopPrep htopZ hstlen (by omega) htotLen hfit hm2
                        subst hstEq
                        have hinv' : (lLast.isNeverZero || lkAnyNeverZero stInit) =
                            lu0.isNeverZero := by
                          rw [hlcF, Bool.false_or, lkAnyNeverZero_append] at hinv
                          simp only [lkAnyNeverZero, Bool.or_false] at hinv
                          rw [Bool.or_comm]; exact hinv
                        have hmeas : lkLevelSize lLast + lkListSizeSum stInit <
                            lkLevelSize lc + lkListSizeSum (stInit ++ [(pLast, lLast)]) := by
                          rw [lkListSizeSum_append]; simp only [lkListSizeSum]
                          have := lkLevelSize_pos lc; omega
                        have hih := ih (pLast, cap, stk, top - 1#64, lLast, stInit, regs, rawCap,
                            Int.toBytes 8 pLast.toInt ++ tail) m2 hmeas
                          ⟨hgeom, hstk0, hlive, htopSub.symm,
                            by rw [htopSub]; simp only [List.length_append, List.length_singleton]
                                 at hstlen; omega,
                            hcapPos, hcapLe, hrawCap, htailLen', hfit,
                            hstMem (pLast, lLast) (by simp),
                            fun e he => hstMem e (List.mem_append_left _ he), hinv'⟩
                          (by rw [sep_emp]; exact hpopMem')
                        clear ih hm2 hm2_R hpopMem'
                        t_wp_unfold; refine ⟨fun h => absurd h htopZ, fun _ => ?_⟩
                        exact load_cell64_step _ hm2_pop haddr hih
                    · cases lc with
                      | zero =>
                        subst hlc
                        have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                        have hJp' := hJp () m2 ⟨rfl, rfl⟩
                        clear ih; sym => fsteps; tactic => exact hJp'
                      | param _ | mvar _ =>
                        have hlc_full := hlc
                        have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlc.1
                        have hJp' := hJp () m2 ⟨rfl, rfl⟩
                        clear ih
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine lkLevelMemAt_lift hm2_R hlc_full ?_
                            sym => fsteps; tactic => exact hJp'
                      | succ _ =>
                        have hlc_full := hlc
                        have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hlc.1
                        have hluT : lu0.isNeverZero = true := by
                          simpa [LkLevel.isNeverZero] using hinv.symm
                        clear ih hJp
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine lkLevelMemAt_lift hm2_R hlc_full ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hFree
                                refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                                  fun regs' m3 hgeom' hm3 => ?_
                                have hQ3 : Q (1#32, ()) m3 :=
                                  hQ0 1#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom')
                                    hm3 (Or.inl (by rw [hluT]; rfl))
                                sym => fsteps; tactic => exact hQ3
                      | imax a b =>
                        have hlc_full : lkLevelMemAt NatAt mR (.imax a b) cur := hlc
                        rcases hlc with ⟨hns, hdr, ap, bp, R, _, _, hcell, _, hb⟩
                        have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
                        clear hJp
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine lkLevelMemAt_lift hm2_R hlc_full ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hGet
                                refine lkCtorGet1_bin_lift hcell hm2_R ?_
                                exact ih (bp, cap, stk, top, b, st, regs, rawCap, tail) m2
                                  (by simp [lkLevelSize]; omega)
                                  ⟨hgeom, hstk0, hlive, hstlen, htopLe, hcapPos, hcapLe, hrawCap,
                                    htotLen, hfit, hb, hstMem, hinv⟩
                                  (by rw [sep_emp]; exact hm2)
                      | max a b =>
                        have hlc_full : lkLevelMemAt NatAt mR (.max a b) cur := hlc
                        rcases hlc with ⟨hns, hdr, ap, bp, R, _, _, hcell, ha, hb⟩
                        have hand := (isTaggedScalar_false_iff_and1_eq cur).mp hns
                        clear hJp
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                            refine lkLevelMemAt_lift hm2_R hlc_full ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state (ts := [i64, i64])
                                  (α := BitVec 64 × BitVec 64 × List RegionEntry ×
                                    Nat × List UInt8)
                                  (fun s => (s.1, s.2.1, ()))
                                  (fun s m3 =>
                                    let (cap', stk', regs', rawCap', tail') := s
                                    SameRegionsGeom regs0 regs' ∧
                                    stk' ≠ 0#64 ∧ live0 stk' = none ∧
                                    top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
                                    cap'.toNat ≤ 0x02000000 ∧ 8 * cap'.toNat ≤ rawCap' ∧
                                    8 * st.length + tail'.length = rawCap' ∧
                                    stk'.toNat + rawCap' < 2 ^ 64 ∧
                                    (MultiHeapInv rt regs' (AllocMap.insert live0 stk' rawCap') ⋆
                                      bytes stk' (bytes64 (st.map Prod.fst) ++ tail') ⋆ Eq mR) m3)
                                  ?_ ?_
                                · rintro _Jg ⟨cap', stk', regs', rawCap', tail'⟩ m3
                                    ⟨hgeom', hstk0', hlive', htopLt', hcapPos', hcapLe', hrawCap',
                                      htotLen', hfit', hm3⟩
                                  dsimp only [Blocks.get]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      have hm3_R : ((MultiHeapInv rt regs'
                                          (AllocMap.insert live0 stk' rawCap') ⋆
                                          bytes stk' (bytes64 (st.map Prod.fst) ++ tail')) ⋆
                                          Eq mR) m3 := sep_cast hm3 (by ac_rfl)
                                      refine lkCtorGet1_bin_lift hcell hm3_R ?_
                                      have htail8 : 8 ≤ tail'.length := by omega
                                      obtain ⟨v0, haddr, hm3_sp⟩ :=
                                        lkStackPushPrep hstlen (by omega) htail8 htotLen' hfit' hm3
                                      clear hm3 hm3_R
                                      t_wp_unfold; rw [haddr]
                                      refine store_cell64_step _ bp hm3_sp rfl fun m4 hm4 => ?_
                                      have hm4' := lkStackPushFinish (b := b) htail8 htotLen' hfit'
                                        hm4
                                      clear hm4
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hGet
                                          have hm4_R : ((MultiHeapInv rt regs'
                                              (AllocMap.insert live0 stk' rawCap') ⋆
                                              bytes stk' (bytes64 ((st ++ [(bp, b)]).map Prod.fst)
                                                ++ tail'.drop 8)) ⋆ Eq mR) m4 :=
                                            sep_cast hm4' (by ac_rfl)
                                          refine lkCtorGet0_bin_lift hcell hm4_R ?_
                                          have htop1 : (top + 1#64).toNat = top.toNat + 1 := by
                                            rw [BitVec.toNat_add,
                                              show (1#64 : BitVec 64).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hinv' :
                                              (a.isNeverZero ||
                                                lkAnyNeverZero (st ++ [(bp, b)])) =
                                              lu0.isNeverZero := by
                                            rw [lkAnyNeverZero_append]
                                            simp only [lkAnyNeverZero, Bool.or_false]
                                            rw [← hinv]; simp only [LkLevel.isNeverZero]
                                            cases a.isNeverZero <;> cases b.isNeverZero <;>
                                              cases lkAnyNeverZero st <;> rfl
                                          have hmeas :
                                              lkLevelSize a + lkListSizeSum (st ++ [(bp, b)]) <
                                              lkLevelSize (.max a b) + lkListSizeSum st := by
                                            rw [lkListSizeSum_append]
                                            simp only [lkListSizeSum, lkLevelSize]; omega
                                          exact ih (ap, cap', stk', top + 1#64, a,
                                              st ++ [(bp, b)], regs', rawCap', tail'.drop 8)
                                            m4 hmeas
                                            ⟨hgeom', hstk0', hlive',
                                              by simp [htop1, hstlen],
                                              by rw [htop1]; omega, hcapPos', hcapLe', hrawCap',
                                              by simp [List.length_drop]; omega, hfit',
                                              ha,
                                              fun e he => by
                                                rcases List.mem_append.mp he with h1 | h2
                                                · exact hstMem e h1
                                                · simp at h2; subst h2; exact hb,
                                              hinv'⟩
                                            (by rw [sep_emp]; exact hm4')
                                · intro Jg hJg
                                  by_cases hfull : cap = top
                                  · subst hfull
                                    obtain ⟨hncap, hncapUleF, hnewSz, hnewSzNe⟩ :=
                                      lkStackReallocArith hcapPos hcapLe
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_state0 (α := Unit) (fun _ m' => m2 = m')
                                          (fun _Jo _ m' hm' => by
                                            subst hm'
                                            apply wp_call_of_spec; apply hFree
                                            refine lkStackFreeSpec hstk0 hlive hlenBs hm2
                                              fun regs' m3 hgeom' hm3 => ?_
                                            have hQ3 : Q (2#32, ()) m3 :=
                                              hQ0 2#32 regs' m3 (SameRegionsGeom.trans hgeom hgeom')
                                                hm3 (Or.inr rfl)
                                            sym => fsteps; tactic => exact hQ3)
                                          (fun Jo hJo => ?_)
                                        by_cases htooBig :
                                            0x01000000 < (cap <<< (1 : BitVec 64)).toNat
                                        · have hbig : (0x01000000#64 : BitVec 64).ult
                                              (cap <<< (1 : BitVec 64)) = true := by
                                            unfold BitVec.ult
                                            rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000
                                              from rfl, decide_eq_true_eq]
                                            exact htooBig
                                          have hJo' := hJo () m2 rfl
                                          sym => fsteps; tactic => exact hJo'
                                        · have hbig : (0x01000000#64 : BitVec 64).ult
                                              (cap <<< (1 : BitVec 64)) = false := by
                                            unfold BitVec.ult
                                            rw [show (0x01000000#64 : BitVec 64).toNat = 0x01000000
                                              from rfl, decide_eq_false_iff_not]
                                            exact htooBig
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_call_of_spec; apply hRealloc
                                              dsimp only [vals, Arg.val, c0MheapReallocSpec]
                                              rw [ite_eq_right hstk0]
                                              refine ⟨regs, AllocMap.insert live0 stk rawCap, Eq mR,
                                                rawCap, bytes64 (st.map Prod.fst) ++ tail,
                                                by simp [AllocMap.insert], hlenBs, hm2, ?_⟩
                                              split
                                              · rename_i hz; exact absurd hz hnewSzNe
                                              rintro np m3 (⟨rfl, _, hm3⟩ | ⟨regs', newCap, bs',
                                                hgeom', hnp0, _, hnewLe, _, _, _, hfit', hlive',
                                                hbsLen', hpre', hm3⟩)
                                              · sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    apply wp_call_of_spec; apply hFree
                                                    refine lkStackFreeSpec hstk0 hlive hlenBs hm3
                                                      fun regs' m4 hgeom' hm4 => ?_
                                                    have hQ4 : Q (2#32, ()) m4 :=
                                                      hQ0 2#32 regs' m4
                                                        (SameRegionsGeom.trans hgeom hgeom')
                                                        hm4 (Or.inr rfl)
                                                    sym => fsteps; tactic => exact hQ4
                                              · obtain ⟨hlive0', hnewLe', htotLen', hm3'⟩ :=
                                                  lkStackReallocFinish hlive
                                                    (by rw [List.length_map]; omega) hnewSz
                                                    (by rw [List.length_map]; omega)
                                                    hnewLe hbsLen' hlive' hpre' hm3
                                                have hJg' := hJg (cap <<< (1 : BitVec 64), np,
                                                    regs', newCap,
                                                    bs'.drop (8 * (st.map Prod.fst).length)) m3
                                                  ⟨SameRegionsGeom.trans hgeom hgeom', hnp0,
                                                    hlive0', by rw [hncap]; omega,
                                                    by rw [hncap]; omega, by rw [hncap]; omega,
                                                    by rw [hncap]; omega,
                                                    by simpa [List.length_map] using htotLen',
                                                    hfit', hm3'⟩
                                                sym => fsteps; tactic => exact hJg'
                                  · have htopLt : top.toNat < cap.toNat := by
                                      have : top.toNat ≠ cap.toNat :=
                                        fun h => hfull (BitVec.eq_of_toNat_eq h.symm)
                                      omega
                                    have hJg' := hJg (cap, stk, regs, rawCap, tail) m2
                                      ⟨hgeom, hstk0, hlive, htopLt, hcapPos, hcapLe, hrawCap,
                                        htotLen, hfit, hm2⟩
                                    sym => fsteps; tactic => exact hJg'
  · cases lc0 with
    | imax a b =>
      have hlc_full : lkLevelMemAt NatAt mR (.imax a b) cur0 := hlc0
      rcases hlc0 with ⟨hns, hdr, ap, bp, R, _, _, hcell, _, hb⟩
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hns
      clear hJ
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet
              refine lkCtorGet1_bin_lift hcell hm0 ?_
              exact ih0 (bp, b) m0 (by simp [lkLevelSize]; omega) ⟨hb, hnz0⟩ (by rw [sep_emp])
    | zero =>
      subst hlc0
      have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
      have hJ' := hJ () m0 ⟨rfl, fun _ _ h => by cases h⟩
      clear ih0; sym => fsteps; tactic => exact hJ'
    | succ _ | max _ _ | param _ | mvar _ =>
      have hlc_full := hlc0
      have hand := (isTaggedScalar_false_iff_and1_eq cur0).mp hlc0.1
      have hJ' := hJ () m0 ⟨rfl, fun _ _ h => by cases h⟩
      clear ih0
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine lkLevelMemAt_lift hm0 hlc_full ?_
          sym => fsteps; tactic => exact hJ'

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
