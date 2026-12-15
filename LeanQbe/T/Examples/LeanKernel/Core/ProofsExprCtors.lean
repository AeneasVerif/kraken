/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# WP Proofs for `Literal`, `List Level`, & Remaining `Expr` Constructors (`Core/ProofsExprCtors`)

Exit-insensitive (`XPost := False`, `<= std3`) WP proofs for `13` C0 functions in `Core/Expr.lean`:
- `Literal` constructors: `lk_lit_mk_nat`, `lk_lit_mk_str` (`2/2` Literal ctors)
- `List Level` metadata folds: `lk_list_level_hash`, `lk_list_level_flags`
- `Expr` constructors: `lk_expr_mk_fvar`, `lk_expr_mk_mvar`, `lk_expr_mk_sort`, `lk_expr_mk_const`,
  `lk_expr_mk_mdata`, `lk_expr_mk_proj`, `lk_expr_mk_lam`, `lk_expr_mk_forall`, `lk_expr_mk_let`

Every multi-child constructor uses non-separating read-only views (`lkExprObjDataAt`,
`lkLevelDataAt`, `lkNameHashAt`, `lkNatHashAt`, `lkLevelListMemAt`) so shared subexpressions
(e.g. `Lam(_, x, x)`, `Let(_, x, x, x)`) are directly supported, and specifies the full OOM
`lk_dec` rollback path (`MultiMayOom`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors

public section

/-! ## 1. Read-Only Memory Views & Pure `Expr.Data` Combinators -/

/-- Read-only view of a `Nat`'s low-64-bit word (`UInt64.ofNat` / `lk_nat_to_u64_mod`) inside `m`,
used by `lk_expr_mk_proj` (`Lean/Expr.lean:492`). -/
@[expose] def lkNatModU64At (o h : BitVec 64) (m : Mem 64) : Prop :=
  if isTaggedScalar o = true then h = lkUnbox o
  else ∃ (mpSize : BitVec 32) (mpD : BitVec 64) (F : Mem 64 → Prop),
    if mpSize = 0#32 then
      (cell (t := i32) (o + 12#64) mpSize ⋆ F) m ∧ h = 0#64
    else
      (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆ cell64 mpD h ⋆ F) m

/-- Read-only view of a `Nat`'s multi-limb `lk_nat_hash` (`mpz::hash64()`) inside memory `m`. -/
@[expose] def lkNatHashAt (o h : BitVec 64) (m : Mem 64) : Prop :=
  if isTaggedScalar o = true then h = lkUnbox o
  else ∃ (mpSize : BitVec 32) (mpD : BitVec 64) (limbs : List (BitVec 64)) (F : Mem 64 → Prop),
    if mpSize.sle 0#32 = true then
      (cell (t := i32) (o + 12#64) mpSize ⋆ F) m ∧ h = 0#64
    else
      mpSize.toNat = limbs.length ∧ limbs.length < 2 ^ 31 ∧
      (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆
        array64 mpD limbs ⋆ F) m ∧
      h = lkHashLimbs limbs

theorem lkNatHashSpec_of_at {o h : BitVec 64} {m : Mem 64}
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hat : lkNatHashAt o h m) (hQ : Q (h, ()) m) :
    lkNatHashSpec (o, ()) m Q X := by
  dsimp only [lkNatHashSpec, lkNatHashAt] at hat ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at hat ⊢; exact hat ▸ hQ
  · rw [ite_eq_right hsc] at hat ⊢
    rcases hat with ⟨mpSize, mpD, limbs, F, hbr⟩
    refine ⟨mpSize, mpD, limbs, F, ?_⟩
    by_cases hle : mpSize.sle 0#32 = true
    · rw [ite_eq_left hle] at hbr ⊢; exact ⟨hbr.1, hbr.2 ▸ hQ⟩
    · rw [ite_eq_right hle] at hbr ⊢
      exact ⟨hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2 ▸ hQ⟩

/-- Non-separating read-only view of a `List Level` storing cached `Level.Data` words `ds`. -/
@[expose] def lkLevelListMemAt : BitVec 64 → List (BitVec 64) → Mem 64 → Prop
  | p, [], _ => isTaggedScalar p = true
  | p, d :: ds, m =>
    isTaggedScalar p = false ∧
    ∃ (u tl : BitVec 64) (F : Mem 64 → Prop),
      (cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) tl ⋆ F) m ∧
      lkLevelDataAt u d m ∧
      lkLevelListMemAt tl ds m

@[expose] def lkLevelListHashAcc (acc : BitVec 64) : List (BitVec 64) → BitVec 64
  | [] => acc
  | d :: ds => lkLevelListHashAcc (lkMixHash acc (lkLvlDataHash d)) ds

@[expose] def lkLevelListFlagsAcc (fl : BitVec 32) : List (BitVec 64) → BitVec 32
  | [] => fl
  | d :: ds =>
    let fl1 := if lkLvlDataHasMVar d then fl ||| 4#32 else fl
    let fl2 := if lkLvlDataHasParam d then fl1 ||| 8#32 else fl1
    lkLevelListFlagsAcc fl2 ds

@[expose] def lkExprFVarData (nh : BitVec 64) : BitVec 64 :=
  lkExprMkDataFlags ((lkMixHash 13#64 (lkMixHash 0#64 nh)).setWidth 32) 0 0 1#32

@[expose] def lkExprMVarData (nh : BitVec 64) : BitVec 64 :=
  lkExprMkDataFlags ((lkMixHash 17#64 (lkMixHash 0#64 nh)).setWidth 32) 0 0 2#32

@[expose] def lkExprSortData (ud : BitVec 64) : BitVec 64 :=
  let fl1 : BitVec 32 := if lkLvlDataHasMVar ud then 4#32 else 0#32
  let fl2 : BitVec 32 := if lkLvlDataHasParam ud then fl1 ||| 8#32 else fl1
  lkExprMkDataFlags ((lkMixHash 11#64 (lkLvlDataHash ud)).setWidth 32) 0 0 fl2

@[expose] def lkExprConstData (nh : BitVec 64) (ds : List (BitVec 64)) : BitVec 64 :=
  lkExprMkDataFlags ((lkMixHash 5#64 (lkMixHash nh (lkLevelListHashAcc 7#64 ds))).setWidth 32)
    0 0 (lkLevelListFlagsAcc 0#32 ds)

@[expose] def lkExprMDataData (ed : BitVec 64) : BitVec 64 :=
  lkExprMkDataFlags (lkMixHash32 19#32 (lkDataHash ed))
    (lkDataLooseBVarRange ed) (lkDataApproxDepth ed + 1)
    (((ed >>> 40) &&& 15#64).setWidth 32)

@[expose] def lkExprProjData (snH idxH ed : BitVec 64) : BitVec 64 :=
  let pfxH := (lkMixHash 23#64 (lkMixHash snH idxH)).setWidth 32
  lkExprMkDataFlags (lkMixHash32 pfxH (lkDataHash ed))
    (lkDataLooseBVarRange ed) (lkDataApproxDepth ed + 1)
    (((ed >>> 40) &&& 15#64).setWidth 32)

@[expose] def lkExprBinderData (seed : BitVec 32) (td bd : BitVec 64) : BitVec 64 :=
  let h := lkMixHash32 (lkMixHash32 seed (lkDataHash td)) (lkDataHash bd)
  let bvr := Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1)
  let dp := Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1
  let fl : BitVec 32 := (((td ||| bd) >>> 40) &&& 15#64).setWidth 32
  lkExprMkDataFlags h bvr dp fl

@[expose] def lkExprLetData (td vd bd : BitVec 64) (nondep : BitVec 32) : BitVec 64 :=
  let seed : BitVec 32 := if nondep != 0#32 then 41#32 else 37#32
  let h := lkMixHash32 (lkMixHash32 (lkMixHash32 seed (lkDataHash td)) (lkDataHash vd))
    (lkDataHash bd)
  let bvr := Nat.max (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange vd))
    (lkDataLooseBVarRange bd - 1)
  let dp := Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
    (lkDataApproxDepth bd) + 1
  let fl : BitVec 32 := (((td ||| vd ||| bd) >>> 40) &&& 15#64).setWidth 32
  lkExprMkDataFlags h bvr dp fl

end

private theorem bv64_depth_sw32_toNat (d : BitVec 64) :
    (((d >>> (32 : BitVec 64)) &&& 255#64).setWidth 32).toNat = lkDataApproxDepth d := by
  unfold lkDataApproxDepth
  have hle : ((d >>> (32 : Nat)) &&& 255#64).toNat < 256 := by
    have h := BitVec.toNat_and (d >>> (32 : Nat)) 255#64
    have h2 : (255#64 : BitVec 64).toNat = 255 := rfl
    rw [h, h2]; have := Nat.and_le_right (n := (d >>> (32 : Nat)).toNat) (m := 255); omega
  change (((d >>> (32 : Nat)) &&& 255#64).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_depth_lt_256 (d : BitVec 64) : lkDataApproxDepth d < 256 := by
  unfold lkDataApproxDepth
  have h := BitVec.toNat_and (d >>> (32 : Nat)) 255#64
  have h2 : (255#64 : BitVec 64).toNat = 255 := rfl
  rw [h, h2]; have := Nat.and_le_right (n := (d >>> (32 : Nat)).toNat) (m := 255); omega

private theorem bv64_add_off0 (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

private theorem bv64_add_off1 (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_off2 (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_off3 (p : BitVec 64) :
    p + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv64_add_sc (p : BitVec 64) (off : BitVec 32) :
    p + 8#64 + off.setWidth 64 = p + (8#64 + off.setWidth 64) :=
  BitVec.add_assoc p 8#64 (off.setWidth 64)

public section

/-! ## 2. `Literal` Constructors (`lk_lit_mk_nat`, `lk_lit_mk_str`) -/

@[expose] def lkLitMkSpec (tag : Nat) : Spec [i64, i64] [i64] :=
  fun (rt, v, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 16 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, v, ()) m1
          (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          16 ≤ cap ∧ cap = allocCap 16 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 1 0) ⋆
           cell64 (p + 8#64) v ⋆
           region (p + 16#64) (cap - 16) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_lit_mk_nat_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkLitMkSpec 0 xs m Q X → Func.wp Γ lk_lit_mk_nat.body xs m Q X := by
  dsimp [lk_lit_mk_nat]; rintro ⟨rt, n, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_lit_mk_nat_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
       hp_fit, hnone, hm1⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
        clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
    simp only [array64, sep_emp] at hm1
    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 0) ⋆ region (p + 16#64) (cap - 16) ⋆ R
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, FKeep, by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [bv64_add_off0] at hm2
        sym =>
          fsteps
          tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [FKeep] at hm2; framecalc using hm2

theorem lk_lit_mk_str_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec) :
    ∀ xs m Q X, lkLitMkSpec 1 xs m Q X → Func.wp Γ lk_lit_mk_str.body xs m Q X := by
  dsimp [lk_lit_mk_str]; rintro ⟨rt, s, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hQ⟩
  unfold Func.wp lk_lit_mk_str_body
  apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
  refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
       hp_fit, hnone, hm1⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
        clear hQ; sym => fsteps
  · let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 0) ⋆ array64 (p + 8#64) [1#64] ⋆
      region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
    simp only [array64, sep_emp] at hm1
    let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 0) ⋆ region (p + 16#64) (cap - 16) ⋆ R
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
        refine ⟨1#64, FKeep, by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm1,
          fun m2 hm2 => ?_⟩
        rw [bv64_add_off0] at hm2
        sym =>
          fsteps
          tactic =>
            refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
            dsimp only [FKeep] at hm2; framecalc using hm2

/-! ## 3. `List Level` Metadata Folds (`lk_list_level_hash`, `lk_list_level_flags`) -/

@[expose] def lkListLevelHashSpec : Spec [i64] [i64] :=
  fun (us, ()) m Q _ =>
    ∃ ds : List (BitVec 64),
      lkLevelListMemAt us ds m ∧ Q (lkLevelListHashAcc 7#64 ds, ()) m

theorem lk_list_level_hash_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hLH : Γ.Has "lk_level_hash" lkLevelHashSpec) :
    ∀ xs m Q X, lkListLevelHashSpec xs m Q X → Func.wp Γ lk_list_level_hash.body xs m Q X := by
  dsimp [lk_list_level_hash]; rintro ⟨us0, ⟨⟩⟩ m Q X ⟨ds0, hmem0, hQ⟩
  unfold Func.wp lk_list_level_hash_body
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.length)
    (fun s => lkLevelListMemAt s.1 s.2.2 m ∧
      lkLevelListHashAcc s.2.1 s.2.2 = lkLevelListHashAcc 7#64 ds0)
    (fun _ => Eq m) emp
    (fun _L hL => hL (us0, 7#64, ds0) m ⟨hmem0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, acc, ds⟩ m1 ⟨hmem, hacc⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  cases ds with
  | nil =>
    have hsc : isTaggedScalar cur = true := hmem
    have hand := (isTaggedScalar_iff_and1_ne cur).mp hsc
    dsimp only [lkLevelListHashAcc] at hacc
    rw [← hacc] at hQ; clear ih; sym => fsteps
  | cons d rest =>
    rcases hmem with ⟨hns, u, tl, F, hcell, huAt, hrest⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    have hc0 : (cell64 (cur + 8#64) u ⋆ (cell64 (cur + 16#64) tl ⋆ F)) m := by
      framecalc using hcell
    have hc1 : (cell64 (cur + 16#64) tl ⋆ (cell64 (cur + 8#64) u ⋆ F)) m := by
      framecalc using hcell
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨u, cell64 (cur + 16#64) tl ⋆ F, by rw [bv64_add_off0]; exact hc0, ?_⟩
        apply wp_call_of_spec; apply hLH; dsimp only [vals, Arg.val, lkLevelHashSpec]
        refine lkLevelDataSpec_of_at huAt ?_
        apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨tl, cell64 (cur + 8#64) u ⋆ F, by rw [bv64_add_off1]; exact hc1, ?_⟩
        exact ih (tl, lkMixHash acc (lkLvlDataHash d), rest) m (by simp)
          ⟨hrest, hacc⟩ (by rw [sep_emp])

@[expose] def lkListLevelFlagsSpec : Spec [i64] [i32] :=
  fun (us, ()) m Q _ =>
    ∃ ds : List (BitVec 64),
      lkLevelListMemAt us ds m ∧ Q (lkLevelListFlagsAcc 0#32 ds, ()) m

theorem lk_list_level_flags_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec)
    (hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec) :
    ∀ xs m Q X, lkListLevelFlagsSpec xs m Q X → Func.wp Γ lk_list_level_flags.body xs m Q X := by
  dsimp [lk_list_level_flags]; rintro ⟨us0, ⟨⟩⟩ m Q X ⟨ds0, hmem0, hQ⟩
  unfold Func.wp lk_list_level_flags_body
  refine wp_while_record (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × List (BitVec 64))
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.length)
    (fun s => lkLevelListMemAt s.1 s.2.2 m ∧
      lkLevelListFlagsAcc s.2.1 s.2.2 = lkLevelListFlagsAcc 0#32 ds0)
    (fun _ => Eq m) emp
    (fun _L hL => hL (us0, 0#32, ds0) m ⟨hmem0, rfl⟩ (by rw [sep_emp]))
    fun _L ⟨cur, fl, ds⟩ m1 ⟨hmem, hacc⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  cases ds with
  | nil =>
    have hsc : isTaggedScalar cur = true := hmem
    have hand := (isTaggedScalar_iff_and1_ne cur).mp hsc
    dsimp only [lkLevelListFlagsAcc] at hacc
    rw [← hacc] at hQ; clear ih; sym => fsteps
  | cons d rest =>
    rcases hmem with ⟨hns, u, tl, F, hcell, huAt, hrest⟩
    have hand0 := (isTaggedScalar_false_iff_and1_eq cur).mp hns
    have hc0 : (cell64 (cur + 8#64) u ⋆ (cell64 (cur + 16#64) tl ⋆ F)) m := by
      framecalc using hcell
    have hc1 : (cell64 (cur + 16#64) tl ⋆ (cell64 (cur + 8#64) u ⋆ F)) m := by
      framecalc using hcell
    generalize hmvDef : lkLvlDataHasMVar d = mv at hacc
    generalize hpmDef : lkLvlDataHasParam d = pm at hacc
    let fl1 : BitVec 32 := if mv then fl ||| 4#32 else fl
    let fl2 : BitVec 32 := if pm then fl1 ||| 8#32 else fl1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨u, cell64 (cur + 16#64) tl ⋆ F, by rw [bv64_add_off0]; exact hc0, ?_⟩
        refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
          (fun v m2 => v = fl1 ∧ m = m2) ?_ ?_
        · rintro _J1 v1 _ ⟨hv1, rfl⟩
          refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
            (fun v m3 => v = fl2 ∧ m = m3) ?_ ?_
          · rintro _J2 v2 _ ⟨hv2, rfl⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
            refine ⟨tl, cell64 (cur + 8#64) u ⋆ F, by rw [bv64_add_off1]; exact hc1, ?_⟩
            rw [hv2]
            dsimp only [lkLevelListFlagsAcc] at hacc
            rw [hmvDef, hpmDef] at hacc
            exact ih (tl, fl2, rest) m (by simp) ⟨hrest, hacc⟩ (by rw [sep_emp])
          · intro J2 hJ2
            apply wp_call_of_spec; apply hHP; dsimp only [vals, Arg.val, lkLevelHasParamSpec]
            refine lkLevelDataSpec_of_at huAt ?_
            rw [hpmDef]
            cases pm
            · have hbv : v1 = fl2 := by dsimp only [fl2]; exact hv1
              sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
            · have hbv : v1 ||| 8#32 = fl2 := by dsimp only [fl2]; rw [hv1]; rfl
              sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
        · intro J1 hJ1
          apply wp_call_of_spec; apply hHM; dsimp only [vals, Arg.val, lkLevelHasMVarSpec]
          refine lkLevelDataSpec_of_at huAt ?_
          rw [hmvDef]
          cases mv
          · have hbv : fl = fl1 := rfl
            sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
          · have hbv : fl ||| 4#32 = fl1 := rfl
            sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩

/-! ## 4. Leaf / `const` / `mdata` / `proj` `Expr` Constructors -/

@[expose] def lkExprMkFVarSpec : Spec [i64, i64] [i64] :=
  fun (rt, id, ()) m Q _ =>
    ∃ (nh : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkNameHashAt id nh m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, id, ()) m1
          (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆
           cell64 (p + 8#64) id ⋆ cell64 (p + 16#64) (lkExprFVarData nh) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_fvar_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkFVarSpec xs m Q X → Func.wp Γ lk_expr_mk_fvar.body xs m Q X := by
  dsimp [lk_expr_mk_fvar]; rintro ⟨rt, id, ⟨⟩⟩ m Q X ⟨nh, regs, live, rm, R, hNAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_fvar_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
           hp_fit, hnone, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
            clear hQ; sym => fsteps
      · have hcap_ge : 24 ≤ cap := hal_le
        let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
          region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
        obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
          (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
          (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
        simp only [array64, sep_emp] at hm2
        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
              by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
            rw [bv64_add_off0] at hm3
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, cell64 (p + 8#64) id ⋆ FKeep,
              by rw [bv64_add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2; framecalc using hm3,
              fun m3 hm4 => ?_⟩
            rw [bv64_add_sc] at hm4
            change (cell64 (p + 16#64) _ ⋆ _) m3 at hm4
            sym =>
              fsteps
              tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [FKeep] at hm4; unfold lkExprFVarData; framecalc using hm4

@[expose] def lkExprMkMVarSpec : Spec [i64, i64] [i64] :=
  fun (rt, id, ()) m Q _ =>
    ∃ (nh : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkNameHashAt id nh m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, id, ()) m1
          (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 1 8) ⋆
           cell64 (p + 8#64) id ⋆ cell64 (p + 16#64) (lkExprMVarData nh) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_mvar_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkMVarSpec xs m Q X → Func.wp Γ lk_expr_mk_mvar.body xs m Q X := by
  dsimp [lk_expr_mk_mvar]; rintro ⟨rt, id, ⟨⟩⟩ m Q X ⟨nh, regs, live, rm, R, hNAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_mvar_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
           hp_fit, hnone, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
            clear hQ; sym => fsteps
      · have hcap_ge : 24 ≤ cap := hal_le
        let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
          region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
        obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
          (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
          (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
        simp only [array64, sep_emp] at hm2
        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
              by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
            rw [bv64_add_off0] at hm3
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, cell64 (p + 8#64) id ⋆ FKeep,
              by rw [bv64_add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2; framecalc using hm3,
              fun m3 hm4 => ?_⟩
            rw [bv64_add_sc] at hm4
            change (cell64 (p + 16#64) _ ⋆ _) m3 at hm4
            sym =>
              fsteps
              tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [FKeep] at hm4; unfold lkExprMVarData; framecalc using hm4

@[expose] def lkExprMkSortSpec : Spec [i64, i64] [i64] :=
  fun (rt, u, ()) m Q _ =>
    ∃ (ud : BitVec 64) (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (R : Mem 64 → Prop),
      lkLevelDataAt u ud m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 24 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, u, ()) m1
          (fun _ m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
           cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkExprSortData ud) ⋆
           region (p + 24#64) (cap - 24) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_sort_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hLH : Γ.Has "lk_level_hash" lkLevelHashSpec)
    (hHM : Γ.Has "lk_level_has_mvar" lkLevelHasMVarSpec)
    (hHP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkSortSpec xs m Q X → Func.wp Γ lk_expr_mk_sort.body xs m Q X := by
  dsimp [lk_expr_mk_sort]; rintro ⟨rt, u, ⟨⟩⟩ m Q X ⟨ud, regs, live, rm, R, huAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_sort_body
  generalize hmvDef : lkLvlDataHasMVar ud = mv
  generalize hpmDef : lkLvlDataHasParam ud = pm
  let fl1 : BitVec 32 := if mv then 4#32 else 0#32
  let fl2 : BitVec 32 := if pm then fl1 ||| 8#32 else fl1
  apply wp_call_of_spec; apply hLH; dsimp only [vals, Arg.val, lkLevelHashSpec]
  refine lkLevelDataSpec_of_at huAt ?_
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
        (fun v m1 => v = fl1 ∧ m = m1) ?_ ?_
      · rintro _J1 v1 _ ⟨hv1, rfl⟩
        refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
          (fun v m2 => v = fl2 ∧ m = m2) ?_ ?_
        · rintro _J2 v2 _ ⟨hv2, rfl⟩
          apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
          rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
          refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
          rcases hres with ⟨rfl, hoom, hm1⟩ |
              ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
               hp_fit, hnone, hm1⟩
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hQ2 => ?_)
                clear hQ; sym => fsteps
          · have hcap_ge : 24 ≤ cap := hal_le
            let rm' : LkRtMeta :=
              { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
            change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆
              region (p + 16#64) (cap - 16) ⋆ R) m1 at hm1
            obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 16)
              (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆ array64 (p + 8#64) [1#64] ⋆ R)
              (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
            simp only [array64, sep_emp] at hm2
            let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆ region (p + 24#64) (cap - 24) ⋆ R
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, cell64 (p + 16#64) wd ⋆ FKeep,
                  by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
                rw [bv64_add_off0] at hm3
                apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                refine ⟨wd, cell64 (p + 8#64) u ⋆ FKeep,
                  by rw [bv64_add_sc]; change (cell64 (p + 16#64) wd ⋆ _) m2; framecalc using hm3,
                  fun m3 hm4 => ?_⟩
                rw [bv64_add_sc] at hm4
                change (cell64 (p + 16#64) _ ⋆ _) m3 at hm4
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                    dsimp only [FKeep] at hm4
                    have hdeq : lkExprMkDataFlags ((lkMixHash 11#64 (lkLvlDataHash ud)).setWidth 32)
                        (0#64 : BitVec 64).toNat (0#32 : BitVec 32).toNat v2 =
                        lkExprSortData ud := by
                      unfold lkExprSortData; rw [hv2, hmvDef, hpmDef]; rfl
                    rw [← hdeq]; framecalc using hm4
        · intro J2 hJ2
          apply wp_call_of_spec; apply hHP; dsimp only [vals, Arg.val, lkLevelHasParamSpec]
          refine lkLevelDataSpec_of_at huAt ?_
          rw [hpmDef]
          cases pm
          · have hbv : v1 = fl2 := by dsimp only [fl2]; exact hv1
            sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
          · have hbv : v1 ||| 8#32 = fl2 := by dsimp only [fl2]; rw [hv1]; rfl
            sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
      · intro J1 hJ1
        apply wp_call_of_spec; apply hHM; dsimp only [vals, Arg.val, lkLevelHasMVarSpec]
        refine lkLevelDataSpec_of_at huAt ?_
        rw [hmvDef]
        cases mv
        · have hbv : (0#32 : BitVec 32) = fl1 := rfl
          sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
        · have hbv : (0#32 : BitVec 32) ||| 4#32 = fl1 := rfl
          sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩

@[expose] def lkExprMkConstSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, nm, us, ()) m Q _ =>
    ∃ (nh : BitVec 64) (ds : List (BitVec 64))
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt nm nh m ∧
      lkLevelListMemAt us ds m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, nm, ()) m1
          (fun _ m2 =>
            lkDecCoreSpec (rt, us, ()) m2
              (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆
           cell64 (p + 24#64) (lkExprConstData nh ds) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_const_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hLLH : Γ.Has "lk_list_level_hash" lkListLevelHashSpec)
    (hLLF : Γ.Has "lk_list_level_flags" lkListLevelFlagsSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkConstSpec xs m Q X → Func.wp Γ lk_expr_mk_const.body xs m Q X := by
  dsimp [lk_expr_mk_const]
  rintro ⟨rt, nm, us, ⟨⟩⟩ m Q X ⟨nh, ds, regs, live, rm, R, hNAt, hUAt, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_const_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine lkNameHashSpec_of_at hNAt ?_
  apply wp_call_of_spec; apply hLLH; dsimp only [vals, Arg.val, lkListLevelHashSpec]
  refine ⟨ds, hUAt, ?_⟩
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hLLF; dsimp only [vals, Arg.val, lkListLevelFlagsSpec]
      refine ⟨ds, hUAt, ?_⟩
      apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
      apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
      rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
      refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
      rcases hres with ⟨rfl, hoom, hm1⟩ |
          ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
           hp_fit, hnone, hm1⟩
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hdec2 => ?_)
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkDecCoreSpec_mono hdec2 (fun _ m3 hQ3 => ?_)
            clear hQ; sym => fsteps
      · have hcap_ge : 32 ≤ cap := hal_le
        let rm' : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
        change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
          region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
        obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
          (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
            array64 (p + 8#64) [1#64, 1#64] ⋆ R)
          (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
        simp only [array64, sep_emp] at hm2
        have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
        rw [h16] at hm2
        let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
              by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
            rw [bv64_add_off0] at hm3
            apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
            refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
              by rw [bv64_add_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
            rw [bv64_add_off1] at hm4
            apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
            refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆ FKeep,
              by rw [bv64_add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3; framecalc using hm4,
              fun m4 hm5 => ?_⟩
            rw [bv64_add_sc] at hm5
            change (cell64 (p + 24#64) _ ⋆ _) m4 at hm5
            sym =>
              fsteps
              tactic =>
                refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                dsimp only [FKeep] at hm5; unfold lkExprConstData; framecalc using hm5

@[expose] def lkExprMkMDataSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, md, e, ()) m Q _ =>
    ∃ (eHdr : LeanObjHdr) (ed : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt e eHdr ed m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, md, ()) m1
          (fun _ m2 =>
            lkDecCoreSpec (rt, e, ()) m2
              (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆
           cell64 (p + 8#64) md ⋆ cell64 (p + 16#64) e ⋆
           cell64 (p + 24#64) (lkExprMDataData ed) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_mdata_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkMDataSpec xs m Q X → Func.wp Γ lk_expr_mk_mdata.body xs m Q X := by
  dsimp [lk_expr_mk_mdata]
  rintro ⟨rt, md, e, ⟨⟩⟩ m Q X ⟨eHdr, ed, regs, live, rm, R, ⟨Fe, hmE⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_mdata_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨eHdr, ed, Fe, hmE, ?_⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
          have hdeq :
              lkExprMkDataFlags (lkMixHash32 19#32 (ed.setWidth 32))
                (ed >>> (44 : BitVec 64)).toNat
                ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
                (((ed >>> (40 : BitVec 64)) &&& 15#64).setWidth 32) =
              lkExprMDataData ed := by
            unfold lkExprMDataData lkDataHash lkDataLooseBVarRange
            have hdlt := bv64_depth_lt_256 ed
            have hdp : ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat =
                lkDataApproxDepth ed + 1 := by
              rw [BitVec.toNat_add, bv64_depth_sw32_toNat ed,
                show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
            rw [hdp]; rfl
          apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
          rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
          refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
          rcases hres with ⟨rfl, hoom, hm1⟩ |
              ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
               hp_fit, hnone, hm1⟩
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hdec2 => ?_)
                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                refine lkDecCoreSpec_mono hdec2 (fun _ m3 hQ3 => ?_)
                clear hQ; sym => fsteps
          · have hcap_ge : 32 ≤ cap := hal_le
            let rm' : LkRtMeta :=
              { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
            change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆ array64 (p + 8#64) [1#64, 1#64] ⋆
              region (p + 24#64) (cap - 24) ⋆ R) m1 at hm1
            obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 24)
              (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆
                array64 (p + 8#64) [1#64, 1#64] ⋆ R)
              (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
            simp only [array64, sep_emp] at hm2
            have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
            rw [h16] at hm2
            let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
              LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 10 2 8) ⋆ region (p + 32#64) (cap - 32) ⋆ R
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                  by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2, fun m2 hm3 => ?_⟩
                rw [bv64_add_off0] at hm3
                apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                refine ⟨1#64, cell64 (p + 8#64) md ⋆ cell64 (p + 24#64) wd ⋆ FKeep,
                  by rw [bv64_add_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
                rw [bv64_add_off1] at hm4
                apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                refine ⟨wd, cell64 (p + 8#64) md ⋆ cell64 (p + 16#64) e ⋆ FKeep,
                  by rw [bv64_add_sc]; change (cell64 (p + 24#64) wd ⋆ _) m3; framecalc using hm4,
                  fun m4 hm5 => ?_⟩
                rw [bv64_add_sc] at hm5
                change (cell64 (p + 24#64) _ ⋆ _) m4 at hm5
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                    dsimp only [FKeep] at hm5; rw [← hdeq]; framecalc using hm5

@[expose] def lkExprMkProjSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, sname, idx, e, ()) m Q _ =>
    ∃ (snH idxH : BitVec 64) (eHdr : LeanObjHdr) (ed : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkNameHashAt sname snH m ∧
      lkNatModU64At idx idxH m ∧
      lkExprObjDataAt e eHdr ed m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 40 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, sname, ()) m1
          (fun _ m2 =>
            lkDecCoreSpec (rt, idx, ()) m2
              (fun _ m3 =>
                lkDecCoreSpec (rt, e, ()) m3
                  (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          40 ≤ cap ∧ cap = allocCap 40 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆
           cell64 (p + 8#64) sname ⋆ cell64 (p + 16#64) idx ⋆ cell64 (p + 24#64) e ⋆
           cell64 (p + 32#64) (lkExprProjData snH idxH ed) ⋆
           region (p + 40#64) (cap - 40) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_proj_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkProjSpec xs m Q X → Func.wp Γ lk_expr_mk_proj.body xs m Q X := by
  dsimp [lk_expr_mk_proj]
  rintro ⟨rt, sname, idx, e, ⟨⟩⟩ m Q X
    ⟨snH, idxH, eHdr, ed, regs, live, rm, R, hSnAt, hIdxAt, ⟨Fe, hmE⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_proj_body
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨eHdr, ed, Fe, hmE, ?_⟩
  refine wp_join_state1 (t := i64) (α := Unit) (fun _ => idxH)
    (fun _ m1 => m1 = m)
    (fun _ _ m1 hm1 => ?_)
    (fun Jidx hJidx => ?_)
  · subst hm1
    apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
    refine lkNameHashSpec_of_at hSnAt ?_
    apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
    apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hMkData; dsimp only [vals, Arg.val, lkExprMkDataSpec]
            have hdeq :
                lkExprMkDataFlags
                  (lkMixHash32 ((lkMixHash 23#64 (lkMixHash snH idxH)).setWidth 32)
                    (ed.setWidth 32))
                  (ed >>> (44 : BitVec 64)).toNat
                  ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat
                  (((ed >>> (40 : BitVec 64)) &&& 15#64).setWidth 32) =
                lkExprProjData snH idxH ed := by
              unfold lkExprProjData lkDataHash lkDataLooseBVarRange
              have hdlt := bv64_depth_lt_256 ed
              have hdp : ((((ed >>> (32 : BitVec 64)) &&& 255#64).setWidth 32) + 1#32).toNat =
                  lkDataApproxDepth ed + 1 := by
                rw [BitVec.toNat_add, bv64_depth_sw32_toNat ed,
                  show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
              rw [hdp]; rfl
            apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
            rw [ite_eq_right (by unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
            refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
            rcases hres with ⟨rfl, hoom, hm1⟩ |
                ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hcap16, hcap_al,
                 hp_fit, hnone, hm1⟩
            · sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine lkDecCoreSpec_mono (hOom m1 hoom hm1) (fun _ m2 hdec2 => ?_)
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine lkDecCoreSpec_mono hdec2 (fun _ m3 hdec3 => ?_)
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine lkDecCoreSpec_mono hdec3 (fun _ m4 hQ4 => ?_)
                  clear hQ; sym => fsteps
            · have hcap_ge : 40 ≤ cap := hal_le
              let rm' : LkRtMeta :=
                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
              change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆
                array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
                region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
              obtain ⟨wd, hm2⟩ := lkCtorRegion_split8 (p := p) (off := 32)
                (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                  LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆
                  array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ R)
                (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
              simp only [array64, sep_emp] at hm2
              have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
              have h24 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
              rw [h16, h24] at hm2
              let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆ lkRtMetaMem rt rm' ⋆
                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 11 3 8) ⋆
                region (p + 40#64) (cap - 40) ⋆ R
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
                    cell64 (p + 32#64) wd ⋆ FKeep,
                    by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2,
                    fun m2 hm3 => ?_⟩
                  rw [bv64_add_off0] at hm3
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, cell64 (p + 8#64) sname ⋆ cell64 (p + 24#64) 1#64 ⋆
                    cell64 (p + 32#64) wd ⋆ FKeep,
                    by rw [bv64_add_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
                  rw [bv64_add_off1] at hm4
                  apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
                  refine ⟨1#64, cell64 (p + 8#64) sname ⋆ cell64 (p + 16#64) idx ⋆
                    cell64 (p + 32#64) wd ⋆ FKeep,
                    by rw [bv64_add_off2]; framecalc using hm4, fun m4 hm5 => ?_⟩
                  rw [bv64_add_off2] at hm5
                  apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                  refine ⟨wd, cell64 (p + 8#64) sname ⋆ cell64 (p + 16#64) idx ⋆
                    cell64 (p + 24#64) e ⋆ FKeep,
                    by rw [bv64_add_sc]; change (cell64 (p + 32#64) wd ⋆ _) m4; framecalc using hm5,
                    fun m5 hm6 => ?_⟩
                  rw [bv64_add_sc] at hm6
                  change (cell64 (p + 32#64) _ ⋆ _) m5 at hm6
                  sym =>
                    fsteps
                    tactic =>
                      refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac, hnone, ?_⟩
                      dsimp only [FKeep] at hm6; rw [← hdeq]; framecalc using hm6
  · dsimp only [lkNatModU64At] at hIdxAt
    by_cases hsc : isTaggedScalar idx = true
    · have hand := (isTaggedScalar_iff_and1_ne idx).mp hsc
      rw [ite_eq_left hsc] at hIdxAt; unfold lkUnbox at hIdxAt; subst hIdxAt
      sym => fsteps; tactic => exact hJidx () m rfl
    · have hand0 := (isTaggedScalar_false_iff_and1_eq idx).mp (Bool.eq_false_iff.mpr hsc)
      rw [ite_eq_right hsc] at hIdxAt; rcases hIdxAt with ⟨mpSize, mpD, Fidx, hbr⟩
      by_cases hz : mpSize = 0#32
      · rw [ite_eq_left hz] at hbr; rcases hbr with ⟨hmi, rfl⟩
        sym => fsteps; tactic => exact hJidx () m rfl
      · rw [ite_eq_right hz] at hbr
        sym => fsteps; tactic => exact hJidx () m rfl

/-! ## 5. Binder `Expr` Constructors (`lk_expr_mk_lam`, `lk_expr_mk_forall`, `lk_expr_mk_let`) -/

@[expose] def lkExprMkBinderSpec (tag : Nat) (seed : BitVec 32) :
    Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, body, bi, ()) m Q _ =>
    ∃ (tHdr bHdr : LeanObjHdr) (td bd : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt ty tHdr td m ∧
      lkExprObjDataAt body bHdr bd m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 48 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, nm, ()) m1
          (fun _ m2 =>
            lkDecCoreSpec (rt, ty, ()) m2
              (fun _ m3 =>
                lkDecCoreSpec (rt, body, ()) m3
                  (fun _ m4 => Q (0#64, ()) m4) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          48 ≤ cap ∧ cap = allocCap 48 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
           cell64 (p + 32#64) (lkExprBinderData seed td bd) ⋆
           cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
           region (p + 41#64) (cap - 41) ⋆ R) m') →
        Q (p, ()) m')

private theorem bv64_pred_toNat (x : BitVec 64) :
    (if 0 < x.toNat then x - 1#64 else 0#64).toNat = x.toNat - 1 := by
  by_cases hx : 0 < x.toNat
  · rw [ite_eq_left hx, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega)]
    rfl
  · rw [ite_eq_right hx]; change 0 = x.toNat - 1; omega

private theorem bv64_max_toNat (x y : BitVec 64) :
    (if y.toNat < x.toNat then x else y).toNat = Nat.max x.toNat y.toNat := by
  simp only [Nat.max_def]
  by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left h]; split <;> omega
  · rw [ite_eq_right h]; split <;> omega

private theorem bv32_max_toNat (x y : BitVec 32) :
    (if y.toNat < x.toNat then x else y).toNat = Nat.max x.toNat y.toNat := by
  simp only [Nat.max_def]
  by_cases h : y.toNat < x.toNat
  · rw [ite_eq_left h]; split <;> omega
  · rw [ite_eq_right h]; split <;> omega

theorem lk_expr_mk_lam_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkBinderSpec 6 29#32 xs m Q X → Func.wp Γ lk_expr_mk_lam.body xs m Q X := by
  dsimp [lk_expr_mk_lam]
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X
    ⟨tHdr, bHdr, td, bd, regs, live, rm, R, ⟨Ft, hmT⟩, ⟨Fb, hmB⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_lam_body
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, bbBv]; rw [bv64_max_toNat, bv64_pred_toNat]; rfl
  have hdp_tn :
      (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256 td; have hlt2 := bv64_depth_lt_256 bd
    have hm_tn : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, tdd, bdd]; rw [bv32_max_toNat, bv64_depth_sw32_toNat, bv64_depth_sw32_toNat]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
              · rintro _J1 vbb _ ⟨hvbb, rfl⟩
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
                · rintro _J2 vbvr _ ⟨hvbvr, rfl⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                        (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
                      · rintro _J3 vmd _ ⟨hvmd, rfl⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hMkData
                            dsimp only [vals, Arg.val, lkExprMkDataSpec]
                            apply wp_call_of_spec; apply hAlloc
                            dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                            rw [ite_eq_right (by
                              unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                            refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                            rcases hres with ⟨rfl, hoom, hm1⟩ |
                                ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                 hcap16, hcap_al, hp_fit, hnone, hm1⟩
                            · sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkDecCoreSpec_mono (hOom m1 hoom hm1)
                                    (fun _ m2 hdec2 => ?_)
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkDecCoreSpec_mono hdec2 (fun _ m3 hdec3 => ?_)
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkDecCoreSpec_mono hdec3 (fun _ m4 hQ4 => ?_)
                                  clear hQ; sym => fsteps
                            · have hcap_ge : 48 ≤ cap := hal_le
                              let rm' : LkRtMeta :=
                                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                              change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 9) ⋆
                                array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
                                region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
                              obtain ⟨wd, b8, hm2⟩ :=
                                lkCtorRegion_split9 (p := p) (off := 32) (cap := cap)
                                  (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                    lkRtMetaMem rt rm' ⋆
                                    LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 9) ⋆
                                    array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ R)
                                  (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                              simp only [array64, sep_emp] at hm2
                              have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
                              have h24 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
                              rw [h16, h24] at hm2
                              let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 6 3 9) ⋆
                                region (p + 41#64) (cap - 41) ⋆ R
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hSet
                                  dsimp only [vals, Arg.val, lkCtorSetSpec]
                                  refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆
                                    cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) wd ⋆
                                    cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2,
                                    fun m2 hm3 => ?_⟩
                                  rw [bv64_add_off0] at hm3
                                  apply wp_call_of_spec; apply hSet
                                  dsimp only [vals, Arg.val, lkCtorSetSpec]
                                  refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) 1#64 ⋆
                                    cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
                                  rw [bv64_add_off1] at hm4
                                  apply wp_call_of_spec; apply hSet
                                  dsimp only [vals, Arg.val, lkCtorSetSpec]
                                  refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                    cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_off2]; framecalc using hm4, fun m4 hm5 => ?_⟩
                                  rw [bv64_add_off2] at hm5
                                  apply wp_call_of_spec; apply hSetU64
                                  dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                  refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                    cell64 (p + 24#64) body ⋆
                                    cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_sc]
                                       change (cell64 (p + 32#64) wd ⋆ _) m4
                                       framecalc using hm5, fun m5 hm6 => ?_⟩
                                  rw [bv64_add_sc] at hm6
                                  change (cell64 (p + 32#64) _ ⋆ _) m5 at hm6
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hSetU8
                                      dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                                      refine ⟨b8, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                        cell64 (p + 24#64) body ⋆ cell64 (p + 32#64) _ ⋆ FKeep,
                                        by rw [bv64_add_sc]
                                           change (cell (t := i8) (p + 40#64) b8 ⋆ _) m5
                                           framecalc using hm6, fun m6 hm7 => ?_⟩
                                      rw [bv64_add_sc] at hm7
                                      change (cell (t := i8) (p + 40#64) _ ⋆ _) m6 at hm7
                                      sym =>
                                        fsteps
                                        tactic =>
                                          refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns,
                                            hal_le, hcap_ac, hnone, ?_⟩
                                          have hdeq : lkExprMkDataFlags
                                              (lkMixHash32 (lkMixHash32 29#32 (td.setWidth 32))
                                                (bd.setWidth 32))
                                              vbvr.toNat (vmd + 1#32).toNat
                                              (((td ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth
                                                32) =
                                              lkExprBinderData 29#32 td bd := by
                                            rw [hvbvr, hvmd, hbvr_tn, hdp_tn]
                                            unfold lkExprBinderData lkDataHash; rfl
                                          dsimp only [FKeep] at hm7
                                          rw [← hdeq]; framecalc using hm7
                      · intro J3 hJ3
                        by_cases hgt : bdd.toNat < tdd.toNat
                        · have hult : bdd.ult tdd = true := by unfold BitVec.ult; simp [hgt]
                          have hbv : tdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_left hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun _ => hJ3 _ m ⟨hbv, rfl⟩,
                             fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                        · have hult : bdd.ult tdd = false := by unfold BitVec.ult; simp [hgt]
                          have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                             fun _ => hJ3 _ m ⟨hbv, rfl⟩⟩
                · intro J2 hJ2
                  by_cases hgt : bbBv.toNat < (td >>> (44 : BitVec 64)).toNat
                  · have hult : vbb.ult (td >>> (44 : BitVec 64)) = true := by
                      rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = true
                      exact decide_eq_true hgt
                    have hbv : td >>> (44 : BitVec 64) = bvrBv := by
                      dsimp only [bvrBv]; rw [ite_eq_left hgt]
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun _ => hJ2 _ m ⟨hbv, rfl⟩,
                       fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                  · have hult : vbb.ult (td >>> (44 : BitVec 64)) = false := by
                      rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = false
                      exact decide_eq_false hgt
                    have hbv : vbb = bvrBv := by
                      rw [hvbb]; dsimp only [bvrBv]; rw [ite_eq_right hgt]
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                       fun _ => hJ2 _ m ⟨hbv, rfl⟩⟩
              · intro J1 hJ1
                by_cases hgt : 0 < (bd >>> (44 : BitVec 64)).toNat
                · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
                    unfold BitVec.ult; change decide (0 < _) = true; exact decide_eq_true hgt
                  have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
                    dsimp only [bbBv]; rw [ite_eq_left hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ1 _ m ⟨hbv, rfl⟩),
                     fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
                    unfold BitVec.ult; change decide (0 < _) = false; exact decide_eq_false hgt
                  have hbv : (0#64 : BitVec 64) = bbBv := by
                    dsimp only [bbBv]; rw [ite_eq_right hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                     fun _ => hJ1 _ m ⟨hbv, rfl⟩⟩

theorem lk_expr_mk_forall_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkBinderSpec 7 31#32 xs m Q X →
      Func.wp Γ lk_expr_mk_forall.body xs m Q X := by
  dsimp [lk_expr_mk_forall]
  rintro ⟨rt, nm, ty, body, bi, ⟨⟩⟩ m Q X
    ⟨tHdr, bHdr, td, bd, regs, live, rm, R, ⟨Ft, hmT⟩, ⟨Fb, hmB⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_forall_body
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let bvrBv : BitVec 64 :=
    if bbBv.toNat < (td >>> (44 : BitVec 64)).toNat then td >>> (44 : BitVec 64) else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let mdBv : BitVec 32 := if bdd.toNat < tdd.toNat then tdd else bdd
  have hbvr_tn : bvrBv.toNat = Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, bbBv]; rw [bv64_max_toNat, bv64_pred_toNat]; rfl
  have hdp_tn :
      (mdBv + 1#32).toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256 td; have hlt2 := bv64_depth_lt_256 bd
    have hm_tn : mdBv.toNat = Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) := by
      dsimp only [mdBv, tdd, bdd]; rw [bv32_max_toNat, bv64_depth_sw32_toNat, bv64_depth_sw32_toNat]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> omega)]
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                (fun v m1 => v = bbBv ∧ m = m1) ?_ ?_
              · rintro _J1 vbb _ ⟨hvbb, rfl⟩
                refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                  (fun v m2 => v = bvrBv ∧ m = m2) ?_ ?_
                · rintro _J2 vbvr _ ⟨hvbvr, rfl⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                        (fun v m3 => v = mdBv ∧ m = m3) ?_ ?_
                      · rintro _J3 vmd _ ⟨hvmd, rfl⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hMkData
                            dsimp only [vals, Arg.val, lkExprMkDataSpec]
                            apply wp_call_of_spec; apply hAlloc
                            dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                            rw [ite_eq_right (by
                              unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize; decide)]
                            refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                            rcases hres with ⟨rfl, hoom, hm1⟩ |
                                ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le, hcap_ac,
                                 hcap16, hcap_al, hp_fit, hnone, hm1⟩
                            · sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkDecCoreSpec_mono (hOom m1 hoom hm1)
                                    (fun _ m2 hdec2 => ?_)
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkDecCoreSpec_mono hdec2 (fun _ m3 hdec3 => ?_)
                                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                  refine lkDecCoreSpec_mono hdec3 (fun _ m4 hQ4 => ?_)
                                  clear hQ; sym => fsteps
                            · have hcap_ge : 48 ≤ cap := hal_le
                              let rm' : LkRtMeta :=
                                { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                              change (MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
                                array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆
                                region (p + 32#64) (cap - 32) ⋆ R) m1 at hm1
                              obtain ⟨wd, b8, hm2⟩ :=
                                lkCtorRegion_split9 (p := p) (off := 32) (cap := cap)
                                  (F := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                    lkRtMetaMem rt rm' ⋆
                                    LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
                                    array64 (p + 8#64) [1#64, 1#64, 1#64] ⋆ R)
                                  (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                              simp only [array64, sep_emp] at hm2
                              have h16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
                              have h24 : p + 16#64 + 8 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
                              rw [h16, h24] at hm2
                              let FKeep := MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                lkRtMetaMem rt rm' ⋆
                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
                                region (p + 41#64) (cap - 41) ⋆ R
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hSet
                                  dsimp only [vals, Arg.val, lkCtorSetSpec]
                                  refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆
                                    cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) wd ⋆
                                    cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_off0]; dsimp only [FKeep]; framecalc using hm2,
                                    fun m2 hm3 => ?_⟩
                                  rw [bv64_add_off0] at hm3
                                  apply wp_call_of_spec; apply hSet
                                  dsimp only [vals, Arg.val, lkCtorSetSpec]
                                  refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 24#64) 1#64 ⋆
                                    cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_off1]; framecalc using hm3, fun m3 hm4 => ?_⟩
                                  rw [bv64_add_off1] at hm4
                                  apply wp_call_of_spec; apply hSet
                                  dsimp only [vals, Arg.val, lkCtorSetSpec]
                                  refine ⟨1#64, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                    cell64 (p + 32#64) wd ⋆ cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_off2]; framecalc using hm4, fun m4 hm5 => ?_⟩
                                  rw [bv64_add_off2] at hm5
                                  apply wp_call_of_spec; apply hSetU64
                                  dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                  refine ⟨wd, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                    cell64 (p + 24#64) body ⋆
                                    cell (t := i8) (p + 40#64) b8 ⋆ FKeep,
                                    by rw [bv64_add_sc]
                                       change (cell64 (p + 32#64) wd ⋆ _) m4
                                       framecalc using hm5, fun m5 hm6 => ?_⟩
                                  rw [bv64_add_sc] at hm6
                                  change (cell64 (p + 32#64) _ ⋆ _) m5 at hm6
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hSetU8
                                      dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                                      refine ⟨b8, cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
                                        cell64 (p + 24#64) body ⋆ cell64 (p + 32#64) _ ⋆ FKeep,
                                        by rw [bv64_add_sc]
                                           change (cell (t := i8) (p + 40#64) b8 ⋆ _) m5
                                           framecalc using hm6, fun m6 hm7 => ?_⟩
                                      rw [bv64_add_sc] at hm7
                                      change (cell (t := i8) (p + 40#64) _ ⋆ _) m6 at hm7
                                      sym =>
                                        fsteps
                                        tactic =>
                                          refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns,
                                            hal_le, hcap_ac, hnone, ?_⟩
                                          have hdeq : lkExprMkDataFlags
                                              (lkMixHash32 (lkMixHash32 31#32 (td.setWidth 32))
                                                (bd.setWidth 32))
                                              vbvr.toNat (vmd + 1#32).toNat
                                              (((td ||| bd) >>> (40 : BitVec 64) &&& 15#64).setWidth
                                                32) =
                                              lkExprBinderData 31#32 td bd := by
                                            rw [hvbvr, hvmd, hbvr_tn, hdp_tn]
                                            unfold lkExprBinderData lkDataHash; rfl
                                          dsimp only [FKeep] at hm7
                                          rw [← hdeq]; framecalc using hm7
                      · intro J3 hJ3
                        by_cases hgt : bdd.toNat < tdd.toNat
                        · have hult : bdd.ult tdd = true := by unfold BitVec.ult; simp [hgt]
                          have hbv : tdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_left hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun _ => hJ3 _ m ⟨hbv, rfl⟩,
                             fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                        · have hult : bdd.ult tdd = false := by unfold BitVec.ult; simp [hgt]
                          have hbv : bdd = mdBv := by dsimp only [mdBv]; rw [ite_eq_right hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                             fun _ => hJ3 _ m ⟨hbv, rfl⟩⟩
                · intro J2 hJ2
                  by_cases hgt : bbBv.toNat < (td >>> (44 : BitVec 64)).toNat
                  · have hult : vbb.ult (td >>> (44 : BitVec 64)) = true := by
                      rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = true
                      exact decide_eq_true hgt
                    have hbv : td >>> (44 : BitVec 64) = bvrBv := by
                      dsimp only [bvrBv]; rw [ite_eq_left hgt]
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun _ => hJ2 _ m ⟨hbv, rfl⟩,
                       fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                  · have hult : vbb.ult (td >>> (44 : BitVec 64)) = false := by
                      rw [hvbb]; unfold BitVec.ult; change decide (_ < _) = false
                      exact decide_eq_false hgt
                    have hbv : vbb = bvrBv := by
                      rw [hvbb]; dsimp only [bvrBv]; rw [ite_eq_right hgt]
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                       fun _ => hJ2 _ m ⟨hbv, rfl⟩⟩
              · intro J1 hJ1
                by_cases hgt : 0 < (bd >>> (44 : BitVec 64)).toNat
                · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
                    unfold BitVec.ult; change decide (0 < _) = true; exact decide_eq_true hgt
                  have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
                    dsimp only [bbBv]; rw [ite_eq_left hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ1 _ m ⟨hbv, rfl⟩),
                     fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
                    unfold BitVec.ult; change decide (0 < _) = false; exact decide_eq_false hgt
                  have hbv : (0#64 : BitVec 64) = bbBv := by
                    dsimp only [bbBv]; rw [ite_eq_right hgt]
                  exact FC.Head.head_wp_cmp_ugt rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                     fun _ => hJ1 _ m ⟨hbv, rfl⟩⟩

@[expose] def lkExprMkLetSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, nm, ty, val, body, nondep, ()) m Q _ =>
    ∃ (tHdr vHdr bHdr : LeanObjHdr) (td vd bd : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt ty tHdr td m ∧
      lkExprObjDataAt val vHdr vd m ∧
      lkExprObjDataAt body bHdr bd m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 56 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, nm, ()) m1
          (fun _ m2 =>
            lkDecCoreSpec (rt, ty, ()) m2
              (fun _ m3 =>
                lkDecCoreSpec (rt, val, ()) m3
                  (fun _ m4 =>
                    lkDecCoreSpec (rt, body, ()) m4
                      (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          56 ≤ cap ∧ cap = allocCap 56 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
           cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆
           cell64 (p + 24#64) val ⋆ cell64 (p + 32#64) body ⋆
           cell64 (p + 40#64) (lkExprLetData td vd bd nondep) ⋆
           cell (t := i8) (p + 48#64) (if nondep != 0#32 then 1#8 else 0#8) ⋆
           region (p + 49#64) (cap - 49) ⋆ R) m') →
        Q (p, ()) m')

theorem lk_expr_mk_let_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU8 : Γ.Has "lk_ctor_set_uint8" lkCtorSetU8Spec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hED : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hMix32 : Γ.Has "lk_mix_hash32" lkMixHash32Spec)
    (hMkData : Γ.Has "lk_expr_mk_data" lkExprMkDataSpec) :
    ∀ xs m Q X, lkExprMkLetSpec xs m Q X → Func.wp Γ lk_expr_mk_let.body xs m Q X := by
  dsimp [lk_expr_mk_let]
  rintro ⟨rt, nm, ty, val, body, nondep, ⟨⟩⟩ m Q X
    ⟨tHdr, vHdr, bHdr, td, vd, bd, regs, live, rm, R,
     ⟨Ft, hmT⟩, ⟨Fv, hmV⟩, ⟨Fb, hmB⟩, hm, hOom, hQ⟩
  unfold Func.wp lk_expr_mk_let_body
  let ndBv : BitVec 32 := if nondep != 0#32 then 1#32 else 0#32
  let seedBv : BitVec 32 := if nondep != 0#32 then 41#32 else 37#32
  let bbBv : BitVec 64 :=
    if 0 < (bd >>> (44 : BitVec 64)).toNat then (bd >>> (44 : BitVec 64)) - 1#64 else 0#64
  let m1Bv : BitVec 64 := if (vd >>> (44 : BitVec 64)).toNat < (td >>> (44 : BitVec 64)).toNat
    then td >>> (44 : BitVec 64) else vd >>> (44 : BitVec 64)
  let bvrBv : BitVec 64 := if bbBv.toNat < m1Bv.toNat then m1Bv else bbBv
  let tdd : BitVec 32 := ((td >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let vdd : BitVec 32 := ((vd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let bdd : BitVec 32 := ((bd >>> (32 : BitVec 64)) &&& 255#64).setWidth 32
  let d1Bv : BitVec 32 := if vdd.toNat < tdd.toNat then tdd else vdd
  let mdBv : BitVec 32 := if bdd.toNat < d1Bv.toNat then d1Bv else bdd
  have hbvr_tn : bvrBv.toNat =
      Nat.max (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange vd))
        (lkDataLooseBVarRange bd - 1) := by
    dsimp only [bvrBv, m1Bv, bbBv]; rw [bv64_max_toNat, bv64_max_toNat, bv64_pred_toNat]; rfl
  have hdp_tn : (mdBv + 1#32).toNat =
      Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
        (lkDataApproxDepth bd) + 1 := by
    have hlt1 := bv64_depth_lt_256 td; have hlt2 := bv64_depth_lt_256 vd
    have hlt3 := bv64_depth_lt_256 bd
    have hm_tn : mdBv.toNat =
        Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd))
          (lkDataApproxDepth bd) := by
      dsimp only [mdBv, d1Bv, tdd, vdd, bdd]
      rw [bv32_max_toNat, bv32_max_toNat, bv64_depth_sw32_toNat, bv64_depth_sw32_toNat,
        bv64_depth_sw32_toNat]
    rw [BitVec.toNat_add, hm_tn, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by simp only [Nat.max_def]; split <;> (try split) <;> omega)]
  have hnd8 : ndBv.setWidth 8 = (if nondep != 0#32 then 1#8 else 0#8) := by
    dsimp only [ndBv]; cases (nondep != 0#32) <;> rfl
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨tHdr, td, Ft, hmT, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨vHdr, vd, Fv, hmV, ?_⟩
  apply wp_call_of_spec; apply hED; dsimp only [vals, Arg.val, lkExprDataSpec]
  refine ⟨bHdr, bd, Fb, hmB, ?_⟩
  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
    (fun v m1 => v = ndBv ∧ m = m1) ?_ ?_
  · rintro _J0 vnd _ ⟨hvnd, rfl⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m2 => v = seedBv ∧ m = m2) ?_ ?_
    · rintro _Js vseed _ ⟨hvseed, rfl⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hMix32; dsimp only [vals, Arg.val, lkMixHash32Spec]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                        (fun v m3 => v = bbBv ∧ m = m3) ?_ ?_
                      · rintro _J1 vbb _ ⟨hvbb, rfl⟩
                        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                          (fun v m4 => v = m1Bv ∧ m = m4) ?_ ?_
                        · rintro _J2 vm1 _ ⟨hvm1, rfl⟩
                          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                            (fun v m5 => v = bvrBv ∧ m = m5) ?_ ?_
                          · rintro _J3 vbvr _ ⟨hvbvr, rfl⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                                  (fun v m6 => v = d1Bv ∧ m = m6) ?_ ?_
                                · rintro _J4 vd1 _ ⟨hvd1, rfl⟩
                                  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
                                    (fun v m7 => v = mdBv ∧ m = m7) ?_ ?_
                                  · rintro _J5 vmd _ ⟨hvmd, rfl⟩
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hMkData
                                        dsimp only [vals, Arg.val, lkExprMkDataSpec]
                                        apply wp_call_of_spec; apply hAlloc
                                        dsimp only [vals, Arg.val, lkAllocCtorRegionSpec]
                                        rw [ite_eq_right (by
                                          unfold lkMaxCtorTag lkMaxCtorNumObjs lkMaxCtorScalarsSize
                                          decide)]
                                        refine ⟨regs, live, rm, R, hm, fun p m1 hres => ?_⟩
                                        rcases hres with ⟨rfl, hoom, hm1⟩ |
                                            ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns, hal_le,
                                             hcap_ac, hcap16, hcap_al, hp_fit, hnone, hm1⟩
                                        · sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_call_of_spec; apply hDec
                                              dsimp only [vals, Arg.val]
                                              refine lkDecCoreSpec_mono (hOom m1 hoom hm1)
                                                (fun _ m2 hdec2 => ?_)
                                              apply wp_call_of_spec; apply hDec
                                              dsimp only [vals, Arg.val]
                                              refine lkDecCoreSpec_mono hdec2
                                                (fun _ m3 hdec3 => ?_)
                                              apply wp_call_of_spec; apply hDec
                                              dsimp only [vals, Arg.val]
                                              refine lkDecCoreSpec_mono hdec3
                                                (fun _ m4 hdec4 => ?_)
                                              apply wp_call_of_spec; apply hDec
                                              dsimp only [vals, Arg.val]
                                              refine lkDecCoreSpec_mono hdec4
                                                (fun _ m5 hQ5 => ?_)
                                              clear hQ; sym => fsteps
                                        · have hcap_ge : 56 ≤ cap := hal_le
                                          let rm' : LkRtMeta :=
                                            { rm with liveObjs :=
                                                (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
                                          change (MultiHeapInv rt regs'
                                              (AllocMap.insert live p cap) ⋆
                                            lkRtMetaMem rt rm' ⋆
                                            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                            array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆
                                            region (p + 40#64) (cap - 40) ⋆ R) m1 at hm1
                                          obtain ⟨wd, b8, hm2⟩ :=
                                            lkCtorRegion_split9 (p := p) (off := 40) (cap := cap)
                                              (F := MultiHeapInv rt regs'
                                                  (AllocMap.insert live p cap) ⋆
                                                lkRtMetaMem rt rm' ⋆
                                                LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                                array64 (p + 8#64) [1#64, 1#64, 1#64, 1#64] ⋆ R)
                                              (by omega) (by omega) (sep_cast hm1 (by ac_rfl))
                                          simp only [array64, sep_emp] at hm2
                                          have h16 : p + 8#64 + 8 = p + 16#64 := by
                                            rw [BitVec.add_assoc]; rfl
                                          have h24 : p + 16#64 + 8 = p + 24#64 := by
                                            rw [BitVec.add_assoc]; rfl
                                          have h32 : p + 24#64 + 8 = p + 32#64 := by
                                            rw [BitVec.add_assoc]; rfl
                                          rw [h16, h24, h32] at hm2
                                          let FKeep :=
                                            MultiHeapInv rt regs' (AllocMap.insert live p cap) ⋆
                                            lkRtMetaMem rt rm' ⋆
                                            LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 8 4 9) ⋆
                                            region (p + 49#64) (cap - 49) ⋆ R
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_call_of_spec; apply hSet
                                              dsimp only [vals, Arg.val, lkCtorSetSpec]
                                              refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆
                                                cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆
                                                cell64 (p + 40#64) wd ⋆
                                                cell (t := i8) (p + 48#64) b8 ⋆ FKeep,
                                                by rw [bv64_add_off0]; dsimp only [FKeep]
                                                   framecalc using hm2, fun m2 hm3 => ?_⟩
                                              rw [bv64_add_off0] at hm3
                                              apply wp_call_of_spec; apply hSet
                                              dsimp only [vals, Arg.val, lkCtorSetSpec]
                                              refine ⟨1#64, cell64 (p + 8#64) nm ⋆
                                                cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆
                                                cell64 (p + 40#64) wd ⋆
                                                cell (t := i8) (p + 48#64) b8 ⋆ FKeep,
                                                by rw [bv64_add_off1]; framecalc using hm3,
                                                fun m3 hm4 => ?_⟩
                                              rw [bv64_add_off1] at hm4
                                              apply wp_call_of_spec; apply hSet
                                              dsimp only [vals, Arg.val, lkCtorSetSpec]
                                              refine ⟨1#64, cell64 (p + 8#64) nm ⋆
                                                cell64 (p + 16#64) ty ⋆ cell64 (p + 32#64) 1#64 ⋆
                                                cell64 (p + 40#64) wd ⋆
                                                cell (t := i8) (p + 48#64) b8 ⋆ FKeep,
                                                by rw [bv64_add_off2]; framecalc using hm4,
                                                fun m4 hm5 => ?_⟩
                                              rw [bv64_add_off2] at hm5
                                              apply wp_call_of_spec; apply hSet
                                              dsimp only [vals, Arg.val, lkCtorSetSpec]
                                              refine ⟨1#64, cell64 (p + 8#64) nm ⋆
                                                cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) val ⋆
                                                cell64 (p + 40#64) wd ⋆
                                                cell (t := i8) (p + 48#64) b8 ⋆ FKeep,
                                                by rw [bv64_add_off3]; framecalc using hm5,
                                                fun m5 hm6 => ?_⟩
                                              rw [bv64_add_off3] at hm6
                                              apply wp_call_of_spec; apply hSetU64
                                              dsimp only [vals, Arg.val, lkCtorSetU64Spec]
                                              refine ⟨wd, cell64 (p + 8#64) nm ⋆
                                                cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) val ⋆
                                                cell64 (p + 32#64) body ⋆
                                                cell (t := i8) (p + 48#64) b8 ⋆ FKeep,
                                                by rw [bv64_add_sc]
                                                   change (cell64 (p + 40#64) wd ⋆ _) m5
                                                   framecalc using hm6, fun m6 hm7 => ?_⟩
                                              rw [bv64_add_sc] at hm7
                                              change (cell64 (p + 40#64) _ ⋆ _) m6 at hm7
                                              apply wp_call_of_spec; apply hSetU8
                                              dsimp only [vals, Arg.val, lkCtorSetU8Spec]
                                              refine ⟨b8, cell64 (p + 8#64) nm ⋆
                                                cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) val ⋆
                                                cell64 (p + 32#64) body ⋆
                                                cell64 (p + 40#64) _ ⋆ FKeep,
                                                by rw [bv64_add_sc]
                                                   change (cell (t := i8) (p + 48#64) b8 ⋆ _) m6
                                                   framecalc using hm7, fun m7 hm8 => ?_⟩
                                              rw [bv64_add_sc] at hm8
                                              change (cell (t := i8) (p + 48#64) _ ⋆ _) m7 at hm8
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  refine ⟨regs', cap, hgeom, hp_ne, hp_al, hp_ns,
                                                    hal_le, hcap_ac, hnone, ?_⟩
                                                  have hdeq : lkExprMkDataFlags
                                                      (lkMixHash32 (lkMixHash32 (lkMixHash32 vseed
                                                        (td.setWidth 32)) (vd.setWidth 32))
                                                        (bd.setWidth 32))
                                                      vbvr.toNat (vmd + 1#32).toNat
                                                      ((((td ||| vd) ||| bd) >>>
                                                        (40 : BitVec 64) &&& 15#64).setWidth 32) =
                                                      lkExprLetData td vd bd nondep := by
                                                    rw [hvseed, hvbvr, hvmd, hbvr_tn, hdp_tn]
                                                    unfold lkExprLetData lkDataHash; rfl
                                                  dsimp only [FKeep] at hm8
                                                  rw [← hdeq, ← hnd8, ← hvnd]
                                                  framecalc using hm8
                                  · intro J5 hJ5
                                    by_cases hgt : bdd.toNat < d1Bv.toNat
                                    · have hult : bdd.ult vd1 = true := by
                                        rw [hvd1]; unfold BitVec.ult; simp [hgt]
                                      have hbv : vd1 = mdBv := by
                                        rw [hvd1]; dsimp only [mdBv]; rw [ite_eq_left hgt]
                                      exact FC.Head.head_wp_cmp_ugt rfl rfl
                                        ⟨fun _ => hJ5 _ m ⟨hbv, rfl⟩,
                                         fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                                    · have hult : bdd.ult vd1 = false := by
                                        rw [hvd1]; unfold BitVec.ult; simp [hgt]
                                      have hbv : bdd = mdBv := by
                                        dsimp only [mdBv]; rw [ite_eq_right hgt]
                                      exact FC.Head.head_wp_cmp_ugt rfl rfl
                                        ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                                         fun _ => hJ5 _ m ⟨hbv, rfl⟩⟩
                                · intro J4 hJ4
                                  by_cases hgt : vdd.toNat < tdd.toNat
                                  · have hult : vdd.ult tdd = true := by
                                      unfold BitVec.ult; simp [hgt]
                                    have hbv : tdd = d1Bv := by
                                      dsimp only [d1Bv]; rw [ite_eq_left hgt]
                                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                                      ⟨fun _ => hJ4 _ m ⟨hbv, rfl⟩,
                                       fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                                  · have hult : vdd.ult tdd = false := by
                                      unfold BitVec.ult; simp [hgt]
                                    have hbv : vdd = d1Bv := by
                                      dsimp only [d1Bv]; rw [ite_eq_right hgt]
                                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                                      ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                                       fun _ => hJ4 _ m ⟨hbv, rfl⟩⟩
                          · intro J3 hJ3
                            by_cases hgt : bbBv.toNat < m1Bv.toNat
                            · have hult : vbb.ult vm1 = true := by
                                rw [hvbb, hvm1]; unfold BitVec.ult; simp [hgt]
                              have hbv : vm1 = bvrBv := by
                                rw [hvm1]; dsimp only [bvrBv]; rw [ite_eq_left hgt]
                              exact FC.Head.head_wp_cmp_ugt rfl rfl
                                ⟨fun _ => hJ3 _ m ⟨hbv, rfl⟩,
                                 fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                            · have hult : vbb.ult vm1 = false := by
                                rw [hvbb, hvm1]; unfold BitVec.ult; simp [hgt]
                              have hbv : vbb = bvrBv := by
                                rw [hvbb]; dsimp only [bvrBv]; rw [ite_eq_right hgt]
                              exact FC.Head.head_wp_cmp_ugt rfl rfl
                                ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                                 fun _ => hJ3 _ m ⟨hbv, rfl⟩⟩
                        · intro J2 hJ2
                          by_cases hgt :
                              (vd >>> (44 : BitVec 64)).toNat < (td >>> (44 : BitVec 64)).toNat
                          · have hult :
                                (vd >>> (44 : BitVec 64)).ult (td >>> (44 : BitVec 64)) = true := by
                              unfold BitVec.ult; change decide (_ < _) = true
                              exact decide_eq_true hgt
                            have hbv : td >>> (44 : BitVec 64) = m1Bv := by
                              dsimp only [m1Bv]; rw [ite_eq_left hgt]
                            exact FC.Head.head_wp_cmp_ugt rfl rfl
                              ⟨fun _ => hJ2 _ m ⟨hbv, rfl⟩,
                               fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                          · have hult :
                                (vd >>> (44 : BitVec 64)).ult (td >>> (44 : BitVec 64)) =
                                  false := by
                              unfold BitVec.ult; change decide (_ < _) = false
                              exact decide_eq_false hgt
                            have hbv : vd >>> (44 : BitVec 64) = m1Bv := by
                              dsimp only [m1Bv]; rw [ite_eq_right hgt]
                            exact FC.Head.head_wp_cmp_ugt rfl rfl
                              ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                               fun _ => hJ2 _ m ⟨hbv, rfl⟩⟩
                      · intro J1 hJ1
                        by_cases hgt : 0 < (bd >>> (44 : BitVec 64)).toNat
                        · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = true := by
                            unfold BitVec.ult; change decide (0 < _) = true
                            exact decide_eq_true hgt
                          have hbv : (bd >>> (44 : BitVec 64)) - 1#64 = bbBv := by
                            dsimp only [bbBv]; rw [ite_eq_left hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ1 _ m ⟨hbv, rfl⟩),
                             fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                        · have hult : (0#64 : BitVec 64).ult (bd >>> (44 : BitVec 64)) = false := by
                            unfold BitVec.ult; change decide (0 < _) = false
                            exact decide_eq_false hgt
                          have hbv : (0#64 : BitVec 64) = bbBv := by
                            dsimp only [bbBv]; rw [ite_eq_right hgt]
                          exact FC.Head.head_wp_cmp_ugt rfl rfl
                            ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                             fun _ => hJ1 _ m ⟨hbv, rfl⟩⟩
    · intro Js hJs
      by_cases hnd : nondep ≠ 0#32
      · have hne : (nondep != 0#32) = true := bne_iff_ne.mpr hnd
        have hvne : vnd ≠ 0#32 := by rw [hvnd]; dsimp only [ndBv]; rw [hne]; decide
        have hbv : (41#32 : BitVec 32) = seedBv := by dsimp only [seedBv]; rw [hne]; rfl
        sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
      · have hne : (nondep != 0#32) = false := by
          have : nondep = 0#32 := Classical.not_not.mp hnd; simp [this]
        have hveq : vnd = 0#32 := by rw [hvnd]; dsimp only [ndBv]; rw [hne]; rfl
        have hbv : (37#32 : BitVec 32) = seedBv := by dsimp only [seedBv]; rw [hne]; rfl
        sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
  · intro J0 hJ0
    by_cases hnd : nondep ≠ 0#32
    · have hne : (nondep != 0#32) = true := bne_iff_ne.mpr hnd
      have hbv : (1#32 : BitVec 32) = ndBv := by dsimp only [ndBv]; rw [hne]; rfl
      sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩
    · have heq : nondep = 0#32 := Classical.not_not.mp hnd
      have hne : (nondep != 0#32) = false := by simp [heq]
      have hbv : (0#32 : BitVec 32) = ndBv := by dsimp only [ndBv]; rw [hne]; rfl
      sym => fsteps_nogrp; tactic => exact ⟨hbv, rfl⟩

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
