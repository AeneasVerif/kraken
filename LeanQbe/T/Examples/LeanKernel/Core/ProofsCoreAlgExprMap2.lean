/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ExprMap
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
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
# FrameCalc WP Proofs: Structural Lookup & Insert for `LkExprMap` & `LkExprPairSet`
(`Core/ProofsCoreAlgExprMap2.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry`, `framecalc.check true` WP proofs for
the remaining 5 functions in `Core/ExprMap.lean` (closing `ExprMap.lean` to 13/13 = 100%):
1. `lk_expr_map_find` (`lkExprMapFindSpec`, `lk_expr_map_find_wp`)
2. `lk_expr_map_insert` (`lkExprMapInsertSpec`, `lk_expr_map_insert_wp`)
3. `lk_expr_pset_contains_ordered` (`lkExprPsetContainsOrderedSpec`,
   `lk_expr_pset_contains_ordered_wp`)
4. `lk_expr_pset_contains` (`lkExprPsetContainsSpec`, `lk_expr_pset_contains_wp`)
5. `lk_expr_pset_insert` (`lkExprPsetInsertSpec`, `lk_expr_pset_insert_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Helpers & Lift Lemmas -/

private theorem cell64_eq_of_mem_emap {p v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ F1) m) (h2 : (cell64 p v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem sep_eq_unpack {P F : Mem 64 → Prop} {mR m : Mem 64}
    (h1 : P mR) (h2 : (F ⋆ Eq mR) m) : (F ⋆ P) m := by
  have h3 : (Eq mR ⋆ F) m := by sep_ac h2
  have h4 : (P ⋆ F) m := sep_mono (fun _ h => h ▸ h1) h3
  sep_ac h4

private theorem lkStringMemAt_lift_emap {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {p : BitVec 64} {s : List UInt8} (hs : lkStringMemAt p s mR) :
    lkStringMemAt p s m' :=
  let ⟨hlen, R, hm⟩ := hs
  ⟨hlen, R ⋆ F, by
    have h1 := sep_eq_lift (P := cell64 (p + 8#64) (BitVec.ofNat 64 (s.length + 1)) ⋆
      bytes (p + 32#64) s) (R0 := R) (by sep_ac hm) hF
    sep_ac h1⟩

private theorem lkLiteralMemAt_lift_emap {NatAt : BitVec 64 → Nat → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m')
    {l : LkLiteral} {p : BitVec 64} (hl : lkLiteralMemAt NatAt mR l p) :
    lkLiteralMemAt NatAt m' l p := by
  cases l with
  | natVal n =>
    rcases hl with ⟨hns, hdr, np, R, ht, hm, hn⟩
    exact ⟨hns, hdr, np, R ⋆ F, ht, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np)
        (R0 := R) (by sep_ac hm) hF
      sep_ac h1, hn⟩
  | strVal bs =>
    rcases hl with ⟨hns, hdr, sp, R, ht, hm, hs⟩
    exact ⟨hns, hdr, sp, R ⋆ F, ht, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp)
        (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkStringMemAt_lift_emap hF hs⟩

/-- Upward monotonicity of `lkExprMemAt` across disjoint frame extension `(F ⋆ Eq mR) m'`. -/
theorem lkExprMemAt_lift_m {NatAt : BitVec 64 → Nat → Prop} {IntAt : BitVec 64 → Int → Prop}
    {F : Mem 64 → Prop} {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') :
    ∀ {e : LkExpr} {p : BitVec 64}, lkExprMemAt NatAt IntAt mR e p →
      lkExprMemAt NatAt IntAt m' e p
  | .bvar i, p, ⟨hns, hlt, hdr, ip, R, ht, ho, hm, hna, hsc, hub⟩ =>
    ⟨hns, hlt, hdr, ip, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
        cell64 (p + 16#64) (LkExpr.bvar i).data) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, hna, hsc, hub⟩
  | .fvar id, p, ⟨hns, hdr, np, R, ht, ho, hm, hn⟩ =>
    ⟨hns, hdr, np, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.fvar id).data) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkNameMemAt_lift_m hF hn⟩
  | .mvar id, p, ⟨hns, hdr, np, R, ht, ho, hm, hn⟩ =>
    ⟨hns, hdr, np, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.mvar id).data) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkNameMemAt_lift_m hF hn⟩
  | .sort u, p, ⟨hns, hdr, up, R, ht, ho, hm, hu⟩ =>
    ⟨hns, hdr, up, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkExpr.sort u).data) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkLevelMemAt_lift_m hF hu⟩
  | .const nm us, p, ⟨hns, hdr, np, usp, R, ht, ho, hm, hn, hus⟩ =>
    ⟨hns, hdr, np, usp, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) usp ⋆ cell64 (p + 24#64) (LkExpr.const nm us).data)
        (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkNameMemAt_lift_m hF hn, lkListLevelMemAt_lift_m hF hus⟩
  | .app f a, p, ⟨hns, hdr, fp, ap, R, ht, ho, hm, hf, ha⟩ =>
    ⟨hns, hdr, fp, ap, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fp ⋆
        cell64 (p + 16#64) ap ⋆ cell64 (p + 24#64) (LkExpr.app f a).data)
        (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkExprMemAt_lift_m hF hf, lkExprMemAt_lift_m hF ha⟩
  | .lam nm ty body bi, p, ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, hn, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.lam nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkNameMemAt_lift_m hF hn, lkExprMemAt_lift_m hF hty, lkExprMemAt_lift_m hF hb⟩
  | .forallE nm ty body bi, p, ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, hn, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkNameMemAt_lift_m hF hn, lkExprMemAt_lift_m hF hty, lkExprMemAt_lift_m hF hb⟩
  | .letE nm ty val body nondep, p, ⟨hns, hdr, np, tp, vp, bp, R, ht, ho, hm, hn, hty, hv, hb⟩ =>
    ⟨hns, hdr, np, tp, vp, bp, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty val body nondep).data ⋆
        cell (t := i8) (p + 48#64) (if nondep then 1#8 else 0#8)) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkNameMemAt_lift_m hF hn, lkExprMemAt_lift_m hF hty,
      lkExprMemAt_lift_m hF hv, lkExprMemAt_lift_m hF hb⟩
  | .lit l, p, ⟨hns, hdr, lp, R, ht, ho, hm, hl⟩ =>
    ⟨hns, hdr, lp, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) lp ⋆
        cell64 (p + 16#64) (LkExpr.lit l).data) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkLiteralMemAt_lift_emap hF hl⟩
  | .mdata md e', p, ⟨hns, hdr, mp, ep, R, ht, ho, hm, hmd, he'⟩ =>
    ⟨hns, hdr, mp, ep, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆
        cell64 (p + 16#64) ep ⋆ cell64 (p + 24#64) (LkExpr.mdata md e').data)
        (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkMDataMemAt_lift_m hF hmd, lkExprMemAt_lift_m hF he'⟩
  | .proj sn idx e', p, ⟨hns, hdr, sp, ip, ep, R, ht, ho, hm, hsn, hi, he'⟩ =>
    ⟨hns, hdr, sp, ip, ep, R ⋆ F, ht, ho, by
      have h1 := sep_eq_lift (P := LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆
        cell64 (p + 16#64) ip ⋆ cell64 (p + 24#64) ep ⋆
        cell64 (p + 32#64) (LkExpr.proj sn idx e').data) (R0 := R) (by sep_ac hm) hF
      sep_ac h1, lkNameMemAt_lift_m hF hsn, hi, lkExprMemAt_lift_m hF he'⟩

theorem lkExprMapRehashSpec_mono {rt p newCap : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2 : XPost}
    (h : lkExprMapRehashSpec (rt, p, newCap, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMapRehashSpec (rt, p, newCap, ()) m Q2 X2 := by
  rcases h with ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm, hQ⟩
  exact ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm,
    fun ok m' hok => himp _ _ (hQ ok m' hok)⟩

theorem lkExprPsetRehashSpec_mono {rt p newCap : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2 : XPost}
    (h : lkExprPsetRehashSpec (rt, p, newCap, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprPsetRehashSpec (rt, p, newCap, ()) m Q2 X2 := by
  rcases h with ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm, hQ⟩
  exact ⟨regs, live, entries, cap, len, es, oldAllocCap, R, hes, hm,
    fun ok m' hok => himp _ _ (hQ ok m' hok)⟩

/-! ## 2. `lk_expr_map_find` -/

/-- Pure linear-probe lookup model for `lk_expr_map_find`. -/
@[expose] def lkExprMapProbeFind (keyOf : BitVec 64 → LkExpr)
    (es : List LkExprMapEntryVal) (mask : BitVec 64)
    (kExpr : LkExpr) (kh : BitVec 32) (idx : BitVec 64) : Nat → BitVec 64
  | 0 => 0#64
  | fuel + 1 =>
    let ent := es.getD idx.toNat LkExprMapEntryVal.empty
    if ent.state = 0#32 then 0#64
    else if ent.keyHash = kh ∧ (keyOf ent.key).eqv kExpr = true then ent.val
    else lkExprMapProbeFind keyOf es mask kExpr kh ((idx + 1#64) &&& mask) fuel

/-- Exact functional result of `lk_expr_map_find` (excluding OOM). -/
@[expose] def lkExprMapFindResult (keyOf : BitVec 64 → LkExpr)
    (entries cap : BitVec 64) (es : List LkExprMapEntryVal) (kExpr : LkExpr) : BitVec 64 :=
  if cap = 0#64 ∨ entries = 0#64 then 0#64
  else
    let kh := lkDataHash kExpr.data
    lkExprMapProbeFind keyOf es (cap - 1#64) kExpr kh
      (lkHashU64 (kh.setWidth 64) &&& (cap - 1#64)) cap.toNat

/-- Full structural-probe WP specification for `lk_expr_map_find(rt, pool, m, key)`. -/
@[expose] def lkExprMapFindSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, p, key, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
      (regs : List RegionEntry) (live : AllocMap)
      (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR ∧
      LkNatPairCompat NatAt mR ∧ LkIntPairCompat IntAt mR ∧
      LkLevelMemDet NatAt mR ∧ LkExprMemDet NatAt IntAt mR ∧
      lkExprMemAt NatAt IntAt mR kExpr key ∧
      (cap ≠ 0#64 → entries ≠ 0#64 →
        es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        ∀ e ∈ es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
          lkExprMemAt NatAt IntAt mR (keyOf e.key) e.key) ∧
      ∀ (ret : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (ret = lkExprMapFindResult keyOf entries cap es kExpr ∨
         (cap ≠ 0#64 ∧ entries ≠ 0#64 ∧ ret = 2#64)) →
        Q (ret, ()) m'

theorem lk_expr_map_find_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hHashU64 : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvSpec) :
    ∀ xs m Q X, lkExprMapFindSpec xs m Q X → Func.wp Γ lk_expr_map_find.body xs m Q X := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m0 Q X
    ⟨NatAt, IntAt, keyOf, kExpr, regs, live, entries, cap, len, es, allocCap, R, mR,
      hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, hKeyMem, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_map_find, lk_expr_map_find_body]
  have hmHdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
      (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live)) m0 := by
    have h1 := sep_eq_unpack hmR hm0
    unfold lkExprMapHdrMem at h1; sep_ac h1
  by_cases hcap0 : cap = 0#64
  · subst hcap0
    sym => fsteps; tactic =>
      exact hQ 0#64 regs m0 (SameRegionsGeom.refl regs) hm0
        (Or.inl (by simp [lkExprMapFindResult]))
  by_cases hent0 : entries = 0#64
  · subst hent0
    sym => fsteps; tactic =>
      exact hQ 0#64 regs m0 (SameRegionsGeom.refl regs) hm0
        (Or.inl (by simp [lkExprMapFindResult]))
  obtain ⟨hesLen, hcapLt, hSlotKeys⟩ := hSlots hcap0 hent0
  let kh := lkDataHash kExpr.data
  let target := lkExprMapFindResult keyOf entries cap es kExpr
  have htargetEq : target = lkExprMapProbeFind keyOf es (cap - 1#64) kExpr kh
      (lkHashU64 (kh.setWidth 64) &&& (cap - 1#64)) cap.toNat := by
    simp only [target, lkExprMapFindResult, hcap0, hent0, or_self, ↓reduceIte, kh]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine lkExprMemAt_hash_lift hm0 hKeyMem ?_
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHashU64 _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
  clear hmHdr
  sym => fsteps_nogrp; ftactic =>
  let FindS := BitVec 64 × BitVec 64 × List RegionEntry
  refine wp_while_record_mem (ts := [i64, i64]) (α := FindS)
    (fun s => (s.1, s.2.1, ())) (fun s => cap.toNat - s.2.1.toNat)
    (fun s m1 =>
      s.2.1.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
      SameRegionsGeom regs s.2.2 ∧
      (MultiHeapInv rt s.2.2 live ⋆ Eq mR) m1 ∧
      lkExprMapProbeFind keyOf es (cap - 1#64) kExpr kh s.1 (cap.toNat - s.2.1.toNat) = target)
    (fun _ hL => hL (lkHashU64 (kh.setWidth 64) &&& (cap - 1#64), 0#64, regs) m0
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hcap0, SameRegionsGeom.refl regs, hm0, htargetEq.symm⟩)
    ?_
  rintro L ⟨idx, step, regsC⟩ m1 ⟨hsle, hilt, hgeomC, hm1, hprobe⟩ ih
  dsimp only [Blocks.get] at hsle hilt hgeomC hm1 hprobe ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    have hstep1 := bv64_add1_toNat (a := step) (by omega)
    let ent := es[idx.toNat]'hidxB
    have hm1Buf : (lkExprMapEntriesMem entries es ⋆
        (lkExprMapHdrMem p entries cap len ⋆
         region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆
         R ⋆ MultiHeapInv rt regsC live)) m1 := by
      have h1 := sep_eq_unpack hmR hm1
      unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; sep_ac h1
    obtain ⟨R', hslot, _⟩ := lkExprMapEntriesMem_focus_frame (m := m1) hidxB hm1Buf
    rw [bv64_mul24_eq idx (by omega)] at hslot
    unfold LkExprMapEntryVal.atPtr at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hprobe
    unfold lkExprMapProbeFind at hprobe
    rw [getD_eq_getElem hidxB] at hprobe
    dsimp only at hprobe
    by_cases hst0 : ent.state = 0#32
    · rw [ite_eq_left hst0] at hprobe
      clear ih hm1Buf
      sym => fsteps; tactic =>
        exact hQ 0#64 regsC m1 hgeomC hm1 (Or.inl hprobe)
    · rw [ite_eq_right hst0] at hprobe
      have hnext_fn : ∀ (regsN : List RegionEntry) (mN : Mem 64),
          SameRegionsGeom regs regsN →
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
          lkExprMapProbeFind keyOf es (cap - 1#64) kExpr kh
            ((idx + 1#64) &&& (cap - 1#64)) (cap.toNat - (step.toNat + 1)) = target →
          L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := by
        intro regsN mN hgN hmN hprN
        exact ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN
          (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hcap0, hgN, hmN, by simpa [hstep1] using hprN⟩
      clear ih hm1Buf
      sym => fsteps_nogrp; ftactic =>
      refine wp_join_group
        (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN ∧
          lkExprMapProbeFind keyOf es (cap - 1#64) kExpr kh
            ((idx + 1#64) &&& (cap - 1#64)) (cap.toNat - (step.toNat + 1)) = target)
        (fun _ _ mN ⟨regsN, hgN, hmN, hprN⟩ => by
          dsimp only [Blocks.get]
          have hStep := hnext_fn regsN mN hgN hmN hprN
          sym => fsteps; tactic => exact hStep)
        (fun JN hJN => ?_)
      by_cases hkh : ent.keyHash = kh
      · have hEntMem := hSlotKeys ent (List.getElem_mem hidxB) hst0 hkh
        by_cases hkeq : ent.key = key
        · have heqvT : (keyOf ent.key).eqv kExpr = true := by
            have hkEq : keyOf ent.key = kExpr := hExprDet key _ _ (hkeq ▸ hEntMem) hKeyMem
            rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
          rw [ite_eq_left ⟨hkh, heqvT⟩] at hprobe
          sym => fsteps; tactic =>
            exact hQ ent.val regsC m1 hgeomC hm1 (Or.inl hprobe)
        · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; refine hEqv _ _ _ _ ?_; dsimp only [vals, Arg.val, lkExprEqvSpec]
          refine ⟨NatAt, IntAt, keyOf ent.key, kExpr, regsC, live, mR, hm1,
            hNatC, hIntC, hLevDet, hExprDet, hEntMem, hKeyMem,
            fun res regs2 m2 hgeom2 hm2 hres => ?_⟩
          have hgeom02 := SameRegionsGeom.trans hgeomC hgeom2
          rcases hres with rfl | rfl
          · by_cases heqv : (keyOf ent.key).eqv kExpr = true
            · rw [ite_eq_left heqv]
              rw [ite_eq_left ⟨hkh, heqv⟩] at hprobe
              have hm2Buf : (lkExprMapEntriesMem entries es ⋆
                  (lkExprMapHdrMem p entries cap len ⋆
                   region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆
                   R ⋆ MultiHeapInv rt regs2 live)) m2 := by
                have h1 := sep_eq_unpack hmR hm2
                unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; sep_ac h1
              obtain ⟨R2, hslot2, _⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hidxB hm2Buf
              rw [bv64_mul24_eq idx (by omega)] at hslot2
              unfold LkExprMapEntryVal.atPtr at hslot2
              clear hslot hm2Buf
              sym => fsteps; tactic =>
                exact hQ ent.val regs2 m2 hgeom02 hm2 (Or.inl hprobe)
            · have heqvF : (keyOf ent.key).eqv kExpr = false := Bool.eq_false_iff.mpr heqv
              rw [ite_eq_right heqv]
              rw [ite_eq_right (fun h => heqv h.2)] at hprobe
              sym => fsteps; tactic =>
                exact ⟨regs2, hgeom02, hm2, hprobe⟩
          · sym => fsteps; tactic =>
              exact hQ 2#64 regs2 m2 hgeom02 hm2 (Or.inr ⟨hcap0, hent0, rfl⟩)
      · rw [ite_eq_right (fun h => hkh h.1)] at hprobe
        sym => fsteps; tactic =>
          exact ⟨regsC, hgeomC, hm1, hprobe⟩
  · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
    have hsEq : cap.toNat - step.toNat = 0 := by omega
    rw [hsEq] at hprobe; unfold lkExprMapProbeFind at hprobe
    clear ih
    sym => fsteps; tactic =>
      exact hQ 0#64 regsC m1 hgeomC hm1 (Or.inl hprobe)

/-! ## 3. `lk_expr_map_insert` -/

/-- Pure linear-probe outcome for `lk_expr_map_insert`:
- `none`: table full (`2u`),
- `some (dst, none)`: empty slot at `dst` (`1u`, `lk_inc(key); lk_inc(val)`, `len + 1`),
- `some (dst, some oldVal)`: structural `eqv` hit at `dst` (`0u`, `lk_inc(val); lk_dec(oldVal)`). -/
@[expose] def lkExprMapProbeInsert (keyOf : BitVec 64 → LkExpr)
    (es : List LkExprMapEntryVal) (mask : BitVec 64)
    (kExpr : LkExpr) (kh : BitVec 32) (idx : BitVec 64) :
    Nat → Option (BitVec 64 × Option (BitVec 64))
  | 0 => none
  | fuel + 1 =>
    let ent := es.getD idx.toNat LkExprMapEntryVal.empty
    if ent.state = 0#32 then some (idx, none)
    else if ent.keyHash = kh ∧ (keyOf ent.key).eqv kExpr = true then
      some (idx, some ent.val)
    else lkExprMapProbeInsert keyOf es mask kExpr kh ((idx + 1#64) &&& mask) fuel

/-- Post-rehash probe & mutation contract for `lk_expr_map_insert`. -/
@[expose] def lkExprMapInsertAfterRehashSpec (rt _pool p key val : BitVec 64)
    (m : Mem 64) (Q : Tup Val [i32] → Mem 64 → Prop) : Prop :=
  ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
    (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
    (regs : List RegionEntry) (live : AllocMap)
    (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
    (R : Mem 64 → Prop) (mR : Mem 64),
    cap ≠ 0#64 ∧ entries ≠ 0#64 ∧ es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
    (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
    (lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR ∧
    LkNatPairCompat NatAt mR ∧ LkIntPairCompat IntAt mR ∧
    LkLevelMemDet NatAt mR ∧ LkExprMemDet NatAt IntAt mR ∧
    lkExprMemAt NatAt IntAt mR kExpr key ∧
    (∀ e ∈ es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
      lkExprMemAt NatAt IntAt mR (keyOf e.key) e.key) ∧
    (∀ regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
      Q (2#32, ()) m') ∧
    let kh := lkDataHash kExpr.data
    match lkExprMapProbeInsert keyOf es (cap - 1#64) kExpr kh
        (lkHashU64 (kh.setWidth 64) &&& (cap - 1#64)) cap.toNat with
    | none =>
      ∀ regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        Q (2#32, ()) m'
    | some (dst, none) =>
      ∀ regs' m2, SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m2 →
        lkIncSpec (key, ()) m2
          (fun _ m3 =>
            ∃ R3 : Mem 64 → Prop,
              (lkExprMapHdrMem p entries cap len ⋆
               lkExprMapBufFoot entries cap es allocCap ⋆ R3) m3 ∧
              lkIncSpec (val, ()) m3
                (fun _ m4 =>
                  ∃ R4 : Mem 64 → Prop,
                    (lkExprMapHdrMem p entries cap len ⋆
                     lkExprMapBufFoot entries cap es allocCap ⋆ R4) m4 ∧
                    ∀ m5,
                      (lkExprMapHdrMem p entries cap (len + 1#64) ⋆
                       lkExprMapBufFoot entries cap
                         (es.set dst.toNat ⟨key, val, kh, 1#32⟩) allocCap ⋆ R4) m5 →
                      Q (1#32, ()) m5)
                (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)
    | some (dst, some oldV) =>
      ∀ regs' m2, SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m2 →
        lkIncSpec (val, ()) m2
          (fun _ m3 =>
            ∃ R3 : Mem 64 → Prop,
              (lkExprMapHdrMem p entries cap len ⋆
               lkExprMapBufFoot entries cap es allocCap ⋆ R3) m3 ∧
              ∀ m4,
                (lkExprMapHdrMem p entries cap len ⋆
                 lkExprMapBufFoot entries cap
                   (es.set dst.toNat
                     { es.getD dst.toNat LkExprMapEntryVal.empty with val := val })
                   allocCap ⋆ R3) m4 →
                lkDecCoreSpec (rt, oldV, ()) m4
                  (fun _ m5 => Q (0#32, ()) m5) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)

/-- Full WP specification for `lk_expr_map_insert(rt, pool, m, key, val)`: auto-rehashes on
empty or `> 50%` load factor, probes structurally with `lk_expr_eqv`, and maintains RC via
`lk_inc`/`lk_dec`. -/
@[expose] def lkExprMapInsertSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, p, key, val, ()) m Q _ =>
    ∃ (entries cap len : BitVec 64) (R0 : Mem 64 → Prop),
      (lkExprMapHdrMem p entries cap len ⋆ R0) m ∧
      if cap = 0#64 then
        lkExprMapRehashSpec (rt, p, 16#64, ()) m
          (fun (ok, ()) m1 =>
            if ok = 0#64 then Q (2#32, ()) m1
            else lkExprMapInsertAfterRehashSpec rt pool p key val m1 Q)
          (fun _ _ _ _ => False)
      else if cap.ult ((len + 1#64) * 2#64) = true then
        lkExprMapRehashSpec (rt, p, cap <<< (1#64 : BitVec 64), ()) m
          (fun (ok, ()) m1 =>
            if ok = 0#64 then Q (2#32, ()) m1
            else lkExprMapInsertAfterRehashSpec rt pool p key val m1 Q)
          (fun _ _ _ _ => False)
      else
        lkExprMapInsertAfterRehashSpec rt pool p key val m Q

theorem lk_expr_map_insert_wp (Γ : Env)
    (hRehash : Γ.Has "lk_expr_map_rehash" lkExprMapRehashSpec)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hHashU64 : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkExprMapInsertSpec xs m Q X → Func.wp Γ lk_expr_map_insert.body xs m Q X := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m0 Q X ⟨entries0, cap0, len0, R0, hm0, hbr0⟩
  dsimp only [Func.wp, lk_expr_map_insert, lk_expr_map_insert_body]
  have hm0Hdr : (cell64 p entries0 ⋆ cell64 (p + 8#64) cap0 ⋆ cell64 (p + 16#64) len0 ⋆ R0) m0 := by
    unfold lkExprMapHdrMem at hm0; sep_ac hm0
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
    (fun capJ m1 =>
      (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
      lkExprMapInsertAfterRehashSpec rt pool p key val m1 Q)
    (fun _ capJ m1 ⟨⟨Rcap, hcapCell⟩, hAfter⟩ => ?_)
    (fun Jmain hJmain => ?_)
  · rcases hAfter with
      ⟨NatAt, IntAt, keyOf, kExpr, regs, live, entries, cap, len, es, allocCap, R, mR,
        hcap0, hent0, hesLen, hcapLt, hm1, hmR, hNatC, hIntC, hLevDet, hExprDet,
        hKeyMem, hSlotKeys, hOom, hPost⟩
    have hm1Hdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live)) m1 := by
      have h1 := sep_eq_unpack hmR hm1
      unfold lkExprMapHdrMem at h1; sep_ac h1
    have hcapEq : capJ = cap := cell64_eq_of_mem_emap hcapCell
      (F2 := cell64 p entries ⋆ cell64 (p + 16#64) len ⋆
        lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live)
      (by sep_ac hm1Hdr)
    subst capJ
    let kh := lkDataHash kExpr.data
    let probeRes := lkExprMapProbeInsert keyOf es (cap - 1#64) kExpr kh
      (lkHashU64 (kh.setWidth 64) &&& (cap - 1#64)) cap.toNat
    clear hm0 hm0Hdr hbr0 hcapCell
    sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
    refine lkExprMemAt_hash_lift hm1 hKeyMem ?_
    sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hHashU64 _ _ _ _ ?_; dsimp only [lkHashU64Spec, vals, Arg.val]
    clear hm1Hdr
    sym => fsteps_nogrp; ftactic =>
    let InsS := BitVec 64 × BitVec 64 × List RegionEntry
    refine wp_while_record_mem (ts := [i64, i64]) (α := InsS)
      (fun s => (s.1, s.2.1, ())) (fun s => cap.toNat - s.2.1.toNat)
      (fun s m2 =>
        s.2.1.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
        SameRegionsGeom regs s.2.2 ∧
        (MultiHeapInv rt s.2.2 live ⋆ Eq mR) m2 ∧
        lkExprMapProbeInsert keyOf es (cap - 1#64) kExpr kh s.1 (cap.toNat - s.2.1.toNat) =
          probeRes)
      (fun _ hL => hL (lkHashU64 (kh.setWidth 64) &&& (cap - 1#64), 0#64, regs) m1
        ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hcap0, SameRegionsGeom.refl regs, hm1, rfl⟩)
      ?_
    rintro L ⟨idx, step, regsC⟩ m2 ⟨hsle, hilt, hgeomC, hm2, hprobe⟩ ih
    dsimp only [Blocks.get] at hsle hilt hgeomC hm2 hprobe ⊢
    by_cases hslt : step.toNat < cap.toNat
    · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
      have hidxB : idx.toNat < es.length := by omega
      have hstep1 := bv64_add1_toNat (a := step) (by omega)
      let ent := es[idx.toNat]'hidxB
      let tailR := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
      have hm2Buf : (lkExprMapEntriesMem entries es ⋆
          (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsC live)) m2 := by
        have h1 := sep_eq_unpack hmR hm2
        unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; dsimp only [tailR]; sep_ac h1
      obtain ⟨R', hslot, _⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hidxB hm2Buf
      rw [bv64_mul24_eq idx (by omega)] at hslot
      unfold LkExprMapEntryVal.atPtr at hslot
      rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hprobe
      unfold lkExprMapProbeInsert at hprobe
      rw [getD_eq_getElem hidxB] at hprobe; dsimp only at hprobe
      by_cases hst0 : ent.state = 0#32
      · rw [ite_eq_left hst0] at hprobe
        dsimp only [probeRes] at hprobe
        have hInc1 := hPost; dsimp only at hInc1; rw [← hprobe] at hInc1
        have hIncKey := hInc1 regsC m2 hgeomC hm2
        clear ih hm2Buf
        sym => fsteps_nogrp; ftactic =>
        clear hslot
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hIncKey (fun _ m3 ⟨R3, hm3, hIncVal⟩ => ?_)
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono hIncVal (fun _ m4 ⟨R4, hm4, hFin⟩ => ?_)
        have hm4Buf : (lkExprMapEntriesMem entries es ⋆
            (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
             tailR ⋆ R4)) m4 := by
          unfold lkExprMapHdrMem lkExprMapBufFoot at hm4
          rw [ite_eq_right hent0] at hm4; dsimp only [tailR]; sep_ac hm4
        obtain ⟨R4', hslot4, hClose4⟩ := lkExprMapEntriesMem_focus_frame (m := m4) hidxB hm4Buf
        rw [bv64_mul24_eq idx (by omega)] at hslot4 hClose4
        unfold LkExprMapEntryVal.atPtr at hslot4
        clear hm4 hm4Buf hm3
        sym => fsteps; tactic =>
          rename_i hm5
          have hm5' := hClose4 (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
            cell64 (p + 16#64) (len + 1#64) ⋆ tailR ⋆ R4) ⟨key, val, kh, 1#32⟩ _
            (by unfold LkExprMapEntryVal.atPtr; sep_ac hm5)
          apply hFin
          unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hent0]
          dsimp only [tailR] at hm5'; sep_ac hm5'
      · rw [ite_eq_right hst0] at hprobe
        have hnext_fn : ∀ (regsN : List RegionEntry) (mN : Mem 64),
            SameRegionsGeom regs regsN →
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
            lkExprMapProbeInsert keyOf es (cap - 1#64) kExpr kh
              ((idx + 1#64) &&& (cap - 1#64)) (cap.toNat - (step.toNat + 1)) = probeRes →
            L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := by
          intro regsN mN hgN hmN hprN
          exact ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN
            (by dsimp only; omega)
            ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hcap0, hgN, hmN,
              by simpa [hstep1] using hprN⟩
        clear ih hm2Buf
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_group
          (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN ∧
            lkExprMapProbeInsert keyOf es (cap - 1#64) kExpr kh
              ((idx + 1#64) &&& (cap - 1#64)) (cap.toNat - (step.toNat + 1)) = probeRes)
          (fun _ _ mN ⟨regsN, hgN, hmN, hprN⟩ => by
            dsimp only [Blocks.get]
            have hStep := hnext_fn regsN mN hgN hmN hprN
            sym => fsteps; tactic => exact hStep)
          (fun JN hJN => ?_)
        by_cases hkh : ent.keyHash = kh
        · have hEntMem := hSlotKeys ent (List.getElem_mem hidxB) hst0 hkh
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun s => s.1)
            (fun s mM => SameRegionsGeom regs s.2 ∧ (MultiHeapInv rt s.2 live ⋆ Eq mR) mM ∧
              s.1 = (if (keyOf ent.key).eqv kExpr then 1#32 else 0#32))
            (fun _ ⟨matched, regsM⟩ mM ⟨hgeomM, hmM, hmatchEq⟩ => ?_)
            (fun Jm hJm => ?_)
          · by_cases heqv : (keyOf ent.key).eqv kExpr = true
            · rw [ite_eq_left heqv] at hmatchEq; subst hmatchEq
              rw [ite_eq_left ⟨hkh, heqv⟩] at hprobe
              dsimp only [probeRes] at hprobe
              have hUpd := hPost; dsimp only at hUpd; rw [← hprobe] at hUpd
              have hIncVal := hUpd regsM mM hgeomM hmM
              clear hslot
              sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono hIncVal (fun _ m3 ⟨R3, hm3, hDecCont⟩ => ?_)
              have hm3Buf : (lkExprMapEntriesMem entries es ⋆
                  (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)) m3 := by
                unfold lkExprMapBufFoot at hm3
                rw [ite_eq_right hent0] at hm3; dsimp only [tailR]; sep_ac hm3
              obtain ⟨R3', hslot3, hClose3⟩ :=
                lkExprMapEntriesMem_focus_frame (m := m3) hidxB hm3Buf
              rw [bv64_mul24_eq idx (by omega)] at hslot3 hClose3
              unfold LkExprMapEntryVal.atPtr at hslot3
              clear hm3 hm3Buf
              sym => fsteps_nogrp; ftactic =>
              rename_i m4 hm4
              have hm4' := hClose3 (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)
                { ent with val := val } m4 (by unfold LkExprMapEntryVal.atPtr; sep_ac hm4)
              have hm4Fin : (lkExprMapHdrMem p entries cap len ⋆
                  lkExprMapBufFoot entries cap
                    (es.set idx.toNat
                      { es.getD idx.toNat LkExprMapEntryVal.empty with val := val })
                    allocCap ⋆ R3) m4 := by
                rw [getD_eq_getElem hidxB]
                unfold lkExprMapBufFoot; rw [ite_eq_right hent0]
                dsimp only [tailR] at hm4'; sep_ac hm4'
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono (hDecCont m4 hm4Fin) (fun _ m5 hQ5 => ?_)
              sym => fsteps; tactic => exact hQ5
            · rw [ite_eq_right heqv] at hmatchEq; subst hmatchEq
              rw [ite_eq_right (fun h => heqv h.2)] at hprobe
              sym => fsteps; tactic => exact ⟨regsM, hgeomM, hmM, hprobe⟩
          · by_cases hkeq : ent.key = key
            · have heqvT : (keyOf ent.key).eqv kExpr = true := by
                have hkEq : keyOf ent.key = kExpr := hExprDet key _ _ (hkeq ▸ hEntMem) hKeyMem
                rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
              sym => fsteps; tactic =>
                exact hJm (1#32, regsC) m2 ⟨hgeomC, hm2, by rw [ite_eq_left heqvT]⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ ?_
              dsimp only [vals, Arg.val, lkExprEqvSpec]
              refine ⟨NatAt, IntAt, keyOf ent.key, kExpr, regsC, live, mR, hm2,
                hNatC, hIntC, hLevDet, hExprDet, hEntMem, hKeyMem,
                fun res regs2 m3 hgeom2 hm3 hres => ?_⟩
              have hgeom02 := SameRegionsGeom.trans hgeomC hgeom2
              rcases hres with rfl | rfl
              · have hne2 : (if (keyOf ent.key).eqv kExpr then 1#32 else 0#32) ≠ 2#32 := by
                  cases (keyOf ent.key).eqv kExpr <;> decide
                sym => fsteps; tactic =>
                  exact hJm (_, regs2) m3 ⟨hgeom02, hm3, rfl⟩
              · sym => fsteps; tactic =>
                  exact hOom regs2 m3 hgeom02 hm3
        · rw [ite_eq_right (fun h => hkh h.1)] at hprobe
          sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm2, hprobe⟩
    · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
      have hsEq : cap.toNat - step.toNat = 0 := by omega
      rw [hsEq] at hprobe; unfold lkExprMapProbeInsert at hprobe
      clear ih
      sym => fsteps; tactic =>
        dsimp only [probeRes] at hprobe
        have hFull := hPost; dsimp only at hFull; rw [← hprobe] at hFull
        exact hFull regsC m2 hgeomC hm2
  · by_cases hc0 : cap0 = 0#64
    · rw [ite_eq_left hc0] at hbr0; subst hc0
      clear hm0Hdr hm0
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
      refine lkExprMapRehashSpec_mono hbr0 (fun (ok, ()) m1 h1 => ?_)
      dsimp only at h1
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at h1; subst hok0
        sym => fsteps
      · rw [ite_eq_right hok0] at h1
        rcases h1 with ⟨NatAt, IntAt, keyOf, kExpr, regs, live, entries, cap, len, es, allocCap,
          R, mR, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hNatC, hIntC, hLevDet, hExprDet,
          hKeyMem, hSlotKeys, hOom, hPost⟩
        have hm1Cap : (cell64 (p + 8#64) cap ⋆
            (cell64 p entries ⋆ cell64 (p + 16#64) len ⋆
             lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live)) m1 := by
          have h := sep_eq_unpack hmR hm1
          unfold lkExprMapHdrMem at h; sep_ac h
        have hAfter1 : lkExprMapInsertAfterRehashSpec rt pool p key val m1 Q :=
          ⟨NatAt, IntAt, keyOf, kExpr, regs, live, entries, cap, len, es, allocCap,
            R, mR, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hNatC, hIntC, hLevDet, hExprDet,
            hKeyMem, hSlotKeys, hOom, hPost⟩
        sym => fsteps; tactic =>
          exact ⟨⟨_, hm1Cap⟩, hAfter1⟩
    · rw [ite_eq_right hc0] at hbr0
      sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
        (fun capJ m1 =>
          (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
          lkExprMapInsertAfterRehashSpec rt pool p key val m1 Q)
        (fun _ capJ m1 h => hJmain capJ m1 h)
        (fun Jsub hJsub => ?_)
      by_cases hgrow : cap0.ult ((len0 + 1#64) * 2#64) = true
      · rw [ite_eq_left hgrow] at hbr0
        sym => fsteps_nogrp; ftactic =>
        clear hm0Hdr hm0
        apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
        refine lkExprMapRehashSpec_mono hbr0 (fun (ok, ()) m1 h1 => ?_)
        dsimp only at h1
        by_cases hok0 : ok = 0#64
        · rw [ite_eq_left hok0] at h1; subst hok0
          sym => fsteps
        · rw [ite_eq_right hok0] at h1
          rcases h1 with ⟨NatAt, IntAt, keyOf, kExpr, regs, live, entries, cap, len, es, allocCap,
            R, mR, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hNatC, hIntC, hLevDet, hExprDet,
            hKeyMem, hSlotKeys, hOom, hPost⟩
          have hm1Cap : (cell64 (p + 8#64) cap ⋆
              (cell64 p entries ⋆ cell64 (p + 16#64) len ⋆
               lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live)) m1 := by
            have h := sep_eq_unpack hmR hm1
            unfold lkExprMapHdrMem at h; sep_ac h
          have hAfter1 : lkExprMapInsertAfterRehashSpec rt pool p key val m1 Q :=
            ⟨NatAt, IntAt, keyOf, kExpr, regs, live, entries, cap, len, es, allocCap,
              R, mR, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hNatC, hIntC, hLevDet, hExprDet,
              hKeyMem, hSlotKeys, hOom, hPost⟩
          sym => fsteps; tactic =>
            exact ⟨⟨_, hm1Cap⟩, hAfter1⟩
      · have hgrowF : cap0.ult ((len0 + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
        rw [ite_eq_right hgrow] at hbr0
        sym => fsteps; tactic =>
          exact ⟨⟨cell64 p entries0 ⋆ cell64 (p + 16#64) len0 ⋆ R0, by sep_ac hm0Hdr⟩, hbr0⟩

/-! ## 4. `lk_expr_pset_contains_ordered` & `lk_expr_pset_contains` -/

/-- Pure linear-probe ordered structural lookup model for `LkExprPairSet`. -/
@[expose] def lkExprPsetProbeOrdered (exprOf : BitVec 64 → LkExpr)
    (es : List LkExprPairEntryVal) (mask : BitVec 64)
    (ea eb : LkExpr) (ha hb : BitVec 32) (idx : BitVec 64) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let ent := es.getD idx.toNat LkExprPairEntryVal.empty
    if ent.state = 0#64 then false
    else if ent.ha = ha ∧ ent.hb = hb ∧
        (exprOf ent.a).eqv ea = true ∧ (exprOf ent.b).eqv eb = true then true
    else lkExprPsetProbeOrdered exprOf es mask ea eb ha hb ((idx + 1#64) &&& mask) fuel

/-- Ordered structural membership query on `LkExprPairSet`. -/
@[expose] def lkExprPsetHasOrdered (exprOf : BitVec 64 → LkExpr)
    (entries cap : BitVec 64) (es : List LkExprPairEntryVal) (ea eb : LkExpr) : Bool :=
  if cap = 0#64 ∨ entries = 0#64 then false
  else
    let ha := lkDataHash ea.data
    let hb := lkDataHash eb.data
    lkExprPsetProbeOrdered exprOf es (cap - 1#64) ea eb ha hb
      (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap - 1#64)) cap.toNat

/-- Symmetric structural membership query on `LkExprPairSet` (matching `type_checker.cpp`). -/
@[expose] def lkExprPsetHasSym (exprOf : BitVec 64 → LkExpr)
    (entries cap : BitVec 64) (es : List LkExprPairEntryVal) (et eu : LkExpr) : Bool :=
  let ht := lkDataHash et.data
  let hu := lkDataHash eu.data
  if ht.ult hu then lkExprPsetHasOrdered exprOf entries cap es et eu
  else if hu.ult ht then lkExprPsetHasOrdered exprOf entries cap es eu et
  else lkExprPsetHasOrdered exprOf entries cap es et eu ||
       lkExprPsetHasOrdered exprOf entries cap es eu et

/-- Full WP specification for `lk_expr_pset_contains_ordered(rt, pool, s, a, b)`. -/
@[expose] def lkExprPsetContainsOrderedSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (exprOf : BitVec 64 → LkExpr) (ea eb : LkExpr)
      (regs : List RegionEntry) (live : AllocMap)
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR ∧
      LkNatPairCompat NatAt mR ∧ LkIntPairCompat IntAt mR ∧
      LkLevelMemDet NatAt mR ∧ LkExprMemDet NatAt IntAt mR ∧
      lkExprMemAt NatAt IntAt mR ea a ∧ lkExprMemAt NatAt IntAt mR eb b ∧
      (cap ≠ 0#64 → entries ≠ 0#64 →
        es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        ∀ e ∈ es, e.state ≠ 0#64 →
          e.ha = lkDataHash ea.data → e.hb = lkDataHash eb.data →
          lkExprMemAt NatAt IntAt mR (exprOf e.a) e.a ∧
          lkExprMemAt NatAt IntAt mR (exprOf e.b) e.b) ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lkExprPsetHasOrdered exprOf entries cap es ea eb then 1#32 else 0#32) ∨
         (cap ≠ 0#64 ∧ entries ≠ 0#64 ∧ res = 2#32)) →
        Q (res, ()) m'

theorem lk_expr_pset_contains_ordered_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvSpec) :
    ∀ xs m Q X, lkExprPsetContainsOrderedSpec xs m Q X →
      Func.wp Γ lk_expr_pset_contains_ordered.body xs m Q X := by
  rintro ⟨rt, pool, s, a, b, ⟨⟩⟩ m0 Q X
    ⟨NatAt, IntAt, exprOf, ea, eb, regs, live, entries, cap, len, es, allocCap, R, mR,
      hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, haMem, hbMem, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_contains_ordered, lk_expr_pset_contains_ordered_body]
  have hmHdr : (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
      (lkExprPsetBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live)) m0 := by
    have h1 := sep_eq_unpack hmR hm0
    unfold lkExprPsetHdrMem at h1; sep_ac h1
  by_cases hcap0 : cap = 0#64
  · subst hcap0
    sym => fsteps; tactic =>
      exact hQ 0#32 regs m0 (SameRegionsGeom.refl regs) hm0
        (Or.inl (by simp [lkExprPsetHasOrdered]))
  by_cases hent0 : entries = 0#64
  · subst hent0
    sym => fsteps; tactic =>
      exact hQ 0#32 regs m0 (SameRegionsGeom.refl regs) hm0
        (Or.inl (by simp [lkExprPsetHasOrdered]))
  obtain ⟨hesLen, hcapLt, hSlotPairs⟩ := hSlots hcap0 hent0
  let ha := lkDataHash ea.data
  let hb := lkDataHash eb.data
  let target := lkExprPsetHasOrdered exprOf entries cap es ea eb
  have htargetEq : target = lkExprPsetProbeOrdered exprOf es (cap - 1#64) ea eb ha hb
      (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap - 1#64)) cap.toNat := by
    simp only [target, lkExprPsetHasOrdered, hcap0, hent0, or_self, ↓reduceIte, ha, hb]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine lkExprMemAt_hash_lift hm0 haMem ?_
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine lkExprMemAt_hash_lift hm0 hbMem ?_
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
  clear hmHdr
  sym => fsteps_nogrp; ftactic =>
  let PsetS := BitVec 64 × BitVec 64 × List RegionEntry
  refine wp_while_record_mem (ts := [i64, i64]) (α := PsetS)
    (fun st => (st.1, st.2.1, ())) (fun st => cap.toNat - st.2.1.toNat)
    (fun st m1 =>
      st.2.1.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      SameRegionsGeom regs st.2.2 ∧
      (MultiHeapInv rt st.2.2 live ⋆ Eq mR) m1 ∧
      lkExprPsetProbeOrdered exprOf es (cap - 1#64) ea eb ha hb st.1 (cap.toNat - st.2.1.toNat) =
        target)
    (fun _ hL => hL (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap - 1#64), 0#64, regs) m0
      ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hcap0, SameRegionsGeom.refl regs, hm0, htargetEq.symm⟩)
    ?_
  rintro L ⟨idx, step, regsC⟩ m1 ⟨hsle, hilt, hgeomC, hm1, hprobe⟩ ih
  dsimp only [Blocks.get] at hsle hilt hgeomC hm1 hprobe ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    have hstep1 := bv64_add1_toNat (a := step) (by omega)
    let ent := es[idx.toNat]'hidxB
    let tailR := region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap - cap.toNat * 32)
    have hm1Buf : (lkExprPsetEntriesMem entries es ⋆
        (lkExprPsetHdrMem s entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsC live)) m1 := by
      have h1 := sep_eq_unpack hmR hm1
      unfold lkExprPsetBufFoot at h1; rw [ite_eq_right hent0] at h1; dsimp only [tailR]; sep_ac h1
    obtain ⟨R', hslot, _⟩ := lkExprPsetEntriesMem_focus_frame (m := m1) hidxB hm1Buf
    rw [bv64_mul32_eq idx (by omega)] at hslot
    unfold LkExprPairEntryVal.atPtr at hslot
    rw [show cap.toNat - step.toNat = (cap.toNat - (step.toNat + 1)) + 1 by omega] at hprobe
    unfold lkExprPsetProbeOrdered at hprobe
    rw [getD_eq_getElem hidxB] at hprobe; dsimp only at hprobe
    by_cases hst0 : ent.state = 0#64
    · rw [ite_eq_left hst0] at hprobe
      clear ih hm1Buf
      sym => fsteps; tactic =>
        exact hQ 0#32 regsC m1 hgeomC hm1
          (Or.inl (by dsimp only [target] at hprobe; rw [← hprobe]; rfl))
    · rw [ite_eq_right hst0] at hprobe
      have hnext_fn : ∀ (regsN : List RegionEntry) (mN : Mem 64),
          SameRegionsGeom regs regsN →
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
          lkExprPsetProbeOrdered exprOf es (cap - 1#64) ea eb ha hb
            ((idx + 1#64) &&& (cap - 1#64)) (cap.toNat - (step.toNat + 1)) = target →
          L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := by
        intro regsN mN hgN hmN hprN
        exact ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN
          (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hcap0, hgN, hmN,
            by simpa [hstep1] using hprN⟩
      clear ih hm1Buf
      sym => fsteps_nogrp; ftactic =>
      refine wp_join_group
        (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN ∧
          lkExprPsetProbeOrdered exprOf es (cap - 1#64) ea eb ha hb
            ((idx + 1#64) &&& (cap - 1#64)) (cap.toNat - (step.toNat + 1)) = target)
        (fun _ _ mN ⟨regsN, hgN, hmN, hprN⟩ => by
          dsimp only [Blocks.get]
          have hStep := hnext_fn regsN mN hgN hmN hprN
          sym => fsteps; tactic => exact hStep)
        (fun JN hJN => ?_)
      by_cases hha : ent.ha = ha
      · by_cases hhb : ent.hb = hb
        · obtain ⟨hEntA, hEntB⟩ := hSlotPairs ent (List.getElem_mem hidxB) hst0 hha hhb
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun p => p.1)
            (fun p mA => SameRegionsGeom regs p.2 ∧ (MultiHeapInv rt p.2 live ⋆ Eq mR) mA ∧
              (p.1 = (if (exprOf ent.a).eqv ea then 1#32 else 0#32) ∨ p.1 = 2#32))
            (fun _ ⟨eqA, regsA⟩ mA ⟨hgeomA, hmA, heqA⟩ => ?_)
            (fun Ja hJa => ?_)
          · rcases heqA with rfl | rfl
            · by_cases haEqv : (exprOf ent.a).eqv ea = true
              · rw [ite_eq_left haEqv]
                have hmABuf : (lkExprPsetEntriesMem entries es ⋆
                    (lkExprPsetHdrMem s entries cap len ⋆ tailR ⋆ R ⋆
                     MultiHeapInv rt regsA live)) mA := by
                  have h1 := sep_eq_unpack hmR hmA
                  unfold lkExprPsetBufFoot at h1; rw [ite_eq_right hent0] at h1
                  dsimp only [tailR]; sep_ac h1
                obtain ⟨RA', hslotA, _⟩ := lkExprPsetEntriesMem_focus_frame (m := mA) hidxB hmABuf
                rw [bv64_mul32_eq idx (by omega)] at hslotA
                unfold LkExprPairEntryVal.atPtr at hslotA
                clear hslot hmABuf
                sym => fsteps_nogrp; ftactic =>
                refine wp_join_group
                  (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
                    (MultiHeapInv rt regsN live ⋆ Eq mR) mN ∧
                    lkExprPsetProbeOrdered exprOf es (cap - 1#64) ea eb ha hb
                      ((idx + 1#64) &&& (cap - 1#64)) (cap.toNat - (step.toNat + 1)) = target)
                  (fun _ _ mN hN => hJN () mN hN)
                  (fun JN2 hJN2 => ?_)
                sym => fsteps_nogrp; ftactic =>
                refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun p => p.1)
                  (fun p mB => SameRegionsGeom regs p.2 ∧ (MultiHeapInv rt p.2 live ⋆ Eq mR) mB ∧
                    (p.1 = (if (exprOf ent.b).eqv eb then 1#32 else 0#32) ∨ p.1 = 2#32))
                  (fun _ ⟨eqB, regsB⟩ mB ⟨hgeomB, hmB, heqB⟩ => ?_)
                  (fun Jb hJb => ?_)
                · rcases heqB with rfl | rfl
                  · by_cases hbEqv : (exprOf ent.b).eqv eb = true
                    · rw [ite_eq_left hbEqv]
                      rw [ite_eq_left ⟨hha, hhb, haEqv, hbEqv⟩] at hprobe
                      sym => fsteps; tactic =>
                        exact hQ 1#32 regsB mB hgeomB hmB
                          (Or.inl (by dsimp only [target] at hprobe; rw [← hprobe]; rfl))
                    · rw [ite_eq_right hbEqv]
                      rw [ite_eq_right (fun h => hbEqv h.2.2.2)] at hprobe
                      sym => fsteps; tactic => exact ⟨regsB, hgeomB, hmB, hprobe⟩
                  · sym => fsteps; tactic =>
                      exact hQ 2#32 regsB mB hgeomB hmB (Or.inr ⟨hcap0, hent0, rfl⟩)
                · by_cases hbeq : ent.b = b
                  · have hbT : (exprOf ent.b).eqv eb = true := by
                      have hbEq : exprOf ent.b = eb := hExprDet b _ _ (hbeq ▸ hEntB) hbMem
                      rw [hbEq]; exact lkExpr_eqWith_refl false eb
                    sym => fsteps; tactic =>
                      exact hJb (1#32, regsA) mA ⟨hgeomA, hmA, Or.inl (by rw [ite_eq_left hbT])⟩
                  · sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; refine hEqv _ _ _ _ ?_
                    dsimp only [vals, Arg.val, lkExprEqvSpec]
                    refine ⟨NatAt, IntAt, exprOf ent.b, eb, regsA, live, mR, hmA,
                      hNatC, hIntC, hLevDet, hExprDet, hEntB, hbMem,
                      fun res regsB mB hgeomB hmB hres => ?_⟩
                    exact hJb (res, regsB) mB ⟨SameRegionsGeom.trans hgeomA hgeomB, hmB, hres⟩
              · rw [ite_eq_right haEqv]
                rw [ite_eq_right (fun h => haEqv h.2.2.1)] at hprobe
                sym => fsteps; tactic => exact ⟨regsA, hgeomA, hmA, hprobe⟩
            · sym => fsteps; tactic =>
                exact hQ 2#32 regsA mA hgeomA hmA (Or.inr ⟨hcap0, hent0, rfl⟩)
          · by_cases haeq : ent.a = a
            · have haT : (exprOf ent.a).eqv ea = true := by
                have haEq : exprOf ent.a = ea := hExprDet a _ _ (haeq ▸ hEntA) haMem
                rw [haEq]; exact lkExpr_eqWith_refl false ea
              sym => fsteps; tactic =>
                exact hJa (1#32, regsC) m1 ⟨hgeomC, hm1, Or.inl (by rw [ite_eq_left haT])⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ ?_
              dsimp only [vals, Arg.val, lkExprEqvSpec]
              refine ⟨NatAt, IntAt, exprOf ent.a, ea, regsC, live, mR, hm1,
                hNatC, hIntC, hLevDet, hExprDet, hEntA, haMem,
                fun res regsA mA hgeomA hmA hres => ?_⟩
              exact hJa (res, regsA) mA ⟨SameRegionsGeom.trans hgeomC hgeomA, hmA, hres⟩
        · rw [ite_eq_right (fun h => hhb h.2.1)] at hprobe
          sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1, hprobe⟩
      · rw [ite_eq_right (fun h => hha h.1)] at hprobe
        sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1, hprobe⟩
  · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
    have hsEq : cap.toNat - step.toNat = 0 := by omega
    rw [hsEq] at hprobe; unfold lkExprPsetProbeOrdered at hprobe
    clear ih
    sym => fsteps; tactic =>
      exact hQ 0#32 regsC m1 hgeomC hm1
        (Or.inl (by dsimp only [target] at hprobe; rw [← hprobe]; rfl))

/-- Full symmetric WP specification for `lk_expr_pset_contains(rt, pool, s, t, u)`. -/
@[expose] def lkExprPsetContainsSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, t, u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap)
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR ∧
      LkNatPairCompat NatAt mR ∧ LkIntPairCompat IntAt mR ∧
      LkLevelMemDet NatAt mR ∧ LkExprMemDet NatAt IntAt mR ∧
      lkExprMemAt NatAt IntAt mR et t ∧ lkExprMemAt NatAt IntAt mR eu u ∧
      (cap ≠ 0#64 → entries ≠ 0#64 →
        es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        let ht := lkDataHash et.data
        let hu := lkDataHash eu.data
        ∀ e ∈ es, e.state ≠ 0#64 →
          e.ha = (if ht.ult hu then ht else hu) →
          e.hb = (if ht.ult hu then hu else ht) →
          lkExprMemAt NatAt IntAt mR (exprOf e.a) e.a ∧
          lkExprMemAt NatAt IntAt mR (exprOf e.b) e.b) ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = (if lkExprPsetHasSym exprOf entries cap es et eu then 1#32 else 0#32) ∨
         (cap ≠ 0#64 ∧ entries ≠ 0#64 ∧ res = 2#32)) →
        Q (res, ()) m'

theorem lk_expr_pset_contains_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hOrd : Γ.Has "lk_expr_pset_contains_ordered" lkExprPsetContainsOrderedSpec) :
    ∀ xs m Q X, lkExprPsetContainsSpec xs m Q X →
      Func.wp Γ lk_expr_pset_contains.body xs m Q X := by
  rintro ⟨rt, pool, s, t, u, ⟨⟩⟩ m0 Q X
    ⟨NatAt, IntAt, exprOf, et, eu, regs, live, entries, cap, len, es, allocCap, R, mR,
      hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, htMem, huMem, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_contains, lk_expr_pset_contains_body]
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine lkExprMemAt_hash_lift hm0 htMem ?_
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine lkExprMemAt_hash_lift hm0 huMem ?_
  by_cases hlt : (lkDataHash et.data).ult (lkDataHash eu.data) = true
  · sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
    dsimp only [vals, Arg.val, lkExprPsetContainsOrderedSpec]
    refine ⟨NatAt, IntAt, exprOf, et, eu, regs, live, entries, cap, len, es, allocCap, R, mR,
      hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, htMem, huMem, fun hc he => ?_,
      fun res regs' m' hgeom hm' hres => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hSlots hc he
      refine ⟨h1, h2, fun e hem hst hha hhb => h3 e hem hst ?_ ?_⟩
      · simpa [hlt] using hha
      · simpa [hlt] using hhb
    · exact hQ res regs' m' hgeom hm' (by
        simpa [lkExprPsetHasSym, hlt] using hres)
  · have hltF : (lkDataHash et.data).ult (lkDataHash eu.data) = false :=
      Bool.eq_false_iff.mpr hlt
    by_cases hgt : (lkDataHash eu.data).ult (lkDataHash et.data) = true
    · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
      dsimp only [vals, Arg.val, lkExprPsetContainsOrderedSpec]
      refine ⟨NatAt, IntAt, exprOf, eu, et, regs, live, entries, cap, len, es, allocCap, R, mR,
        hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, huMem, htMem, fun hc he => ?_,
        fun res regs' m' hgeom hm' hres => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hSlots hc he
        refine ⟨h1, h2, fun e hem hst hha hhb => h3 e hem hst ?_ ?_⟩
        · simpa [hltF] using hha
        · simpa [hltF] using hhb
      · exact hQ res regs' m' hgeom hm' (by
          simpa [lkExprPsetHasSym, hltF, hgt] using hres)
    · have hgtF : (lkDataHash eu.data).ult (lkDataHash et.data) = false :=
        Bool.eq_false_iff.mpr hgt
      have hheq : lkDataHash et.data = lkDataHash eu.data := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.ult, decide_eq_false_iff_not] at hltF hgtF; omega
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
      dsimp only [vals, Arg.val, lkExprPsetContainsOrderedSpec]
      refine ⟨NatAt, IntAt, exprOf, et, eu, regs, live, entries, cap, len, es, allocCap, R, mR,
        hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, htMem, huMem, fun hc he => ?_,
        fun r1 regs1 m1 hgeom1 hm1 hr1 => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hSlots hc he
        refine ⟨h1, h2, fun e hem hst hha hhb => h3 e hem hst ?_ ?_⟩
        · simpa [hltF, hheq] using hha
        · simpa [hltF, hheq] using hhb
      · rcases hr1 with rfl | ⟨hc0, he0, rfl⟩
        · by_cases h1 : lkExprPsetHasOrdered exprOf entries cap es et eu = true
          · rw [ite_eq_left h1]
            sym => fsteps; tactic =>
              exact hQ 1#32 regs1 m1 hgeom1 hm1
                (Or.inl (by simp [lkExprPsetHasSym, hltF, hgtF, h1]))
          · have h1F : lkExprPsetHasOrdered exprOf entries cap es et eu = false :=
              Bool.eq_false_iff.mpr h1
            rw [ite_eq_right h1]
            sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
            dsimp only [vals, Arg.val, lkExprPsetContainsOrderedSpec]
            refine ⟨NatAt, IntAt, exprOf, eu, et, regs1, live, entries, cap, len, es, allocCap,
              R, mR, hm1, hmR, hNatC, hIntC, hLevDet, hExprDet, huMem, htMem, fun hc he => ?_,
              fun r2 regs2 m2 hgeom2 hm2 hr2 => ?_⟩
            · obtain ⟨h1', h2', h3'⟩ := hSlots hc he
              refine ⟨h1', h2', fun e hem hst hha hhb => h3' e hem hst ?_ ?_⟩
              · simpa [hltF, hheq] using hha
              · simpa [hltF, hheq] using hhb
            · exact hQ r2 regs2 m2 (SameRegionsGeom.trans hgeom1 hgeom2) hm2 (by
                simpa [lkExprPsetHasSym, hltF, hgtF, h1F] using hr2)
        · sym => fsteps; tactic =>
            exact hQ 2#32 regs1 m1 hgeom1 hm1 (Or.inr ⟨hc0, he0, rfl⟩)

/-! ## 5. `lk_expr_pset_insert` -/

/-- Pure empty-slot linear-probe finder for `lk_expr_pset_insert`. -/
@[expose] def lkExprPsetFindEmpty (es : List LkExprPairEntryVal) (mask idx : BitVec 64) :
    Nat → Option (BitVec 64)
  | 0 => none
  | fuel + 1 =>
    if (es.getD idx.toNat LkExprPairEntryVal.empty).state = 0#64 then some idx
    else lkExprPsetFindEmpty es mask ((idx + 1#64) &&& mask) fuel

/-- Hash-ordered canonical pair `(a, b, ha, hb)` with `ha ≤ hb` used by `lk_expr_pset_insert`. -/
@[expose] def lkExprPsetCanonPair (t u : BitVec 64) (ht hu : BitVec 32) :
    BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 :=
  if ht.ule hu then (t, u, ht, hu) else (u, t, hu, ht)

/-- Post-rehash state invariant carried across `lk_expr_pset_insert`'s optional rehash join. -/
@[expose] def lkExprPsetInsStateOk (rt s : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (mObj : Mem 64)
    (regs1 : List RegionEntry) (live1 : AllocMap) (entries1 cap1 : BitVec 64)
    (es1 : List LkExprPairEntryVal) (allocCap1 : Nat) (m1 : Mem 64) : Prop :=
  SameRegionsGeom regs regs1 ∧ entries1 ≠ 0#64 ∧ cap1 ≠ 0#64 ∧ es1.length = cap1.toNat ∧
  cap1.toNat < 2 ^ 58 ∧ cap1.toNat * 32 ≤ allocCap1 ∧ allocCap1 ≤ 2 ^ 64 ∧
  live1 entries1 = some allocCap1 ∧
  lkExprPsetCountUsed es1 = (if entries = 0#64 then 0 else lkExprPsetCountUsed es) ∧
  (∀ xa xb xha xhb,
    (∃ e ∈ es1, e.state = 1#64 ∧ e.a = xa ∧ e.b = xb ∧ e.ha = xha ∧ e.hb = xhb) ↔
    (entries ≠ 0#64 ∧
      ∃ e ∈ es, e.state = 1#64 ∧ e.a = xa ∧ e.b = xb ∧ e.ha = xha ∧ e.hb = xhb)) ∧
  (cap ≠ 0#64 → cap.ult ((len + 1#64) * 2#64) = false →
    live1 = live ∧ entries1 = entries ∧ cap1 = cap ∧ es1 = es) ∧
  ((cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true) →
    live entries1 = none ∧ len.toNat < cap1.toNat ∧
    (∀ e ∈ es1, e.state = 0#64 ∨ e.state = 1#64) ∧
    live1 = (if entries = 0#64 then AllocMap.insert live entries1 allocCap1
      else (AllocMap.insert live entries1 allocCap1).erase entries)) ∧
  (MultiHeapInv rt regs1 live1 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
   lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ Eq mObj) m1

/-- Full WP specification for `lk_expr_pset_insert(rt, pool, s, t, u)`: checks symmetric
membership via `lk_expr_pset_contains`, auto-rehashes via `lk_expr_pset_rehash`, canonicalizes
`hash(a) <= hash(b)`, probes for an empty slot, and `lk_inc`s both `a` and `b`. -/
@[expose] def lkExprPsetInsertSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, t, u, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap)
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (mObj mR : Mem 64),
      (entries = 0#64 ↔ cap = 0#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        lkExprPsetCountUsed es ≤ len.toNat ∧
        cap.toNat * 32 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧ live entries = some allocCap) ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkExprPsetHdrMem s entries cap len ⋆
       lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) mR ∧
      LkNatPairCompat NatAt mR ∧ LkIntPairCompat IntAt mR ∧
      LkLevelMemDet NatAt mR ∧ LkExprMemDet NatAt IntAt mR ∧
      lkExprMemAt NatAt IntAt mObj et t ∧ lkExprMemAt NatAt IntAt mObj eu u ∧
      (cap ≠ 0#64 → entries ≠ 0#64 →
        let ht := lkDataHash et.data
        let hu := lkDataHash eu.data
        ∀ e ∈ es, e.state ≠ 0#64 →
          e.ha = (if ht.ult hu then ht else hu) →
          e.hb = (if ht.ult hu then hu else ht) →
          lkExprMemAt NatAt IntAt mR (exprOf e.a) e.a ∧
          lkExprMemAt NatAt IntAt mR (exprOf e.b) e.b) ∧
      (∀ regs' m', cap ≠ 0#64 → entries ≠ 0#64 → SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mR) m' → Q (2#32, ()) m') ∧
      if lkExprPsetHasSym exprOf entries cap es et eu = true then
        ∀ regs' m', SameRegionsGeom regs regs' →
          (MultiHeapInv rt regs' live ⋆ Eq mR) m' → Q (0#32, ()) m'
      else
        (∀ regs' m', (cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true) →
          SameRegionsGeom regs regs' →
          (MultiHeapInv rt regs' live ⋆ lkExprPsetHdrMem s entries cap len ⋆
           lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) m' →
          Q (2#32, ()) m') ∧
        (∀ regs1 live1 entries1 cap1 es1 allocCap1 m1,
          lkExprPsetInsStateOk rt s regs live entries cap len es mObj
            regs1 live1 entries1 cap1 es1 allocCap1 m1 →
          let (a, b, ha, hb) := lkExprPsetCanonPair t u (lkDataHash et.data) (lkDataHash eu.data)
          match lkExprPsetFindEmpty es1 (cap1 - 1#64)
              (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap1 - 1#64)) cap1.toNat with
          | none => Q (2#32, ()) m1
          | some dst =>
            dst.toNat < cap1.toNat →
            (es1.getD dst.toNat LkExprPairEntryVal.empty).state = 0#64 →
            lkIncSpec (a, ()) m1
              (fun _ m2 =>
                ∃ R2 : Mem 64 → Prop,
                  (MultiHeapInv rt regs1 live1 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
                   lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R2) m2 ∧
                  lkIncSpec (b, ()) m2
                    (fun _ m3 =>
                      ∃ R3 : Mem 64 → Prop,
                        (MultiHeapInv rt regs1 live1 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
                         lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R3) m3 ∧
                        ∀ m4,
                          (MultiHeapInv rt regs1 live1 ⋆
                           lkExprPsetHdrMem s entries1 cap1 (len + 1#64) ⋆
                           lkExprPsetBufFoot entries1 cap1
                             (es1.set dst.toNat ⟨a, b, ha, hb, 1#64⟩) allocCap1 ⋆ R3) m4 →
                          Q (1#32, ()) m4)
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))

private theorem allocMap_live_new {live : AllocMap} {entries ne : BitVec 64}
    {oldCap newCap : Nat} (hnone : live ne = none)
    (hold : entries ≠ 0#64 → live entries = some oldCap) :
    (if entries = 0#64 then AllocMap.insert live ne newCap
     else (AllocMap.insert live ne newCap).erase entries) ne = some newCap := by
  by_cases he0 : entries = 0#64
  · rw [ite_eq_left he0]; simp [AllocMap.insert]
  · rw [ite_eq_right he0]
    have hne : ne ≠ entries := fun h => by
      subst h; have := hold he0; rw [hnone] at this; cases this
    simp [AllocMap.erase, AllocMap.insert, hne]

private theorem wp_pset_ternary {Γ : Env} {t : Ty} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {body : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hBody : wp Γ Q X (body (v, ())) m)
    (hEntry : ∀ J : Cont [t], (∀ x m', m' = m ∧ x = v → J (x, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_state1 (t := t) (α := Val t) (fun x => x) (fun x m' => m' = m ∧ x = v)
    (fun _ _ _ ⟨rfl, rfl⟩ => hBody) hEntry

theorem lk_expr_pset_insert_wp (Γ : Env)
    (hCont : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsSpec)
    (hRehash : Γ.Has "lk_expr_pset_rehash" lkExprPsetRehashSpec)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkExprPsetInsertSpec xs m Q X → Func.wp Γ lk_expr_pset_insert.body xs m Q X := by
  rintro ⟨rt, pool, s, t, u, ⟨⟩⟩ m0 Q X
    ⟨NatAt, IntAt, exprOf, et, eu, regs, live, entries, cap, len, es, allocCap, mObj, mR,
      hec, hes, hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, htObj, huObj, hSlots, hOomCont, hBr⟩
  dsimp only [Func.wp, lk_expr_pset_insert, lk_expr_pset_insert_body]
  have hmR_F : ((lkExprPsetHdrMem s entries cap len ⋆
      lkExprPsetBufFoot entries cap es allocCap) ⋆ Eq mObj) mR := by sep_ac hmR
  have htMem : lkExprMemAt NatAt IntAt mR et t := lkExprMemAt_lift_m hmR_F htObj
  have huMem : lkExprMemAt NatAt IntAt mR eu u := lkExprMemAt_lift_m hmR_F huObj
  apply wp_call_of_spec; refine hCont _ _ _ _ ?_; dsimp only [vals, Arg.val, lkExprPsetContainsSpec]
  refine ⟨NatAt, IntAt, exprOf, et, eu, regs, live, entries, cap, len, es, allocCap, Eq mObj, mR,
    hm0, hmR, hNatC, hIntC, hLevDet, hExprDet, htMem, huMem,
    fun hc he => ⟨(hes he).1, (hes he).2.1, hSlots hc he⟩,
    fun pres regs1 m1 hgeom1 hm1 hpres => ?_⟩
  rcases hpres with rfl | ⟨hc0, he0, rfl⟩
  · by_cases hhas : lkExprPsetHasSym exprOf entries cap es et eu = true
    · rw [ite_eq_left hhas] at hBr ⊢
      sym => fsteps_nogrp; ftactic =>
      refine wp_pset_ternary 0#32 (by sym => fsteps; tactic => exact hBr regs1 m1 hgeom1 hm1)
        (fun J hJ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
    · rw [ite_eq_right hhas] at hBr ⊢
      rcases hBr with ⟨hOomReh, hInsPost⟩
      have hm1Unp : (MultiHeapInv rt regs1 live ⋆ lkExprPsetHdrMem s entries cap len ⋆
          lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) m1 := by
        have h := sep_eq_unpack hmR hm1; sep_ac h
      have hm1Hdr : (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
          (MultiHeapInv rt regs1 live ⋆
           lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj)) m1 := by
        unfold lkExprPsetHdrMem at hm1Unp; sep_ac hm1Unp
      sym => fsteps_nogrp; ftactic =>
      let JoinS := BitVec 64 × List RegionEntry × AllocMap × BitVec 64 ×
        List LkExprPairEntryVal × Nat
      refine wp_join_state1 (t := i64) (α := JoinS) (fun st => st.1)
        (fun st m2 =>
          lkExprPsetInsStateOk rt s regs live entries cap len es mObj
            st.2.1 st.2.2.1 st.2.2.2.1 st.1 st.2.2.2.2.1 st.2.2.2.2.2 m2)
        (fun _ ⟨cap1, regs2, live2, entries1, es1, allocCap1⟩ m2 hSt => ?_)
        (fun Jmain hJmain => ?_)
      · dsimp only at hSt
        rcases hSt with ⟨hgeom2, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1,
          hnoReh, hReh, hm2⟩
        have hPost1 := hInsPost regs2 live2 entries1 cap1 es1 allocCap1 m2
          ⟨hgeom2, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm2⟩
        have hm2Obj : ((MultiHeapInv rt regs2 live2 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
            lkExprPsetBufFoot entries1 cap1 es1 allocCap1) ⋆ Eq mObj) m2 := by sep_ac hm2
        have hm2Hdr : (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) len ⋆
            (MultiHeapInv rt regs2 live2 ⋆ lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆
             Eq mObj)) m2 := by
          unfold lkExprPsetHdrMem at hm2; sep_ac hm2
        clear hm0 hm1 hm1Unp hm1Hdr hmR hmR_F
        apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
        refine lkExprMemAt_hash_lift hm2Obj htObj ?_
        apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
        refine lkExprMemAt_hash_lift hm2Obj huObj ?_
        let pCanon := lkExprPsetCanonPair t u (lkDataHash et.data) (lkDataHash eu.data)
        let a := pCanon.1; let b := pCanon.2.1
        let ha := pCanon.2.2.1; let hb := pCanon.2.2.2
        have hleCases : ∀ {ty : Ty} (v1 v2 : Val ty),
            (lkDataHash et.data).ule (lkDataHash eu.data) = true ∨
            (lkDataHash et.data).ule (lkDataHash eu.data) = false := fun _ _ => by
          cases (lkDataHash et.data).ule (lkDataHash eu.data) <;> simp
        refine wp_pset_ternary a ?_ (fun J hJ => by
          rcases hleCases t u with hle | hle
          · sym => fsteps; tactic => exact ⟨rfl, by simp [a, pCanon, lkExprPsetCanonPair, hle]⟩
          · sym => fsteps; tactic => exact ⟨rfl, by simp [a, pCanon, lkExprPsetCanonPair, hle]⟩)
        refine wp_pset_ternary b ?_ (fun J hJ => by
          rcases hleCases t u with hle | hle
          · sym => fsteps; tactic => exact ⟨rfl, by simp [b, pCanon, lkExprPsetCanonPair, hle]⟩
          · sym => fsteps; tactic => exact ⟨rfl, by simp [b, pCanon, lkExprPsetCanonPair, hle]⟩)
        refine wp_pset_ternary ha ?_ (fun J hJ => by
          rcases hleCases t u with hle | hle
          · sym => fsteps; tactic => exact ⟨rfl, by simp [ha, pCanon, lkExprPsetCanonPair, hle]⟩
          · sym => fsteps; tactic => exact ⟨rfl, by simp [ha, pCanon, lkExprPsetCanonPair, hle]⟩)
        refine wp_pset_ternary hb ?_ (fun J hJ => by
          rcases hleCases t u with hle | hle
          · sym => fsteps; tactic => exact ⟨rfl, by simp [hb, pCanon, lkExprPsetCanonPair, hle]⟩
          · sym => fsteps; tactic => exact ⟨rfl, by simp [hb, pCanon, lkExprPsetCanonPair, hle]⟩)
        have hPost2 :
            match lkExprPsetFindEmpty es1 (cap1 - 1#64)
                (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap1 - 1#64)) cap1.toNat with
            | none => Q (2#32, ()) m2
            | some dst =>
              dst.toNat < cap1.toNat →
              (es1.getD dst.toNat LkExprPairEntryVal.empty).state = 0#64 →
              lkIncSpec (a, ()) m2
                (fun _ m3 =>
                  ∃ R2 : Mem 64 → Prop,
                    (MultiHeapInv rt regs2 live2 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
                     lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R2) m3 ∧
                    lkIncSpec (b, ()) m3
                      (fun _ m4 =>
                        ∃ R3 : Mem 64 → Prop,
                          (MultiHeapInv rt regs2 live2 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
                           lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R3) m4 ∧
                          ∀ m5,
                            (MultiHeapInv rt regs2 live2 ⋆
                             lkExprPsetHdrMem s entries1 cap1 (len + 1#64) ⋆
                             lkExprPsetBufFoot entries1 cap1
                               (es1.set dst.toNat ⟨a, b, ha, hb, 1#64⟩) allocCap1 ⋆ R3) m5 →
                            Q (1#32, ()) m5)
                      (fun _ _ _ _ => False))
                (fun _ _ _ _ => False) := hPost1
        let probeRes := lkExprPsetFindEmpty es1 (cap1 - 1#64)
          (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap1 - 1#64)) cap1.toNat
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
        sym => fsteps_nogrp; ftactic =>
        refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun st => (st.1, st.2, ())) (fun st => cap1.toNat - st.2.toNat)
          (fun st => st.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat ∧
            lkExprPsetFindEmpty es1 (cap1 - 1#64) st.1 (cap1.toNat - st.2.toNat) = probeRes)
          (fun _ hL => hL (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap1 - 1#64), 0#64)
            ⟨Nat.zero_le _, bv64_and_sub1_lt _ _ hc1, rfl⟩)
          fun L ⟨idx, step⟩ ⟨hsle, hilt, hprobe⟩ ih => ?_
        dsimp only [Blocks.get] at hsle hilt hprobe ⊢
        by_cases hslt : step.toNat < cap1.toNat
        · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
          have hidxB : idx.toNat < es1.length := by omega
          have hstep1 := bv64_add1_toNat (a := step) (by omega)
          let ent := es1[idx.toNat]'hidxB
          let tail1 := region (entries1 + BitVec.ofNat 64 (cap1.toNat * 32))
            (allocCap1 - cap1.toNat * 32)
          have hm2Buf : (lkExprPsetEntriesMem entries1 es1 ⋆
              (lkExprPsetHdrMem s entries1 cap1 len ⋆ tail1 ⋆
               MultiHeapInv rt regs2 live2 ⋆ Eq mObj)) m2 := by
            unfold lkExprPsetBufFoot at hm2; rw [ite_eq_right he1] at hm2
            dsimp only [tail1]; sep_ac hm2
          obtain ⟨R', hslot, _⟩ := lkExprPsetEntriesMem_focus_frame (m := m2) hidxB hm2Buf
          rw [bv64_mul32_eq idx (by omega)] at hslot
          unfold LkExprPairEntryVal.atPtr at hslot
          rw [show cap1.toNat - step.toNat = (cap1.toNat - (step.toNat + 1)) + 1 by omega]
            at hprobe
          unfold lkExprPsetFindEmpty at hprobe
          rw [getD_eq_getElem hidxB] at hprobe
          by_cases hst0 : ent.state = 0#64
          · rw [ite_eq_left hst0] at hprobe
            dsimp only [probeRes] at hprobe
            have hIncA := hPost2; rw [← hprobe] at hIncA
            have hIncA' := hIncA hilt (by rw [getD_eq_getElem hidxB]; exact hst0)
            clear ih hm2Buf hm2Hdr
            sym => fsteps_nogrp; ftactic =>
            clear hslot
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            refine lkIncSpec_mono hIncA' (fun _ m3 ⟨R2, hm3, hIncB⟩ => ?_)
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            refine lkIncSpec_mono hIncB (fun _ m4 ⟨R3, hm4, hFin⟩ => ?_)
            have hm4Buf : (lkExprPsetEntriesMem entries1 es1 ⋆
                (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) len ⋆
                 tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆ R3)) m4 := by
              unfold lkExprPsetHdrMem lkExprPsetBufFoot at hm4
              rw [ite_eq_right he1] at hm4; dsimp only [tail1]; sep_ac hm4
            obtain ⟨R4', hslot4, hClose4⟩ :=
              lkExprPsetEntriesMem_focus_frame (m := m4) hidxB hm4Buf
            rw [bv64_mul32_eq idx (by omega)] at hslot4 hClose4
            unfold LkExprPairEntryVal.atPtr at hslot4
            clear hm4 hm4Buf hm3
            sym => fsteps; tactic =>
              rename_i hm5
              have hm5' := hClose4 (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆
                cell64 (s + 16#64) (len + 1#64) ⋆ tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆ R3)
                ⟨a, b, ha, hb, 1#64⟩ _ (by unfold LkExprPairEntryVal.atPtr; sep_ac hm5)
              apply hFin
              unfold lkExprPsetHdrMem lkExprPsetBufFoot; rw [ite_eq_right he1]
              dsimp only [tail1] at hm5'; sep_ac hm5'
          · rw [ite_eq_right hst0] at hprobe
            have hnext := ih (((idx + 1#64) &&& (cap1 - 1#64)), step + 1#64)
              (by dsimp only; omega)
              ⟨by dsimp only; omega, bv64_and_sub1_lt _ _ hc1, by simpa [hstep1] using hprobe⟩
            clear ih hm2Buf hm2Hdr
            sym => fsteps
        · have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
          have hsEq : cap1.toNat - step.toNat = 0 := by omega
          rw [hsEq] at hprobe; unfold lkExprPsetFindEmpty at hprobe
          dsimp only [probeRes] at hprobe
          clear ih
          sym => fsteps; tactic =>
            have hFull := hPost2; rw [← hprobe] at hFull; exact hFull
      · by_cases hc0 : cap = 0#64
        · have he0 : entries = 0#64 := hec.mpr hc0
          subst hc0; subst he0
          sym => fsteps_nogrp; ftactic =>
          clear hm1Hdr
          apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
          dsimp only [vals, Arg.val, lkExprPsetRehashSpec]
          refine ⟨regs1, live, 0#64, 0#64, len, es, allocCap, Eq mObj,
            fun h => absurd rfl h, hm1Unp, fun ok m2 hok => ?_⟩
          rcases hok with ⟨rfl, _, hm2⟩ |
            ⟨rfl, hc1, _, hleMax, hlenLt, regs2, ne, newEs, newAllocCap,
              hgeom2, hne0, _, hliveNone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hm2⟩
          · sym => fsteps; tactic =>
              exact hOomReh regs1 m2 (Or.inl rfl) hgeom1 hm2
          · have hm2Cap : (cell64 (s + 8#64) 16#64 ⋆
                (cell64 s ne ⋆ cell64 (s + 16#64) len ⋆ MultiHeapInv rt regs2
                  (AllocMap.insert live ne newAllocCap) ⋆
                  lkExprPsetBufFoot ne 16#64 newEs newAllocCap ⋆ Eq mObj)) m2 := by
              unfold lkExprPsetHdrMem at hm2; simp only [↓reduceIte] at hm2; sep_ac hm2
            sym => fsteps; tactic =>
              exact hJmain (16#64, regs2, AllocMap.insert live ne newAllocCap, ne, newEs,
                newAllocCap) m2
                ⟨SameRegionsGeom.trans hgeom1 hgeom2, hne0, hc1, hesLen1, by dsimp only; decide,
                  hle1, hfit1, by simp [AllocMap.insert], hcnt1, hmem1,
                  fun h => absurd rfl h,
                  fun _ => ⟨hliveNone, hlenLt, hst1, by simp⟩, by simpa using hm2⟩
        · have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i64) (α := JoinS) (fun st => st.1)
            (fun st m2 =>
              lkExprPsetInsStateOk rt s regs live entries cap len es mObj
                st.2.1 st.2.2.1 st.2.2.2.1 st.1 st.2.2.2.2.1 st.2.2.2.2.2 m2)
            (fun _ st m2 h => hJmain st m2 h)
            (fun Jsub hJsub => ?_)
          by_cases hgrow : cap.ult ((len + 1#64) * 2#64) = true
          · sym => fsteps_nogrp; ftactic =>
            clear hm1Hdr
            apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
            dsimp only [vals, Arg.val, lkExprPsetRehashSpec]
            refine ⟨regs1, live, entries, cap, len, es, allocCap, Eq mObj,
              hes, hm1Unp, fun ok m2 hok => ?_⟩
            rcases hok with ⟨rfl, _, hm2⟩ |
              ⟨rfl, hc1, _, hleMax, hlenLt, regs2, ne, newEs, newAllocCap,
                hgeom2, hne0, _, hliveNone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hm2⟩
            · sym => fsteps; tactic =>
                exact hOomReh regs1 m2 (Or.inr hgrow) hgeom1 hm2
            · have hm2Cap : (cell64 (s + 8#64) (cap <<< 1#64) ⋆
                  (cell64 s ne ⋆ cell64 (s + 16#64) len ⋆ MultiHeapInv rt regs2
                    ((AllocMap.insert live ne newAllocCap).erase entries) ⋆
                    lkExprPsetBufFoot ne (cap <<< 1#64) newEs newAllocCap ⋆ Eq mObj)) m2 := by
                unfold lkExprPsetHdrMem at hm2; rw [ite_eq_right he0] at hm2; sep_ac hm2
              have hliveNew := allocMap_live_new (newCap := newAllocCap) hliveNone
                (fun h => (hes h).2.2.2.2.2)
              rw [ite_eq_right he0] at hliveNew
              sym => fsteps; tactic =>
                exact hJsub (cap <<< 1#64, regs2,
                  (AllocMap.insert live ne newAllocCap).erase entries, ne, newEs, newAllocCap) m2
                  ⟨SameRegionsGeom.trans hgeom1 hgeom2, hne0, hc1, hesLen1,
                    by change (cap <<< 1).toNat < 2 ^ 58; omega,
                    hle1, hfit1, hliveNew, hcnt1, hmem1,
                    fun _ hno => absurd hgrow (by rw [hno]; decide),
                    fun _ => ⟨hliveNone, hlenLt, hst1, by rw [ite_eq_right he0]⟩, by
                      rw [ite_eq_right he0] at hm2; exact hm2⟩
          · have hgrowF : cap.ult ((len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
            obtain ⟨hesLen, hcapLt, _, hcapLe, hfit, hliveOld⟩ := hes he0
            sym => fsteps; tactic =>
              exact hJsub (cap, regs1, live, entries, es, allocCap) m1
                ⟨hgeom1, he0, hc0, hesLen, hcapLt, hcapLe, hfit, hliveOld,
                  by rw [ite_eq_right he0],
                  fun _ _ _ _ => ⟨fun h => ⟨he0, h⟩, fun h => h.2⟩,
                  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
                  fun h => h.elim (fun h0 => absurd h0 hc0) (fun hg => absurd hg hgrow), hm1Unp⟩
  · sym => fsteps_nogrp; ftactic =>
    refine wp_pset_ternary 2#32
      (by sym => fsteps; tactic => exact hOomCont regs1 m1 hc0 he0 hgeom1 hm1)
      (fun J hJ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
