/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaField
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Join
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proof for `ca_field_build_ideal_algebraic` (Fn 17)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`)
for `ca_field_build_ideal_algebraic` in `Flint/Src/CaField.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

private theorem bigInt_denotes_one_ib (st : PoolState) : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; decide, by unfold encodeInline; decide⟩

private theorem ib_lt24_64 {n : Nat} (h : n < 2 ^ 24) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem ib_lt24_mul40 {n : Nat} (h : n < 2 ^ 24) : 40 * n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem ib_lt24_mul40_le {n : Nat} (h : n < 2 ^ 24) : 40 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (ib_lt24_mul40 h)
private theorem ib_lt56_mul8 {n : Nat} (h : n < 2 ^ 56) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide))
private theorem ib_40_split {nv l : Nat} (hlt : l < nv) :
    40 * (nv - l) = 40 + 40 * (nv - (l + 1)) := by
  have h1 : nv - l = (nv - (l + 1)) + 1 := by
    have hle : l + 1 ≤ nv := hlt
    rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
  rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_comm]
private theorem ib_40_addr (gens : BitVec 64) {nv l : Nat} (hlt : l < nv) (hnv : nv < 2 ^ 24) :
    gens + BitVec.ofNat 64 (40 * l) + BitVec.ofNat 64 40 =
      gens + BitVec.ofNat 64 (40 * (l + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 40 * l < 2 ^ 64 := ib_lt24_mul40 (Nat.lt_trans hlt hnv)
  have h2 : 40 * (l + 1) < 2 ^ 64 := ib_lt24_mul40 (Nat.lt_of_le_of_lt hlt hnv)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by decide : 40 < 2 ^ 64), Nat.mod_eq_of_lt h2,
    Nat.mul_succ, Nat.mod_eq_of_lt (Nat.mul_succ 40 l ▸ h2)]
private theorem ib_cells5_region40 {p v0 v1 v2 v3 v4 : BitVec 64} {m : Mem 64}
    (h : (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4) m) : region p 40 m := by
  have ha : array64 p [v0, v1, v2, v3, v4] m := by
    simp only [array64]
    rw [show p + 8 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
        show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl]
    fperm h
  exact array64_to_region (by simp) ha

private theorem polyLastD_eq_getElem_ib {P : FmpzPoly} (h : 0 < P.length) :
    polyLastD P 0 = P[P.length - 1]'(Nat.sub_lt h (by decide)) := by
  induction P with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [polyLastD, List.length_cons]
      have hpos : 0 < (b :: bs).length := Nat.zero_lt_succ _
      rw [ih hpos]; rfl

private theorem bigIntListDenotes_getElem_ib {st : PoolState} {hs : List (BitVec 64)}
    {zs : List Int} (h : BigIntListDenotes st hs zs) {k : Nat} (hk : k < zs.length) :
    ∃ hlt : k < hs.length, BigInt.Denotes st (hs[k]'hlt) (zs[k]'hk) := by
  induction hs generalizing zs k with
  | nil => cases zs with | nil => simp at hk | cons _ _ => exact False.elim h
  | cons x xs ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      cases k with
      | zero => exact ⟨Nat.zero_lt_succ _, h.1⟩
      | succ k' =>
        obtain ⟨hlt, hd⟩ := ih h.2 (Nat.lt_of_succ_lt_succ hk)
        exact ⟨Nat.succ_lt_succ hlt, hd⟩

private theorem fmpzMpolyArrayAt_mono {s1 s2 : PoolState} {p : BitVec 64} {gs : List FmpzMpoly}
    {m : Mem 64} (hExt : s1.Extends s2) (h : FmpzMpolyArrayAt s1 p gs m) :
    FmpzMpolyArrayAt s2 p gs m := by
  induction gs generalizing p m with
  | nil => exact h
  | cons g rest ih =>
    simp only [FmpzMpolyArrayAt] at h ⊢
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, rfl, hd, FmpzMpolyAt.mono hExt h1, ih h2⟩

private theorem fmpzMpolyArrayAt_append {st : PoolState} {p : BitVec 64}
    {xs ys : List FmpzMpoly} {m : Mem 64} :
    FmpzMpolyArrayAt st p (xs ++ ys) m ↔
      (FmpzMpolyArrayAt st p xs ⋆
        FmpzMpolyArrayAt st (p + BitVec.ofNat 64 (40 * xs.length)) ys) m := by
  induction xs generalizing p m with
  | nil => simp [FmpzMpolyArrayAt, emp_sep]
  | cons x xt ih =>
    simp only [List.cons_append, FmpzMpolyArrayAt, List.length_cons]
    have haddr : p + 40#64 + BitVec.ofNat 64 (40 * xt.length) =
        p + BitVec.ofNat 64 (40 * (xt.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : 40 + 40 * xt.length = 40 * (xt.length + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      rw [← Nat.add_mod, this]
    constructor
    · intro h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h
      have h2' := ih.mp h2; rw [haddr] at h2'
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2'⟩; fperm h0
    · intro h
      have h0 : (FmpzMpolyAt st p x ⋆ (FmpzMpolyArrayAt st (p + 40#64) xt ⋆
          FmpzMpolyArrayAt st (p + BitVec.ofNat 64 (40 * (xt.length + 1))) ys)) m := fperm% h
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp h0
      rw [← haddr] at h2
      exact sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ih.mpr h2⟩

private theorem evalMpolyC_xsq_sub_rad {nv k : Nat} {zArg : CComplex} {radP : FmpzMpoly}
    {env : Nat → CComplex} (hk : k < nv) (henvK : env k = caComplexSqrt zArg)
    (hrad : evalMpolyC radP env = zArg) :
    CComplex.cSub (evalMpolyC ⟨nv, [⟨1, List.ofFn fun j : Fin nv => if j.1 = k then 2 else 0⟩]⟩ env)
      (evalMpolyC radP env) = (0, 0) := by
  have hxsq : evalMpolyC ⟨nv, [⟨1, List.ofFn fun j : Fin nv => if j.1 = k then 2 else 0⟩]⟩ env =
      zArg := by
    simp only [evalMpolyC, List.foldl_cons, List.foldl_nil, Rat.intCast_one, CReal.ofRat_one,
      zero_cAdd_pair, one_cMul_pair, evalMonomialCAux_single_var env nv k 2 hk]
    simp only [caComplexPow, one_cMul_pair, henvK]
    exact caComplexSqrt_mul_self zArg
  rw [hxsq, hrad]
  apply CComplex.ext <;> simp only [CComplex.cSub, CReal.sub_eq_add_neg, CReal.add_neg_cancel]

private theorem ca_conserves_bump_add {ar0 ar1 : ArenaState} {al : Nat} {dF dOld : BitVec 64 → Prop}
    (hExt : ar0.Extends ar1) (hwf1 : (ar1.bump al).Wf)
    (hCons : ar0.Conserves ar1 dF dOld) :
    ar0.Conserves (ar1.bump al) dF
      (fun a => dOld a ∨ inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) al a) := by
  intro k
  have hc := hCons k
  have hd := ArenaState.Delta.trans hExt (ArenaState.Extends.bump ar1 al) hwf1 k
  have hb := ArenaState.Delta.bump (ar := ar1) (n := al) k
  rw [hd, hb]; dsimp only [ArenaState.bump] at hc ⊢
  constructor
  · rintro ((ho | hnew) | hr)
    · exact (hc.mp (Or.inl ho)).elim Or.inl
        (fun h => h.elim (fun hr0 => Or.inr (Or.inl hr0)) (fun hd0 => Or.inr (Or.inr (Or.inl hd0))))
    · exact Or.inr (Or.inr (Or.inr hnew))
    · exact (hc.mp (Or.inr hr)).elim Or.inl
        (fun h => h.elim (fun hr0 => Or.inr (Or.inl hr0)) (fun hd0 => Or.inr (Or.inr (Or.inl hd0))))
  · rintro (hf | hr0 | (hd0 | hnew))
    · exact (hc.mpr (Or.inl hf)).elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact (hc.mpr (Or.inr (Or.inl hr0))).elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact (hc.mpr (Or.inr (Or.inr hd0))).elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact Or.inl (Or.inr hnew)

private theorem ca_conserves_retire_drop {ar0 ar1 : ArenaState} {dF dKeep dDrop : BitVec 64 → Prop}
    (hCons : ar0.Conserves ar1 dF (fun a => dKeep a ∨ dDrop a)) :
    ar0.Conserves (ar1.retire dDrop) dF dKeep := by
  intro k; have hc := hCons k
  have hr : ar0.Delta (ar1.retire dDrop) k ↔ ar0.Delta ar1 k := Iff.rfl
  dsimp only [ArenaState.retire] at hr ⊢; rw [hr]
  exact ⟨fun h => hc.mp (h.elim (fun hk => Or.inl (Or.inl hk))
      (fun hr' => hr'.elim Or.inr (fun hd => Or.inl (Or.inr hd)))),
    fun h => (hc.mpr h).elim (fun h1 => h1.elim Or.inl (fun hd => Or.inr (Or.inr hd)))
      (fun hr' => Or.inr (Or.inl hr'))⟩

private theorem ca_conserves_iff {ar0 ar1 : ArenaState} {dF d1 d2 : BitVec 64 → Prop}
    (h : ar0.Conserves ar1 dF d1) (hEq : ∀ a, d1 a ↔ d2 a) :
    ar0.Conserves ar1 dF d2 :=
  fun a => by rw [← hEq a]; exact h a

private theorem ca_conserves_step_sub {ar0 ar1 ar2 : ArenaState}
    {dF dKeep dSub dSub' : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.Conserves ar1 dF (fun a => dKeep a ∨ dSub a))
    (hC12 : ar1.Conserves ar2 dSub dSub') :
    ar0.Conserves ar2 dF (fun a => dKeep a ∨ dSub' a) :=
  ArenaState.Conserves.trans hExt01 hExt12 hwf2 hC01 (ArenaState.Conserves.or_left hC12)

/-! ## `CaCtxCoreAt`, Ideal-Array, & Field-Packing Helpers -/

private theorem caCtxCoreAt_load_pool_ib {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 L.polyPtr = some L.poolPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨_, _, _, hq⟩ := caQqbarCtxPtrs_unpack
    (fperm% hu : (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  exact loadVal_cell64 (fperm% hq)

private theorem caCtxCoreAt_load_exts_ib {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (ctxPtr + 24#64) = some L.extsPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  exact loadVal_cell64 (fperm% hu)

private theorem caCtxCoreAt_load_args_ib {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (ctxPtr + 72#64) = some L.argsPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  exact loadVal_cell64 (fperm% hu)

private theorem caCtxCoreAt_split_pool_ib {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (BiPool.At L.poolPtr st ⋆ F ⋆ R) m ∧
      ∀ (R' : Mem 64 → Prop) (m' : Mem 64),
        (BiPool.At L.poolPtr st ⋆ F ⋆ R') m' →
        (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R') m' := by
  obtain ⟨hwf, hfs, has, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQ, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (fperm% hu : (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  let F : Mem 64 → Prop :=
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆
    FlintArenaAt L.arenaPtr ar ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆ cell64 (ctxPtr + 16#64) L.qctxPtr ⋆
    cell64 (ctxPtr + 24#64) L.extsPtr ⋆ cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctxPtr + 96#64) cs.precLim ⋆
    cell64 (ctxPtr + 104#64) cs.vietaLim ⋆ cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt st L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt st L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
      (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
    CaArgArrayAt st L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
      (144 * (L.argCap - (cs.args.length + aSkip)))
  refine ⟨F, ?_, fun R' m' hm' => ?_⟩
  · have hTot := sep_iff.mpr ⟨mQ, mT, rfl, hdQ, hQm, hT⟩; dsimp only [F]; fperm hTot
  · dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap) (m := m')
      h1 h2 h3 (fperm% hm')
    exact caCtxCoreAt_pack hwf hfs has (fperm% hq')

private theorem caCtxCoreAt_split_poly_ib {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      ∀ (st' : PoolState) (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ F st' ⋆ R') m' →
        (CaCtxCoreAt L ctxPtr st' ar' cs fSkip aSkip ⋆ R') m' := by
  obtain ⟨hwf, hfs, has, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQ, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (fperm% hu : (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  let F : PoolState → Mem 64 → Prop := fun s =>
    cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
    cell64 ctxPtr L.polyPtr ⋆ cell64 (ctxPtr + 8#64) L.arbPtr ⋆ cell64 (ctxPtr + 16#64) L.qctxPtr ⋆
    cell64 (ctxPtr + 24#64) L.extsPtr ⋆ cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆ cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆ cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆ cell64 (ctxPtr + 96#64) cs.precLim ⋆
    cell64 (ctxPtr + 104#64) cs.vietaLim ⋆ cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    CaFieldArrayAt s L.fieldsPtr cs.fields ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * (cs.fields.length + fSkip)))
      (96 * (L.fieldCap - (cs.fields.length + fSkip))) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * (cs.args.length + aSkip)))
      (144 * (L.argCap - (cs.args.length + aSkip)))
  refine ⟨F, ?_, fun s1 s2 m0 hExt hF => ?_, fun st' ar' R' m' hm' => ?_⟩
  · have hTot := sep_iff.mpr ⟨mQ, mT, rfl, hdQ, hQm, hT⟩
    have hraw : ((cell64 L.polyPtr L.poolPtr ⋆ cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆
        BiPool.At L.poolPtr st ⋆ FlintArenaAt L.arenaPtr ar) ⋆ (F st ⋆ R)) (mQ.union mT) := by
      dsimp only [F]; fperm hTot
    have hp := sep_mono (P' := CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar)
      (fun _ hx => by unfold CaPolyCtxPtrs; fperm hx) hraw
    fperm hp
  · dsimp only [F] at hF ⊢
    have hE := sep_mono (P' := CaExtArrayAt s2 L.extsPtr cs.exts)
      (fun _ h => CaExtArrayAt.mono hExt h) (fperm% hF : (CaExtArrayAt s1 _ _ ⋆ _) m0)
    have hFl := sep_mono (P' := CaFieldArrayAt s2 L.fieldsPtr cs.fields)
      (fun _ h => CaFieldArrayAt.mono hExt h)
      (fperm% hE : (CaFieldArrayAt s1 _ _ ⋆ _) m0)
    have hA := sep_mono (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap)
      (fun _ h => CaArgArrayAt.mono hExt h)
      (fperm% hFl : (CaArgArrayAt s1 _ _ _ ⋆ _) m0)
    fperm hA
  · dsimp only [F] at hm'
    have huP := sep_mono (P' := cell64 L.polyPtr L.poolPtr ⋆
        cell64 (L.polyPtr + 8#64) L.arenaPtr ⋆ BiPool.At L.poolPtr st' ⋆
        FlintArenaAt L.arenaPtr ar') (fun _ hx => hx)
      (fperm% hm' : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆ _) m')
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap) (m := m')
      h1 h2 h3 (fperm% huP)
    exact caCtxCoreAt_pack hwf hfs has (fperm% hq')

private theorem caCtxCoreAt_load_ext_info {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip ei : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hei : ei < cs.exts.length) (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * ei)) =
      some (caExtTag (cs.exts[ei]'hei).kind) ∧
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 16#64) =
      some (match (cs.exts[ei]'hei).argIdx with
        | some a => BitVec.ofNat 64 a | none => 0xFFFFFFFFFFFFFFFF#64) := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hei
    (fperm% hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, _, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
  have hsub := memSub_union_left hd
  cases harg : (cs.exts[ei]'hei).argIdx <;> rw [harg] at hE <;>
    exact ⟨loadVal_of_memSub hsub (loadVal_cell64 (fperm% hE)),
      loadVal_of_memSub hsub (loadVal_cell64 (fperm% hE))⟩

private theorem caCtxCoreAt_load_ext_qqbar_lc {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip ei : Nat} {P : FmpzPoly}
    {z : CComplex} {R : Mem 64 → Prop} {m : Mem 64} (hei : ei < cs.exts.length)
    (hk : (cs.exts[ei]'hei).kind = .qqbar P z) (hPlen : 2 ≤ P.length)
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    ∃ (cPtr lcH : BitVec 64), P.length < 2 ^ 58 ∧
      BigInt.Denotes st lcH (polyLastD P 0) ∧
      loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 32#64) = some cPtr ∧
      loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 40#64) =
        some (BitVec.ofNat 64 P.length) ∧
      loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * (P.length - 1))) = some lcH := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caExtArrayAt_split_idx hei
    (fperm% hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨mE, _, rfl, hd, ⟨_, _, hE⟩, _⟩ := sep_iff.mp hs
  rw [hk] at hE; dsimp only at hE
  obtain ⟨mP, _, huP, hdP, ⟨_, cPtr, hsP, tail, hhsLen, hAl58, hDen, hCells⟩, _⟩ := sep_iff.mp
    (fperm% hE : (FmpzPolyAt st _ P ⋆ _) mE)
  have hsub := memSub_trans (by rw [← huP]; exact memSub_union_left hdP) (memSub_union_left hd)
  have hPpos : 0 < P.length := Nat.lt_of_lt_of_le (by decide) hPlen
  have hSubLt : P.length - 1 < P.length := Nat.sub_lt hPpos (by decide)
  obtain ⟨hlt, hDenLast⟩ := bigIntListDenotes_getElem_ib hDen (k := P.length - 1) hSubLt
  have hldArr := loadVal_array64 (i := P.length - 1)
    (by rw [List.length_append, hhsLen]; exact Nat.lt_of_lt_of_le hSubLt (Nat.le_add_right _ _))
    (fperm% hCells : (array64 cPtr (hsP ++ tail) ⋆ _) mP)
  rw [List.getElem_append_left hlt] at hldArr
  refine ⟨cPtr, hsP[P.length - 1]'hlt, Nat.lt_of_le_of_lt (hhsLen ▸ Nat.le_add_right _ _) hAl58,
    by rw [polyLastD_eq_getElem_ib hPpos]; exact hDenLast,
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hCells)), ?_,
    loadVal_of_memSub hsub hldArr⟩
  have hL := loadVal_of_memSub hsub (loadVal_cell64
    (fperm% hCells : (cell64 (L.extsPtr + BitVec.ofNat 64 (224 * ei) + 32#64 + 8#64)
        (BitVec.ofNat 64 P.length) ⋆ _) mP))
  rw [show L.extsPtr + BitVec.ofNat 64 (224 * ei) + 32#64 + 8#64 =
    L.extsPtr + BitVec.ofNat 64 (224 * ei) + 40#64 by rw [BitVec.add_assoc]; rfl] at hL
  exact hL

private theorem ca_ideal_field_load_ext {st : PoolState} {f : BitVec 64} {es : List Nat}
    {k : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hk : k < es.length)
    (hm : (CaFieldFullAt st f (.mpoly es [] false 1 []) ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (f + 8#64) = some (BitVec.ofNat 64 es.length) ∧
      loadVal m i64 (f + 16#64) = some extPtr ∧
      loadVal m i64 (extPtr + BitVec.ofNat 64 (8 * k)) = some (BitVec.ofNat 64 (es[k]'hk)) := by
  obtain ⟨mF, _, rfl, hd, ⟨extPtr, _, _, _, _, _, _, hF⟩, _⟩ := sep_iff.mp hm
  have hsub := memSub_union_left hd
  have hld := loadVal_array64 (i := k) (by simpa using hk)
    (fperm% hF : (array64 extPtr (es.map (BitVec.ofNat 64)) ⋆ _) mF)
  rw [List.getElem_map] at hld
  exact ⟨extPtr, loadVal_of_memSub hsub (loadVal_cell64 (fperm% hF)),
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hF)), loadVal_of_memSub hsub hld⟩

private theorem ca_ideal_oom_retire {L : CaCtxLayout} {ctx f : BitVec 64} {st : PoolState}
    {ar arCur : ArenaState} {cs : CaCtxState} {es : List Nat} {dF dExtra : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (harCur : arCur.Wf)
    (hCons : ar.Conserves arCur dF (fun a => dF a ∨ dExtra a))
    (hm : (CaCtxCoreAt L ctx st arCur cs 1 0 ⋆
      WithDom (CaFieldFullAt st f (.mpoly es [] false 1 [])) dF ⋆ MemDom dExtra ⋆ R) m) :
    ∃ (arFin : ArenaState) (dF96 : BitVec 64 → Prop),
      arFin.Wf ∧ arCur.Extends arFin ∧ ar.Conserves arFin dF dF96 ∧
      (CaCtxCoreAt L ctx st arFin cs 1 0 ⋆ WithDom (region f 96) dF96 ⋆ R) m := by
  obtain ⟨mF, mRest, huF, hdF, ⟨⟨extPtr, idealPtr, hScale, idealCap, _, _, _, hF⟩, hdomF⟩, hRest⟩ :=
    sep_iff.mp (fperm% hm : (WithDom (CaFieldFullAt st f (.mpoly es [] false 1 [])) dF ⋆ _) m)
  obtain ⟨mQ, mRestF, huQ, hdQ, ⟨cPtrQ, hdQ0, hQemp⟩, hRestF⟩ := sep_iff.mp
    (fperm% hF : (FmpqPolyEmptySlot (f + 24#64) ⋆ _) mF)
  -- Convert the 12 header cell64s of f into region f 96
  have hFflat : ((cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
      cell64 (f + 16#64) extPtr ⋆ cell64 (f + 24#64) cPtrQ ⋆ cell64 (f + 32#64) hdQ0 ⋆
      cell64 (f + 40#64) 0#64 ⋆ cell64 (f + 48#64) 0#64 ⋆ cell64 (f + 56#64) idealPtr ⋆
      cell64 (f + 64#64) 0#64 ⋆ cell64 (f + 72#64) (BitVec.ofNat 64 idealCap) ⋆
      cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) ⋆
      (array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
       region (idealPtr + BitVec.ofNat 64 (40 * 0)) (40 * (idealCap - 0)))) mF := by
    have h0' := sep_iff.mpr ⟨mQ, mRestF, huQ, hdQ, hQemp, hRestF⟩
    rw [show f + 24#64 + 8#64 = f + 32#64 by rw [BitVec.add_assoc]; rfl,
        show f + 24#64 + 16#64 = f + 40#64 by rw [BitVec.add_assoc]; rfl,
        show f + 24#64 + 24#64 = f + 48#64 by rw [BitVec.add_assoc]; rfl] at h0'
    simp only [FmpzMpolyArrayAt, List.length_nil] at h0'
    fperm h0'
  obtain ⟨mHdr, mSub, huHS, hdHS, hHdr, hSub⟩ := sep_iff.mp hFflat
  have hReg96 : region f 96 mHdr := by
    have ha : array64 f [2#64, BitVec.ofNat 64 es.length, extPtr, cPtrQ, hdQ0, 0#64, 0#64,
        idealPtr, 0#64, BitVec.ofNat 64 idealCap, 0#64, hScale] mHdr := by
      simp only [array64]
      rw [show f + 8 + 8 = f + 16#64 by rw [BitVec.add_assoc]; rfl,
          show f + 16#64 + 8 = f + 24#64 by rw [BitVec.add_assoc]; rfl,
          show f + 24#64 + 8 = f + 32#64 by rw [BitVec.add_assoc]; rfl,
          show f + 32#64 + 8 = f + 40#64 by rw [BitVec.add_assoc]; rfl,
          show f + 40#64 + 8 = f + 48#64 by rw [BitVec.add_assoc]; rfl,
          show f + 48#64 + 8 = f + 56#64 by rw [BitVec.add_assoc]; rfl,
          show f + 56#64 + 8 = f + 64#64 by rw [BitVec.add_assoc]; rfl,
          show f + 64#64 + 8 = f + 72#64 by rw [BitVec.add_assoc]; rfl,
          show f + 72#64 + 8 = f + 80#64 by rw [BitVec.add_assoc]; rfl,
          show f + 80#64 + 8 = f + 88#64 by rw [BitVec.add_assoc]; rfl]
      fperm hHdr
    exact array64_to_region (by simp) ha
  let dF96 : BitVec 64 → Prop := fun a => a ∈ mHdr
  let dSub : BitVec 64 → Prop := fun a => a ∈ mSub
  have hdSplit : ∀ a, dF a ↔ dF96 a ∨ dSub a := fun a => by
    rw [← hdomF a, ← huHS, union_eq, mem_union_iff]
  have hWith : (WithDom (region f 96) dF96 ⋆ MemDom dSub ⋆
      CaCtxCoreAt L ctx st arCur cs 1 0 ⋆ MemDom dExtra ⋆ R) m := by
    have hWF96 : WithDom (region f 96) dF96 mHdr := ⟨hReg96, fun _ => Iff.rfl⟩
    have hSubM : MemDom dSub mSub := fun _ => Iff.rfl
    have hF' : (WithDom (region f 96) dF96 ⋆ MemDom dSub) mF :=
      sep_iff.mpr ⟨mHdr, mSub, huHS, hdHS, hWF96, hSubM⟩
    have h1 := sep_iff.mpr ⟨mF, mRest, huF, hdF, hF', hRest⟩
    fperm h1
  obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m)
    (fperm% hWith : (CaCtxCoreAt L ctx st arCur cs 1 0 ⋆ _) m)
  have hAbs1 := arena_absorb_memDom (fperm% hSpA :
    (FlintArenaAt L.arenaPtr arCur ⋆ MemDom dSub ⋆ _) m)
  have hAbs2 := arena_absorb_memDom (fperm% hAbs1 :
    (FlintArenaAt L.arenaPtr (arCur.retire dSub) ⋆ MemDom dExtra ⋆ _) m)
  let arFin := (arCur.retire dSub).retire dExtra
  have hCFin := hReA arFin (WithDom (region f 96) dF96 ⋆ R) m (fperm% hAbs2)
  refine ⟨arFin, dF96, ArenaState.Wf.retire (ArenaState.Wf.retire harCur),
    ArenaState.Extends.trans (ArenaState.Extends.retire arCur dSub)
      (ArenaState.Extends.retire _ dExtra), fun a => ?_, fperm% hCFin⟩
  have hc := hCons a; have hs := hdSplit a
  have hr : ar.Delta arFin a ↔ ar.Delta arCur a := Iff.rfl
  dsimp only [arFin, ArenaState.retire] at hr ⊢; rw [hr]
  exact ⟨fun h => hc.mp (h.elim (fun h96 => Or.inl (Or.inl (hs.mpr (Or.inl h96))))
      (fun h1 => h1.elim (fun h2 => h2.elim Or.inr
        (fun hd => Or.inl (Or.inl (hs.mpr (Or.inr hd))))) (fun he => Or.inl (Or.inr he)))),
    fun h => (hc.mpr h).elim (fun h1 => h1.elim
      (fun hf => (hs.mp hf).elim Or.inl (fun hd => Or.inr (Or.inl (Or.inr hd))))
      (fun he => Or.inr (Or.inr he))) (fun hr' => Or.inr (Or.inl (Or.inl hr')))⟩

private theorem ca_ideal_gens_split {st : PoolState} {gens : BitVec 64} {ideal : List FmpzMpoly}
    {nv : Nat} {dG : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : ideal.length < nv) (hnv : nv < 2 ^ 24)
    (hm : (WithDom (FmpzMpolyArrayAt st gens ideal ⋆
      region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (nv - ideal.length))) dG ⋆ R) m) :
    ∃ dArr dSlot dTail : BitVec 64 → Prop,
      (∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a) ∧
      (WithDom (FmpzMpolyArrayAt st gens ideal) dArr ⋆
       WithDom (region (gens + BitVec.ofNat 64 (40 * ideal.length)) 40) dSlot ⋆
       WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
         (40 * (nv - (ideal.length + 1)))) dTail ⋆ R) m := by
  have hsum := ib_40_split hlt
  have haddr := ib_40_addr gens hlt hnv
  obtain ⟨dArr, dRem, hd1, h1⟩ := withDom_sep_elim_frame hm
  have h2 := withDom_mono_pred
    (P := region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (nv - ideal.length)))
    (P' := region (gens + BitVec.ofNat 64 (40 * ideal.length)) 40 ⋆
      region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1))) (40 * (nv - (ideal.length + 1))))
    (fun _ h => by
      rw [hsum, region_split (hsum ▸ ib_lt24_mul40_le (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnv)),
        haddr] at h; exact h)
    (fperm% h1 : (WithDom _ dRem ⋆ _) m)
  obtain ⟨dSlot, dTail, hd2, h3⟩ := withDom_sep_elim_frame h2
  exact ⟨dArr, dSlot, dTail, fun a => by rw [hd1 a, hd2 a], fperm% h3⟩

private theorem ca_ideal_gens_append {st : PoolState} {gens : BitVec 64} {ideal : List FmpzMpoly}
    {gNew : FmpzMpoly} {nv : Nat} {dArr dSlot dTail : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (WithDom (FmpzMpolyArrayAt st gens ideal) dArr ⋆
      WithDom (FmpzMpolyAt st (gens + BitVec.ofNat 64 (40 * ideal.length)) gNew) dSlot ⋆
      WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
        (40 * (nv - (ideal.length + 1)))) dTail ⋆ R) m) :
    (WithDom (FmpzMpolyArrayAt st gens (ideal ++ [gNew]) ⋆
      region (gens + BitVec.ofNat 64 (40 * (ideal ++ [gNew]).length))
        (40 * (nv - (ideal ++ [gNew]).length))) (fun a => dArr a ∨ dSlot a ∨ dTail a) ⋆ R) m := by
  obtain ⟨m1, mR, hu1, hd1, h1, hR⟩ := sep_iff.mp
    (fperm% hm : ((WithDom (FmpzMpolyArrayAt st gens ideal) dArr ⋆
        (WithDom (FmpzMpolyAt st (gens + BitVec.ofNat 64 (40 * ideal.length)) gNew) dSlot ⋆
         WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
           (40 * (nv - (ideal.length + 1)))) dTail)) ⋆ R) m)
  obtain ⟨mA, mST, huA, hdA, hA, hST⟩ := sep_iff.mp h1
  have hWST := withDom_sep_intro hST
  have hWAll := withDom_sep_intro (sep_iff.mpr ⟨mA, mST, huA, hdA, hA, hWST⟩)
  have hPack : WithDom (FmpzMpolyArrayAt st gens (ideal ++ [gNew]) ⋆
      region (gens + BitVec.ofNat 64 (40 * (ideal ++ [gNew]).length))
        (40 * (nv - (ideal ++ [gNew]).length))) (fun a => dArr a ∨ dSlot a ∨ dTail a) m1 := by
    refine ⟨?_, hWAll.2⟩
    simp only [List.length_append, List.length_singleton]
    have hW1 := hWAll.1
    have hAp := sep_mono (P' := FmpzMpolyArrayAt st gens (ideal ++ [gNew]))
      (fun m0 hx => fmpzMpolyArrayAt_append.mpr (by
        have h' : (FmpzMpolyArrayAt st gens ideal ⋆
            FmpzMpolyArrayAt st (gens + BitVec.ofNat 64 (40 * ideal.length)) [gNew]) m0 := by
          simp only [FmpzMpolyArrayAt]; fperm hx
        exact h'))
      (fperm% hW1 : ((FmpzMpolyArrayAt st gens ideal ⋆
          FmpzMpolyAt st (gens + BitVec.ofNat 64 (40 * ideal.length)) gNew) ⋆ _) m1)
    fperm hAp
  exact sep_iff.mpr ⟨m1, mR, hu1, hd1, hPack, hR⟩

private theorem ca_ideal_gens_reject {L : CaCtxLayout} {ctx gens : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {ideal : List FmpzMpoly} {subP : FmpzMpoly} {nv : Nat}
    {dArr dSlot' dTail : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (_har : ar.Wf) (hlt : ideal.length < nv) (hnv : nv < 2 ^ 24)
    (hm : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ WithDom (FmpzMpolyArrayAt st gens ideal) dArr ⋆
      WithDom (FmpzMpolyAt st (gens + BitVec.ofNat 64 (40 * ideal.length)) subP) dSlot' ⋆
      WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
        (40 * (nv - (ideal.length + 1)))) dTail ⋆ R) m) :
    ∃ (dSubBuf dG' : BitVec 64 → Prop),
      (∀ a, dArr a ∨ dSlot' a ∨ dTail a ↔ dG' a ∨ dSubBuf a) ∧
      (CaCtxCoreAt L ctx st (ar.retire dSubBuf) cs 1 0 ⋆
        WithDom (FmpzMpolyArrayAt st gens ideal ⋆
          region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (nv - ideal.length))) dG' ⋆
        R) m := by
  let gPtr := gens + BitVec.ofNat 64 (40 * ideal.length)
  obtain ⟨mS, mRest, huS, hdS, ⟨⟨cPtr, ePtr, hs, cTail, eTail, _, _, _, _, _, _, hAt⟩, hdomS⟩,
    hRest⟩ := sep_iff.mp (fperm% hm : (WithDom (FmpzMpolyAt st gPtr subP) dSlot' ⋆ _) m)
  obtain ⟨mH, mBuf, huHB, hdHB, hH, hBuf⟩ := sep_iff.mp
    (fperm% hAt : ((cell64 gPtr cPtr ⋆ cell64 (gPtr + 8#64) ePtr ⋆
        cell64 (gPtr + 16#64) (BitVec.ofNat 64 subP.terms.length) ⋆
        cell64 (gPtr + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
        cell64 (gPtr + 32#64) (BitVec.ofNat 64 subP.nvars)) ⋆
       (array64 cPtr (hs ++ cTail) ⋆
        array (t := i32) ePtr (mpolyEncodeExps subP.terms ++ eTail))) mS)
  have hReg40 : region gPtr 40 mH := ib_cells5_region40 (fperm% hH)
  let dH40 : BitVec 64 → Prop := fun a => a ∈ mH
  let dBuf : BitVec 64 → Prop := fun a => a ∈ mBuf
  have hdSp : ∀ a, dSlot' a ↔ dH40 a ∨ dBuf a := fun a => by
    rw [← hdomS a, ← huHB, union_eq, mem_union_iff]
  have hWith : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ MemDom dBuf ⋆
      WithDom (FmpzMpolyArrayAt st gens ideal) dArr ⋆ WithDom (region gPtr 40) dH40 ⋆
      WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
        (40 * (nv - (ideal.length + 1)))) dTail ⋆ R) m := by
    have hWH40 : WithDom (region gPtr 40) dH40 mH := ⟨hReg40, fun _ => Iff.rfl⟩
    have hBufM : MemDom dBuf mBuf := fun _ => Iff.rfl
    have hS' : (WithDom (region gPtr 40) dH40 ⋆ MemDom dBuf) mS :=
      sep_iff.mpr ⟨mH, mBuf, huHB, hdHB, hWH40, hBufM⟩
    have h1 := sep_iff.mpr ⟨mS, mRest, huS, hdS, hS', hRest⟩
    fperm h1
  obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m)
    (fperm% hWith : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m)
  have hAbs := arena_absorb_memDom (fperm% hSpA : (FlintArenaAt L.arenaPtr ar ⋆ MemDom dBuf ⋆ _) m)
  have hCRet := hReA (ar.retire dBuf) _ m (fperm% hAbs)
  -- Merge region gPtr 40 + tail back into region gPtr (40 * (nv - ideal.length))
  obtain ⟨mG, mOut, huG, hdG, hG, hOut⟩ := sep_iff.mp
    (fperm% hCRet : ((WithDom (FmpzMpolyArrayAt st gens ideal) dArr ⋆
        (WithDom (region gPtr 40) dH40 ⋆
         WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
           (40 * (nv - (ideal.length + 1)))) dTail)) ⋆ _) m)
  obtain ⟨mA, mHT, huA, hdA, hA, hHT⟩ := sep_iff.mp hG
  have hWAll := withDom_sep_intro (sep_iff.mpr ⟨mA, mHT, huA, hdA, hA, withDom_sep_intro hHT⟩)
  have hsum := (ib_40_split hlt).symm
  have haddr : gPtr + BitVec.ofNat 64 40 = gens + BitVec.ofNat 64 (40 * (ideal.length + 1)) :=
    ib_40_addr gens hlt hnv
  have hMrg : WithDom (FmpzMpolyArrayAt st gens ideal ⋆ region gPtr (40 * (nv - ideal.length)))
      (fun a => dArr a ∨ dH40 a ∨ dTail a) mG := by
    refine ⟨?_, hWAll.2⟩
    have hW1 := hWAll.1
    rw [← hsum,
      region_split (hsum.symm ▸ ib_lt24_mul40_le (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnv)), haddr]
    fperm hW1
  refine ⟨dBuf, fun a => dArr a ∨ dH40 a ∨ dTail a, fun a => by
    rw [hdSp a]; exact ⟨fun h => h.elim (fun h1 => Or.inl (Or.inl h1))
        (fun h1 => h1.elim (fun h2 => h2.elim (fun hh => Or.inl (Or.inr (Or.inl hh))) Or.inr)
          (fun ht => Or.inl (Or.inr (Or.inr ht)))),
      fun h => h.elim (fun h1 => h1.elim Or.inl
          (fun h2 => h2.elim (fun hh => Or.inr (Or.inl (Or.inl hh)))
            (fun ht => Or.inr (Or.inr ht))))
        (fun hb => Or.inr (Or.inl (Or.inr hb)))⟩, ?_⟩
  have hFin := sep_iff.mpr ⟨mG, mOut, huG, hdG, hMrg, hOut⟩
  fperm hFin

private theorem ca_ideal_finish_field {L : CaCtxLayout} {ctx f gens : BitVec 64} {stL : PoolState}
    {ar arL : ArenaState} {cs : CaCtxState} {es : List Nat} {ideal : List FmpzMpoly}
    {dF dG : BitVec 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    (harL : arL.Wf) (hes24 : es.length < 2 ^ 24) (hLenLe : ideal.length ≤ es.length)
    (hCons : ar.Conserves arL dF (fun a => dF a ∨ dG a))
    (hml : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (es.length - ideal.length))) dG ⋆
      R) ml) :
    let m1 := storeMem ml i64 (f + 56#64) gens
    let m2 := storeMem m1 i64 (f + 64#64) (BitVec.ofNat 64 ideal.length)
    let m3 := storeMem m2 i64 (f + 72#64) (BitVec.ofNat 64 es.length)
    storeOk ml i64 (f + 56#64) ∧ storeOk m1 i64 (f + 64#64) ∧ storeOk m2 i64 (f + 72#64) ∧
    ∃ (arFin : ArenaState) (dF' : BitVec 64 → Prop),
      arFin.Wf ∧ arL.Extends arFin ∧ ar.Conserves arFin dF dF' ∧
      (CaCtxCoreAt L ctx stL arFin cs 1 0 ⋆
        WithDom (CaFieldFullAt stL f (.mpoly es ideal false 1 [])) dF' ⋆ R) m3 := by
  dsimp only
  obtain ⟨mF, mRest, huF, hdF, ⟨⟨extPtr, idealPtr0, hScale, idealCap0, _, _, hScDen, hF⟩, hdomF⟩,
    hRest⟩ := sep_iff.mp (fperm% hml :
      (WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆ _) ml)
  simp only [FmpzMpolyArrayAt, List.length_nil] at hF
  obtain ⟨mBase, mOldId, huBO, hdBO, hBase, hOldId⟩ := sep_iff.mp
    (fperm% hF : ((cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
        FmpqPolyEmptySlot (f + 24#64) ⋆ cell64 (f + 56#64) idealPtr0 ⋆
        cell64 (f + 64#64) 0#64 ⋆ cell64 (f + 72#64) (BitVec.ofNat 64 idealCap0) ⋆
        cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) ⋆
       region (idealPtr0 + BitVec.ofNat 64 (40 * 0)) (40 * (idealCap0 - 0))) mF)
  let dBase : BitVec 64 → Prop := fun a => a ∈ mBase
  let dOldId : BitVec 64 → Prop := fun a => a ∈ mOldId
  have hdFSp : ∀ a, dF a ↔ dBase a ∨ dOldId a := fun a => by
    rw [← hdomF a, ← huBO, union_eq, mem_union_iff]
  -- Store f->ideal, f->ideal_len, f->ideal_cap inside mBase while pinning mRest and mOldId!
  have hSplit : (cell64 (f + 56#64) idealPtr0 ⋆ cell64 (f + 64#64) 0#64 ⋆
      cell64 (f + 72#64) (BitVec.ofNat 64 idealCap0) ⋆
      (cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
       cell64 (f + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
       FmpqPolyEmptySlot (f + 24#64) ⋆ cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) ⋆
      MemDom dOldId ⋆ Eq mRest) ml := by
    have hOldM : MemDom dOldId mOldId := fun _ => Iff.rfl
    have hBO : ((cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
        FmpqPolyEmptySlot (f + 24#64) ⋆ cell64 (f + 56#64) idealPtr0 ⋆
        cell64 (f + 64#64) 0#64 ⋆ cell64 (f + 72#64) (BitVec.ofNat 64 idealCap0) ⋆
        cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) ⋆ MemDom dOldId) mF :=
      sep_iff.mpr ⟨mBase, mOldId, huBO, hdBO, hBase, hOldM⟩
    have h0 := sep_iff.mpr ⟨mF, mRest, huF, hdF, hBO, (rfl : Eq mRest mRest)⟩
    fperm h0
  -- Do the 3 stores inside mBase using cell64_store_memDom
  obtain ⟨ok56, s56⟩ := store_cell64 gens
    (fperm% hSplit : (cell64 (f + 56#64) idealPtr0 ⋆ _) ml)
  obtain ⟨ok64, s64⟩ := store_cell64 (BitVec.ofNat 64 ideal.length)
    (fperm% s56 : (cell64 (f + 64#64) 0#64 ⋆ _) (storeMem ml i64 (f + 56#64) gens))
  obtain ⟨ok72, s72⟩ := store_cell64 (BitVec.ofNat 64 es.length)
    (fperm% s64 : (cell64 (f + 72#64) (BitVec.ofNat 64 idealCap0) ⋆ _)
      (storeMem (storeMem ml i64 (f + 56#64) gens) i64 (f + 64#64) (BitVec.ofNat 64 ideal.length)))
  let m3 := storeMem (storeMem (storeMem ml i64 (f + 56#64) gens) i64 (f + 64#64)
    (BitVec.ofNat 64 ideal.length)) i64 (f + 72#64) (BitVec.ofNat 64 es.length)
  -- Track exact domain of mBase' (same domain as mBase since only 3 cell64s inside mBase changed!)
  have hBaseDom : ∀ (p0 w0 v0 : BitVec 64) (Q0 : Mem 64 → Prop) (m0 : Mem 64),
      (cell64 p0 w0 ⋆ Q0) m0 →
      (∀ a, a ∈ storeMem m0 i64 p0 v0 ↔ a ∈ m0) := by
    intro p0 w0 v0 Q0 m0 hm0 a
    obtain ⟨mC, mQ, rfl, hd, hC, _⟩ := sep_iff.mp hm0
    have hok := (store_cell64 v0 hm0).1
    have hreg : region p0 8 mC := cell64_to_region hC
    have hdomC : ∀ x, x ∈ mC ↔ inRange p0 8 x := region_to_memDom (by decide) hreg
    -- Every byte written by storeMem m i64 p0 v0 is in inRange p0 8 ⊆ mC ⊆ mC ∪ mQ!
    have hwr : ∀ x, x ∈ storeMem (mC.union mQ) i64 p0 v0 ↔ x ∈ mC.union mQ := by
      intro x
      obtain ⟨_, hs⟩ := store_cell64 v0 (sep_iff.mpr ⟨mC, mQ, rfl, hd, hC, (rfl : mQ = mQ)⟩)
      obtain ⟨mC', mQ', hu', _, hC', rfl⟩ := sep_iff.mp hs
      rw [← hu', union_eq, mem_union_iff, union_eq, mem_union_iff]
      have hdomC' : ∀ y, y ∈ mC' ↔ inRange p0 8 y :=
        region_to_memDom (by decide) (cell64_to_region hC')
      rw [hdomC' x, hdomC x]
    exact hwr a
  obtain ⟨mB3, mRest3, hu3, hd3, hB3, hRest3⟩ := sep_iff.mp
    (by dsimp only [m3]; fperm s72 :
      ((cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
        FmpqPolyEmptySlot (f + 24#64) ⋆ cell64 (f + 56#64) gens ⋆
        cell64 (f + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
        cell64 (f + 72#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) ⋆ (MemDom dOldId ⋆ Eq mRest)) m3)
  have hDomB3 : MemDom dBase mB3 := by
    -- m3 = mB3 ∪ mRest3, ml = mBase ∪ (mOldId ∪ mRest), and m3 has the same keys as ml.
    have hKeysEq : ∀ a, a ∈ m3 ↔ a ∈ ml := by
      have h1 := hBaseDom (f + 56#64) idealPtr0 gens _ ml (fperm% hSplit)
      have h2 := hBaseDom (f + 64#64) 0#64 (BitVec.ofNat 64 ideal.length) _
        (storeMem ml i64 (f + 56#64) gens) (fperm% s56)
      have h3 := hBaseDom (f + 72#64) (BitVec.ofNat 64 idealCap0) (BitVec.ofNat 64 es.length) _
        (storeMem (storeMem ml i64 (f + 56#64) gens) i64 (f + 64#64)
          (BitVec.ofNat 64 ideal.length)) (fperm% s64)
      intro a; exact (h3 a).trans ((h2 a).trans (h1 a))
    obtain ⟨mO3, mR3, huO3, hdO3, hO3, rfl⟩ := sep_iff.mp hRest3
    intro a
    have hOeq : ∀ x, x ∈ mO3 ↔ x ∈ mOldId := fun x => hO3 x
    have hMemMl : a ∈ ml ↔ a ∈ mBase ∨ a ∈ mOldId ∨ a ∈ mRest := by
      rw [← huF, ← huBO, union_eq, mem_union_iff, union_eq, mem_union_iff]; exact or_assoc
    have hMemM3 : a ∈ m3 ↔ a ∈ mB3 ∨ a ∈ mOldId ∨ a ∈ mRest := by
      rw [← hu3, ← huO3, union_eq, mem_union_iff, union_eq, mem_union_iff, hOeq a]
    have hDisjL : a ∈ mBase → ¬(a ∈ mOldId ∨ a ∈ mRest) := by
      intro hb hor; rcases hor with ho | hr
      · exact (eq_empty_iff_forall_not_mem.mp hdBO a)
          (by rw [inter_eq, mem_inter_iff]; exact ⟨hb, ho⟩)
      · exact (eq_empty_iff_forall_not_mem.mp hdF a) (by
          rw [inter_eq, mem_inter_iff]; refine ⟨?_, hr⟩
          rw [← huBO, union_eq, mem_union_iff]; exact Or.inl hb)
    have hDisj3 : a ∈ mB3 → ¬(a ∈ mOldId ∨ a ∈ mRest) := by
      intro hb hor; apply (eq_empty_iff_forall_not_mem.mp hd3 a)
      rw [inter_eq, mem_inter_iff]; refine ⟨hb, ?_⟩
      rw [← huO3, union_eq, mem_union_iff, hOeq a]; exact hor
    have hka := hKeysEq a; dsimp only [dBase]
    exact ⟨fun h => (hMemMl.mp (hka.mp (hMemM3.mpr (Or.inl h)))).resolve_right (hDisj3 h),
      fun h => (hMemM3.mp (hka.mpr (hMemMl.mpr (Or.inl h)))).resolve_right (hDisjL h)⟩
  -- Reconstruct m3 with WithDom (mB3) dBase ⋆ MemDom dOldId ⋆ (mRest unpacked)
  have hRe3 : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆ MemDom dOldId ⋆
      WithDom (cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
        FmpqPolyEmptySlot (f + 24#64) ⋆ cell64 (f + 56#64) gens ⋆
        cell64 (f + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
        cell64 (f + 72#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) dBase ⋆
      WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (es.length - ideal.length))) dG ⋆
      R) m3 := by
    have hWB3 : WithDom (cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
        FmpqPolyEmptySlot (f + 24#64) ⋆ cell64 (f + 56#64) gens ⋆
        cell64 (f + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
        cell64 (f + 72#64) (BitVec.ofNat 64 es.length) ⋆
        cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) dBase mB3 := ⟨hB3, hDomB3⟩
    have h0 := sep_iff.mpr ⟨mB3, mRest3, hu3, hd3, hWB3, hRest3⟩
    have h1 := sep_mono (P' := CaCtxCoreAt L ctx stL arL cs 1 0 ⋆
        WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
          region (gens + BitVec.ofNat 64 (40 * ideal.length))
            (40 * (es.length - ideal.length))) dG ⋆ R)
      (fun _ h => by subst h; fperm hRest)
      (fperm% h0 : (Eq mRest ⋆ _) m3)
    fperm h1
  obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m3)
    (fperm% hRe3 : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆ _) m3)
  have hAbs := arena_absorb_memDom (fperm% hSpA :
    (FlintArenaAt L.arenaPtr arL ⋆ MemDom dOldId ⋆ _) m3)
  have hCF := hReA (arL.retire dOldId) _ m3 (fperm% hAbs)
  obtain ⟨mFull, mOut, huFull, hdFull, hFull, hOut⟩ := sep_iff.mp
    (fperm% hCF : ((WithDom (cell64 f 2#64 ⋆ cell64 (f + 8#64) (BitVec.ofNat 64 es.length) ⋆
          cell64 (f + 16#64) extPtr ⋆ array64 extPtr (es.map (BitVec.ofNat 64)) ⋆
          FmpqPolyEmptySlot (f + 24#64) ⋆ cell64 (f + 56#64) gens ⋆
          cell64 (f + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
          cell64 (f + 72#64) (BitVec.ofNat 64 es.length) ⋆
          cell64 (f + 80#64) 0#64 ⋆ cell64 (f + 88#64) hScale) dBase ⋆
        WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
          region (gens + BitVec.ofNat 64 (40 * ideal.length))
            (40 * (es.length - ideal.length))) dG) ⋆
       _) m3)
  have hWFull := withDom_sep_intro hFull
  have hWF1 := hWFull.1
  have hFieldFull : WithDom (CaFieldFullAt stL f (.mpoly es ideal false 1 []))
      (fun a => dBase a ∨ dG a) mFull :=
    ⟨⟨extPtr, gens, hScale, es.length, hLenLe, Nat.lt_trans hes24 (by decide), hScDen, fperm% hWF1⟩,
     hWFull.2⟩
  refine ⟨ok56, ok64, ok72, arL.retire dOldId, fun a => dBase a ∨ dG a,
    ArenaState.Wf.retire harL, ArenaState.Extends.retire arL dOldId, fun a => ?_, ?_⟩
  · have hc := hCons a; have hs := hdFSp a
    have hr : ar.Delta (arL.retire dOldId) a ↔ ar.Delta arL a := Iff.rfl
    dsimp only [ArenaState.retire] at hr ⊢; rw [hr]
    exact ⟨fun h => hc.mp (h.elim (fun h1 => h1.elim
        (fun hb => Or.inl (Or.inl (hs.mpr (Or.inl hb)))) (fun hg => Or.inl (Or.inr hg)))
        (fun h1 => h1.elim Or.inr (fun ho => Or.inl (Or.inl (hs.mpr (Or.inr ho)))))),
      fun h => (hc.mpr h).elim (fun h1 => h1.elim
        (fun hf => (hs.mp hf).elim (fun hb => Or.inl (Or.inl hb)) (fun ho => Or.inr (Or.inr ho)))
        (fun hg => Or.inl (Or.inr hg))) (fun hr' => Or.inr (Or.inl hr'))⟩
  · have hFinal := sep_iff.mpr ⟨mFull, mOut, huFull, hdFull, hFieldFull, hOut⟩
    dsimp only [m3] at hFinal; fperm hFinal

private theorem ca_store5_ib {p w0 w1 w2 w3 w4 v0 v1 v2 v3 v4 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
      cell64 (p + 32#64) w4 ⋆ F) m) :
    let m1 := storeMem m i64 p v0
    let m2 := storeMem m1 i64 (p + 8#64) v1
    let m3 := storeMem m2 i64 (p + 16#64) v2
    let m4 := storeMem m3 i64 (p + 24#64) v3
    let m5 := storeMem m4 i64 (p + 32#64) v4
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
     cell64 (p + 32#64) v4 ⋆ F) m5 := by
  dsimp only
  obtain ⟨ok0, s0⟩ := store_cell64 v0 (fperm% hm : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s1⟩ := store_cell64 v1 (fperm% s0 : (cell64 (p + 8#64) w1 ⋆ _)
    (storeMem m i64 p v0))
  obtain ⟨ok2, s2⟩ := store_cell64 v2 (fperm% s1 : (cell64 (p + 16#64) w2 ⋆ _)
    (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1))
  obtain ⟨ok3, s3⟩ := store_cell64 v3 (fperm% s2 : (cell64 (p + 24#64) w3 ⋆ _)
    (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2))
  obtain ⟨ok4, s4⟩ := store_cell64 v4 (fperm% s3 : (cell64 (p + 32#64) w4 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1)
      i64 (p + 16#64) v2) i64 (p + 24#64) v3))
  exact ⟨ok0, ok1, ok2, ok3, ok4, fperm% s4⟩

private theorem ca_ideal_region40_init {p : BitVec 64} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (region p 40) dP ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64, (∀ a, dP a ↔ inRange p 40 a) ∧
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, ⟨hReg, hdP⟩, hR⟩ := sep_iff.mp hm
  have hd2 := region_to_memDom (by decide) hReg
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 5 p (by decide) hReg
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩
  all_goals first | simp at hlen | skip
  simp only [array64] at harr
  have h5 : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) mP := by
    rw [show p + 8 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
        show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at harr
    fperm harr
  refine ⟨w0, w1, w2, w3, w4, fun a => (hdP a).symm.trans (hd2 a), ?_⟩
  have h0 := sep_iff.mpr ⟨mP, mR, rfl, hd, h5, hR⟩; fperm h0

private theorem ca_ideal_hdr_to_withDom_slot {p : BitVec 64} {nv : Nat} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hD : ∀ a, dP a ↔ inRange p 40 a)
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R) m) :
    (WithDom (FmpzMpolySlot p) dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (fperm% hm : ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) ⋆ R) m)
  have hReg : region p 40 mP := ib_cells5_region40 (fperm% hP)
  have hdom : MemDom dP mP := fun a => (region_to_memDom (by decide) hReg a).trans (hD a).symm
  have hSl : FmpzMpolySlot p mP :=
    ⟨0, 0#64, 0#64, BitVec.ofNat 64 nv, 0, [], [], Nat.le_refl 0, rfl, by decide, by simp,
      by simp only [array64_nil, array]; fperm hP⟩
  exact sep_iff.mpr ⟨mP, mR, rfl, hd, ⟨hSl, hdom⟩, hR⟩

private theorem ca_ideal_xsq_to_at {st : PoolState} {p cPtr ePtr : BitVec 64} {nv k alloc : Nat}
    {cs : List (BitVec 64)} {esV : List (BitVec 32)} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (_hk : k < nv) (hAl1 : 1 ≤ alloc) (hAl56 : alloc < 2 ^ 56)
    (hcsLen : cs.length = alloc) (hesLen : esV.length = alloc * nv)
    (hesFit : 4 * (alloc * nv) ≤ 2 ^ 64)
    (hcs0 : cs[0]'(Nat.lt_of_lt_of_le (by decide) (hcsLen ▸ hAl1)) = 3#64)
    (hRow : ∀ (j : Nat) (_ : j < nv) (h1 : j < esV.length),
      esV[j]'h1 = BitVec.ofNat 32 (if j = k then 2 else 0))
    (hD : ∀ a, dP a ↔ inRange p 40 a ∨ inRange cPtr (8 * alloc) a ∨
      inRange ePtr (4 * (alloc * nv)) a)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) 1#64 ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr esV ⋆ R) m) :
    (WithDom (FmpzMpolyAt st p ⟨nv, [⟨1, List.ofFn fun j : Fin nv => if j.1 = k then 2 else 0⟩]⟩)
      dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (fperm% hm : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) 1#64 ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr esV) ⋆ R) m)
  obtain ⟨mH, mCE, hu1, hd1, hH, hCE⟩ := sep_iff.mp
    (fperm% hP : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) 1#64 ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) ⋆
      (array64 cPtr cs ⋆ array (t := i32) ePtr esV)) mP)
  obtain ⟨mC, mE, hu2, hd2, hC, hE⟩ := sep_iff.mp hCE
  have hRegH : region p 40 mH := ib_cells5_region40 (fperm% hH)
  have hcs8 : 8 * cs.length ≤ 2 ^ 64 := ib_lt56_mul8 (hcsLen.symm ▸ hAl56)
  have hdom : MemDom dP mP := fun a => by
    rw [← hu1, ← hu2, union_eq, mem_union_iff, union_eq, mem_union_iff,
      region_to_memDom (by decide) hRegH a,
      region_to_memDom hcs8 (array64_to_region hcs8 hC) a,
      region_to_memDom (by rw [hesLen]; exact hesFit)
        (array_bits_to_region (b := 4) (by rw [hesLen]; exact hesFit) hE) a,
      hcsLen, hesLen, hD a]
  let expVal : List Nat := List.ofFn fun j : Fin nv => if j.1 = k then 2 else 0
  have hTake1 : cs.take 1 = [3#64] := by
    cases cs with
    | nil => exact absurd (hcsLen ▸ hAl1) (by decide)
    | cons x xs => simp at hcs0; subst hcs0; rfl
  have hTakeE : esV.take nv = expVal.map (BitVec.ofNat 32) := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_map, hesLen, show expVal.length = nv by simp [expVal],
        Nat.min_eq_left (by calc nv = 1 * nv := (Nat.one_mul _).symm
          _ ≤ alloc * nv := Nat.mul_le_mul_right _ hAl1)]
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_map]
      have hjLt : j < nv := by simp [expVal] at hj2; exact hj2
      have h1 := hRow j hjLt (Nat.lt_of_lt_of_le (List.length_take ▸ hj1) (Nat.min_le_right _ _))
      rw [h1]; simp [expVal]
  have hallocEq : 1 + (cs.drop 1).length = alloc := by
    rw [List.length_drop, hcsLen, Nat.add_comm, Nat.sub_add_cancel hAl1]
  have hAt : FmpzMpolyAt st p ⟨nv, [⟨1, expVal⟩]⟩ mP := by
    refine ⟨cPtr, ePtr, [3#64], cs.drop 1, esV.drop nv,
      ⟨fun t ht => by simp at ht; subst ht; exact ⟨Int.one_ne_zero, by simp [expVal]⟩, trivial⟩,
      fun t ht e he => by
        simp at ht; subst ht; simp only [expVal, List.mem_ofFn] at he
        obtain ⟨j, rfl⟩ := he; by_cases hjk : j.1 = k <;> simp [hjk],
      rfl, by simp only [List.length_singleton, hallocEq]; exact hAl56,
      by simp [hesLen, hcsLen, Nat.sub_mul], ⟨bigInt_denotes_one_ib st, trivial⟩, ?_⟩
    have hcsSp : [3#64] ++ cs.drop 1 = cs := by rw [← hTake1, List.take_append_drop]
    have hesSp : mpolyEncodeExps [⟨1, expVal⟩] ++ esV.drop nv = esV := by
      simp only [mpolyEncodeExps, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← hTakeE, List.take_append_drop]
    simp only [List.length_singleton, hallocEq, hcsSp, hesSp]; exact hP
  exact sep_iff.mpr ⟨mP, mR, rfl, hd, ⟨hAt, hdom⟩, hR⟩

private theorem ca_ideal_mpolyAt_load_head {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    ∃ (cPtr : BitVec 64) (hs : List (BitVec 64)),
      P.terms.length < 2 ^ 56 ∧ hs.length = P.terms.length ∧
      BigIntListDenotes st hs (P.terms.map fun t => t.coeff) ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) ∧
      (∀ (h0 : 0 < hs.length), loadVal m i64 cPtr = some (hs[0]'h0)) := by
  obtain ⟨mP, _, rfl, hd, ⟨cPtr, ePtr, hs, cTail, _, _, _, hhsLen, hAl56, _, hDen, hAt⟩, _⟩ :=
    sep_iff.mp hm
  have hsub := memSub_union_left hd
  refine ⟨cPtr, hs, Nat.lt_of_le_of_lt (hhsLen ▸ Nat.le_add_right _ _) hAl56, hhsLen, hDen,
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hAt)),
    loadVal_of_memSub hsub (loadVal_cell64 (fperm% hAt)), fun h0 => ?_⟩
  have hld := loadVal_array64 (i := 0)
    (by rw [List.length_append]; exact Nat.lt_of_lt_of_le h0 (Nat.le_add_right _ _))
    (fperm% hAt : (array64 cPtr (hs ++ cTail) ⋆ _) mP)
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_append_left h0] at hld
  exact loadVal_of_memSub hsub hld

private theorem ca_ideal_retire_two {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar ar0 : ArenaState} {cs : CaCtxState} {dF dG d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m : Mem 64} (har0 : ar0.Wf)
    (hCons : ar.Conserves ar0 dF (fun a => dF a ∨ dG a ∨ d1 a ∨ d2 a))
    (hm : (CaCtxCoreAt L ctx st ar0 cs 1 0 ⋆ MemDom d1 ⋆ MemDom d2 ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar0.Extends ar' ∧ ar.Conserves ar' dF (fun a => dF a ∨ dG a) ∧
      (CaCtxCoreAt L ctx st ar' cs 1 0 ⋆ R) m := by
  obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m)
    (fperm% hm : (CaCtxCoreAt L ctx st ar0 cs 1 0 ⋆ _) m)
  have h1 := arena_absorb_memDom (fperm% hSpA : (FlintArenaAt L.arenaPtr ar0 ⋆ MemDom d1 ⋆ _) m)
  have h2 := arena_absorb_memDom (fperm% h1 :
    (FlintArenaAt L.arenaPtr (ar0.retire d1) ⋆ MemDom d2 ⋆ _) m)
  let ar' := (ar0.retire d1).retire d2
  refine ⟨ar', ArenaState.Wf.retire (ArenaState.Wf.retire har0),
    ArenaState.Extends.trans (ArenaState.Extends.retire ar0 d1) (ArenaState.Extends.retire _ d2),
    fun a => ?_, hReA ar' R m (fperm% h2)⟩
  have hc := hCons a
  have hr : ar.Delta ar' a ↔ ar.Delta ar0 a := Iff.rfl
  dsimp only [ar', ArenaState.retire] at hr ⊢; rw [hr]
  exact ⟨fun h => hc.mp (h.elim (fun h1 => h1.elim (fun hf => Or.inl (Or.inl hf))
      (fun hg => Or.inl (Or.inr (Or.inl hg))))
      (fun h1 => h1.elim (fun h2 => h2.elim Or.inr
        (fun hd1 => Or.inl (Or.inr (Or.inr (Or.inl hd1)))))
        (fun hd2 => Or.inl (Or.inr (Or.inr (Or.inr hd2)))))),
    fun h => (hc.mpr h).elim (fun h1 => h1.elim (fun hf => Or.inl (Or.inl hf))
      (fun h2 => h2.elim (fun hg => Or.inl (Or.inr hg))
        (fun h3 => h3.elim (fun hd1 => Or.inr (Or.inl (Or.inr hd1)))
          (fun hd2 => Or.inr (Or.inr hd2)))))
      (fun hr' => Or.inr (Or.inl (Or.inl hr')))⟩

private theorem sep_cell64_drop {p v : BitVec 64} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ Q) m) : (cell64 p v ⋆ fun _ => True) m := by
  rw [sep_comm] at h ⊢
  exact sep_mono (P' := fun _ => True) (fun _ _ => trivial) h

private def CaIdealOk (cs : CaCtxState) (es : List Nat) (ideal : List FmpzMpoly) : Prop :=
  ∀ g ∈ ideal, g.nvars = es.length ∧ mpolyIsCanonical g ∧ mpolyExpsU32 g.terms ∧
    (∀ t, g.terms.head? = some t → t.coeff = 1) ∧
    evalMpolyC g ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env = (0, 0)

private def CaIdealStepPost (L : CaCtxLayout) (ctx f gens : BitVec 64) (st : PoolState)
    (ar : ArenaState) (cs : CaCtxState) (es : List Nat) (dF : BitVec 64 → Prop)
    (R : Mem 64 → Prop) (kNext : Nat) (glen' : BitVec 64) (m' : Mem 64) : Prop :=
  glen'.toNat ≤ kNext ∧
  ∃ (st' : PoolState) (ar' : ArenaState) (ideal' : List FmpzMpoly) (dG' : BitVec 64 → Prop),
    CaPolyStep st st' ar ar' ∧ ideal'.length = glen'.toNat ∧ CaIdealOk cs es ideal' ∧
    ar.Conserves ar' dF (fun a => dF a ∨ dG' a) ∧
    (CaCtxCoreAt L ctx st' ar' cs 1 0 ⋆
     WithDom (CaFieldFullAt st' f (.mpoly es [] false 1 [])) dF ⋆
     WithDom (FmpzMpolyArrayAt st' gens ideal' ⋆
       region (gens + BitVec.ofNat 64 (40 * ideal'.length))
         (40 * (es.length - ideal'.length))) dG' ⋆ R) m'

private theorem ca_ideal_slot_ne_xsq {st : PoolState} {gPtr xsq : BitVec 64} {P : FmpzMpoly}
    {dS dX : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlot gPtr) dS ⋆ WithDom (FmpzMpolyAt st xsq P) dX ⋆ R) m) :
    gPtr ≠ xsq := by
  have h1 := withDom_elim (fperm% hm : (WithDom (FmpzMpolySlot gPtr) dS ⋆ _) m)
  have h2 := withDom_elim (fperm% h1 : (WithDom (FmpzMpolyAt st xsq P) dX ⋆ _) m)
  obtain ⟨mS, mRest, hu1, hd1, ⟨_, c1, _, _, _, _, _, _, _, _, _, hS⟩, hRest⟩ := sep_iff.mp
    (fperm% h2 : (FmpzMpolySlot gPtr ⋆ _) m)
  obtain ⟨mX, mR, hu2, hd2, ⟨c2, _, _, _, _, _, _, _, _, _, _, hX⟩, hR⟩ := sep_iff.mp
    (fperm% hRest : (FmpzMpolyAt st xsq P ⋆ _) mRest)
  have hS' := sep_cell64_drop (fperm% hS : (cell64 gPtr c1 ⋆ _) mS)
  have hX' := sep_cell64_drop (fperm% hX : (cell64 xsq c2 ⋆ _) mX)
  have hmAll := sep_iff.mpr ⟨mS, mRest, hu1, hd1, hS', sep_iff.mpr ⟨mX, mR, hu2, hd2, hX', hR⟩⟩
  exact cell64_sep_ne (fperm% hmAll : (cell64 gPtr c1 ⋆ cell64 xsq c2 ⋆ _) m)

private theorem ca_ideal_al40 :
    (((if (40 : BitVec 64).toNat = 0 then 8 else (40 : BitVec 64).toNat) + 7) / 8) * 8 = 40 := by
  decide

private theorem ca_withDom_reg40_to_memDom {P : Mem 64 → Prop} {d1 : BitVec 64 → Prop}
    {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P d1 ⋆ region p 40 ⋆ R) m) :
    (MemDom (fun a => d1 a ∨ inRange p 40 a) ⋆ R) m := by
  obtain ⟨m12, mR, hu, hd, h12, hR⟩ := sep_iff.mp (fperm% hm : ((WithDom P d1 ⋆ region p 40) ⋆ R) m)
  obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp h12
  have hM : MemDom (fun a => d1 a ∨ inRange p 40 a) (m1.union m2) := fun a => by
    rw [union_eq, mem_union_iff, h1.2 a, region_to_memDom (by decide) h2 a]
  exact sep_iff.mpr ⟨m1.union m2, mR, hu, hd, hM, hR⟩

private theorem ca_withDom3_to_memDom {P1 P2 P3 : Mem 64 → Prop} {d1 d2 d3 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ R) m) :
    (MemDom (fun a => d1 a ∨ d2 a ∨ d3 a) ⋆ R) m := by
  obtain ⟨m123, mR, hu, hd, h123, hR⟩ := sep_iff.mp
    (fperm% hm : ((WithDom P1 d1 ⋆ (WithDom P2 d2 ⋆ WithDom P3 d3)) ⋆ R) m)
  obtain ⟨m1, m23, rfl, _, h1, h23⟩ := sep_iff.mp h123
  obtain ⟨m2, m3, rfl, _, h2, h3⟩ := sep_iff.mp h23
  have hM : MemDom (fun a => d1 a ∨ d2 a ∨ d3 a) (m1.union (m2.union m3)) := fun a => by
    rw [union_eq, mem_union_iff, union_eq, mem_union_iff, h1.2 a, h2.2 a, h3.2 a]
  exact sep_iff.mpr ⟨m1.union (m2.union m3), mR, hu, hd, hM, hR⟩

private theorem ca_withDom5_to_memDom {P1 P2 P3 P4 P5 : Mem 64 → Prop}
    {d1 d2 d3 d4 d5 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ WithDom P5 d5 ⋆ R) m) :
    (MemDom (fun a => d1 a ∨ d2 a ∨ d3 a ∨ d4 a ∨ d5 a) ⋆ R) m := by
  obtain ⟨mA, mR, hu, hd, hA, hR⟩ := sep_iff.mp (fperm% hm :
      ((WithDom P1 d1 ⋆ (WithDom P2 d2 ⋆ (WithDom P3 d3 ⋆ (WithDom P4 d4 ⋆ WithDom P5 d5)))) ⋆
       R) m)
  obtain ⟨m1, m2345, rfl, _, h1, h2345⟩ := sep_iff.mp hA
  obtain ⟨m2, m345, rfl, _, h2, h345⟩ := sep_iff.mp h2345
  obtain ⟨m3, m45, rfl, _, h3, h45⟩ := sep_iff.mp h345
  obtain ⟨m4, m5, rfl, _, h4, h5⟩ := sep_iff.mp h45
  have hM : MemDom (fun a => d1 a ∨ d2 a ∨ d3 a ∨ d4 a ∨ d5 a)
      (m1.union (m2.union (m3.union (m4.union m5)))) := fun a => by
    simp only [union_eq, mem_union_iff, h1.2 a, h2.2 a, h3.2 a, h4.2 a, h5.2 a]
  exact sep_iff.mpr ⟨m1.union (m2.union (m3.union (m4.union m5))), mR, hu, hd, hM, hR⟩

private theorem ca_ideal_arg_pre {L : CaCtxLayout} {ctx f rad xsq : BitVec 64} {stL : PoolState}
    {arR2 : ArenaState} {cs : CaCtxState} {es : List Nat} {aidx : Nat} {argElem : CaElemRef}
    {dF : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    (haLt : aidx < cs.args.length) (hgetA : cs.args[aidx]? = some argElem)
    (hm : (CaCtxCoreAt L ctx stL arR2 cs 1 0 ⋆ region rad 40 ⋆ region xsq 40 ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆ R0) m) :
    (CaCtxCoreAt L ctx stL arR2 cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot rad) (inRange rad 40) ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L stL cs (L.argsPtr + BitVec.ofNat 64 aidx * (144 : BitVec 64)) argElem
        (WithDom (region xsq 40) (inRange xsq 40) ⋆ R0)) m := by
  have hR1 := sep_mono (P' := WithDom (FmpzMpolyInitSlot rad) (inRange rad 40))
    (fun _ hx => ⟨Or.inr hx, region_to_memDom (by decide) hx⟩)
    (fperm% hm : (region rad 40 ⋆ _) m)
  have hX1 := sep_mono (P' := WithDom (region xsq 40) (inRange xsq 40))
    (fun _ hx => ⟨hx, region_to_memDom (by decide) hx⟩)
    (fperm% hR1 : (region xsq 40 ⋆ _) m)
  have hCR := sep_mono
    (P' := CaReadPre L stL cs (L.argsPtr + BitVec.ofNat 64 aidx * (144 : BitVec 64)) argElem
      (WithDom (region xsq 40) (inRange xsq 40) ⋆ R0))
    (fun _ hx => ⟨Or.inr (Or.inl ⟨aidx, haLt,
      by rw [show (144 : BitVec 64) = 144#64 from rfl, bv64_mul_nat_ofNat 144 aidx], hgetA⟩), hx⟩)
    (fperm% hX1 : ((WithDom (region xsq 40) (inRange xsq 40) ⋆ R0) ⋆ _) m)
  fperm hCR

private theorem ca_ideal_xsq_init_prep {L : CaCtxLayout} {ctx xsq : BitVec 64} {stA : PoolState}
    {arA : ArenaState} {cs : CaCtxState} {nv : Nat} {dX : BitVec 64 → Prop}
    {R0 : Mem 64 → Prop} {mA : Mem 64}
    (hm : (CaCtxCoreAt L ctx stA arA cs 1 0 ⋆ WithDom (region xsq 40) dX ⋆ R0) mA) :
    let m1 := storeMem mA i64 xsq 0#64
    let m2 := storeMem m1 i64 (xsq + 8#64) 0#64
    let m3 := storeMem m2 i64 (xsq + 16#64) 0#64
    let m4 := storeMem m3 i64 (xsq + 24#64) 0#64
    let m5 := storeMem m4 i64 (xsq + 32#64) (BitVec.ofNat 64 nv)
    storeOk mA i64 xsq ∧ storeOk m1 i64 (xsq + 8#64) ∧ storeOk m2 i64 (xsq + 16#64) ∧
    storeOk m3 i64 (xsq + 24#64) ∧ storeOk m4 i64 (xsq + 32#64) ∧
    ∃ FAx : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr arA ⋆
        WithDom (fun m0 => ∃ c e : BitVec 64,
          (cell64 xsq c ⋆ cell64 (xsq + 8#64) e ⋆ cell64 (xsq + 16#64) 0#64 ⋆
           cell64 (xsq + 24#64) 0#64 ⋆ cell64 (xsq + 32#64) (BitVec.ofNat 64 nv)) m0) dX ⋆
        (FAx ⋆ R0)) m5 ∧
      (∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ FAx ⋆ R') m' →
        (CaCtxCoreAt L ctx stA ar' cs 1 0 ⋆ R') m') := by
  dsimp only
  obtain ⟨x0, x1, x2, x3, x4, hdX0, hX5⟩ := ca_ideal_region40_init
    (fperm% hm : (WithDom (region xsq 40) dX ⋆ _) mA)
  obtain ⟨ox0, ox1, ox2, ox3, ox4, sX4⟩ := ca_store5_ib (v0 := 0#64) (v1 := 0#64) (v2 := 0#64)
    (v3 := 0#64) (v4 := BitVec.ofNat 64 nv) hX5
  let m5 := storeMem (storeMem (storeMem (storeMem (storeMem mA i64 xsq 0#64) i64 (xsq + 8#64) 0#64)
    i64 (xsq + 16#64) 0#64) i64 (xsq + 24#64) 0#64) i64 (xsq + 32#64) (BitVec.ofNat 64 nv)
  have hXFitPre : (CaCtxCoreAt L ctx stA arA cs 1 0 ⋆
      WithDom (fun m0 => ∃ c e : BitVec 64,
        (cell64 xsq c ⋆ cell64 (xsq + 8#64) e ⋆ cell64 (xsq + 16#64) 0#64 ⋆
         cell64 (xsq + 24#64) 0#64 ⋆ cell64 (xsq + 32#64) (BitVec.ofNat 64 nv)) m0) dX ⋆
      R0) m5 := by
    obtain ⟨mP, mR', huP, hdP, hP, hR'⟩ := sep_iff.mp
      (by dsimp only [m5]; fperm sX4 :
        ((cell64 xsq 0#64 ⋆ cell64 (xsq + 8#64) 0#64 ⋆ cell64 (xsq + 16#64) 0#64 ⋆
          cell64 (xsq + 24#64) 0#64 ⋆ cell64 (xsq + 32#64) (BitVec.ofNat 64 nv)) ⋆ _) m5)
    have hRegX : region xsq 40 mP := ib_cells5_region40 (fperm% hP)
    have hWX : WithDom (fun m0 => ∃ c e : BitVec 64,
        (cell64 xsq c ⋆ cell64 (xsq + 8#64) e ⋆ cell64 (xsq + 16#64) 0#64 ⋆
         cell64 (xsq + 24#64) 0#64 ⋆ cell64 (xsq + 32#64) (BitVec.ofNat 64 nv)) m0) dX mP :=
      ⟨⟨0#64, 0#64, hP⟩, fun a => (region_to_memDom (by decide) hRegX a).trans (hdX0 a).symm⟩
    have hAll := sep_iff.mpr ⟨mP, mR', huP, hdP, hWX, hR'⟩
    fperm hAll
  obtain ⟨FAx, hSpAx, hReAx⟩ := caCtxCoreAt_split_arena (m := m5)
    (fperm% hXFitPre : (CaCtxCoreAt L ctx stA arA cs 1 0 ⋆ _) m5)
  dsimp only [m5] at hSpAx
  exact ⟨ox0, ox1, ox2, ox3, ox4, FAx, fperm% hSpAx, hReAx⟩

private theorem ca_ideal_xsq_buf_unpack {xsq cX eX : BitVec 64} {alX nv : Nat}
    {csX : List (BitVec 64)} {esX : List (BitVec 32)} {dXsq1 : BitVec 64 → Prop}
    {R0 : Mem 64 → Prop} {mX2 : Mem 64}
    (hAl28 : alX < 2 ^ 28) (hnv24 : nv < 2 ^ 24)
    (hcsX : csX.length = alX) (hesX : esX.length = alX * nv)
    (hm : (WithDom (cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆ cell64 (xsq + 16#64) 0#64 ⋆
      cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆ cell64 (xsq + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cX csX ⋆ array (t := i32) eX esX) dXsq1 ⋆ R0) mX2) :
    4 * (alX * nv) ≤ 2 ^ 64 ∧
    (∀ a, dXsq1 a ↔ inRange xsq 40 a ∨ inRange cX (8 * alX) a ∨
      inRange eX (4 * (alX * nv)) a) ∧
    ((cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆ cell64 (xsq + 16#64) 0#64 ⋆
      cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆ cell64 (xsq + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cX csX ⋆ array (t := i32) eX esX) ⋆ R0) mX2 := by
  have hesXFit : 4 * (alX * nv) ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hAl28 hnv24) (by decide)) (by decide))
  obtain ⟨mPx, mRx, huPx, hdPx, ⟨hBufX, hdX1⟩, hRx⟩ := sep_iff.mp hm
  have hDomX1 : ∀ a, dXsq1 a ↔ inRange xsq 40 a ∨ inRange cX (8 * alX) a ∨
      inRange eX (4 * (alX * nv)) a := by
    obtain ⟨mHx, mCEx, hu1, _, hHx, hCEx⟩ := sep_iff.mp
      (fperm% hBufX : ((cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆
        cell64 (xsq + 16#64) 0#64 ⋆ cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆
        cell64 (xsq + 32#64) (BitVec.ofNat 64 nv)) ⋆
        (array64 cX csX ⋆ array (t := i32) eX esX)) mPx)
    obtain ⟨mCx, mEx, hu2, _, hCx, hEx⟩ := sep_iff.mp hCEx
    have hRegHx : region xsq 40 mHx := ib_cells5_region40 (fperm% hHx)
    have hcsX8 : 8 * csX.length ≤ 2 ^ 64 :=
      ib_lt56_mul8 (Nat.lt_trans (hcsX.symm ▸ hAl28) (by decide))
    intro a
    rw [← hdX1 a, ← hu1, ← hu2, union_eq, mem_union_iff, union_eq, mem_union_iff,
      region_to_memDom (by decide) hRegHx a,
      region_to_memDom hcsX8 (array64_to_region hcsX8 hCx) a,
      region_to_memDom (by rw [hesX]; exact hesXFit)
        (array_bits_to_region (b := 4) (by rw [hesX]; exact hesXFit) hEx) a, hcsX, hesX]
  exact ⟨hesXFit, hDomX1, sep_iff.mpr ⟨mPx, mRx, huPx, hdPx, hBufX, hRx⟩⟩

private theorem ca_ideal_sub_prep {L : CaCtxLayout} {ctx f gens xsq rad : BitVec 64}
    {stA : PoolState} {arFx : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {radP : FmpzMpoly} {k : Nat}
    {dF dG dRadA dXsq1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mX3 : Mem 64}
    (hlt : ideal.length < es.length) (hes24 : es.length < 2 ^ 24)
    (hm : (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆
      WithDom (FmpzMpolyAt stA xsq
        ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩) dXsq1 ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
      WithDom (FmpzMpolyArrayAt stA gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (es.length - ideal.length))) dG ⋆
      R) mX3) :
    let gPtr := gens + BitVec.ofNat 64 (40 * ideal.length)
    let m1 := storeMem mX3 i64 gPtr 0#64
    let m2 := storeMem m1 i64 (gPtr + 8#64) 0#64
    let m3 := storeMem m2 i64 (gPtr + 16#64) 0#64
    let m4 := storeMem m3 i64 (gPtr + 24#64) 0#64
    let m5 := storeMem m4 i64 (gPtr + 32#64) (BitVec.ofNat 64 es.length)
    storeOk mX3 i64 gPtr ∧ storeOk m1 i64 (gPtr + 8#64) ∧ storeOk m2 i64 (gPtr + 16#64) ∧
    storeOk m3 i64 (gPtr + 24#64) ∧ storeOk m4 i64 (gPtr + 32#64) ∧
    loadVal m5 i64 ctx = some L.polyPtr ∧
    ∃ (dArr dSlot dTail : BitVec 64 → Prop) (FP : PoolState → Mem 64 → Prop),
      (∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a) ∧
      (∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0) ∧
      (∀ s' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' ar' ⋆ FP s' ⋆ R') m' →
        (CaCtxCoreAt L ctx s' ar' cs 1 0 ⋆ R') m') ∧
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stA arFx ⋆
        WithDom (if gPtr = xsq then FmpzMpolyAt stA gPtr
            ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩
          else FmpzMpolySlot gPtr) dSlot ⋆
        (fun mR => (gPtr ≠ xsq → FmpzMpolyReads stA mR xsq
            ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩) ∧
          FmpzMpolyReads stA mR rad radP ∧
          (FP stA ⋆ WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
           WithDom (FmpzMpolyAt stA xsq
             ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩)
             dXsq1 ⋆
           WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
           WithDom (FmpzMpolyArrayAt stA gens ideal) dArr ⋆
           WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
             (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) mR)) m5 := by
  dsimp only
  let xsqP : FmpzMpoly :=
    ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩
  obtain ⟨dArr, dSlot, dTail, hdGSp, hSpG⟩ :=
    ca_ideal_gens_split (nv := es.length) hlt hes24
      (fperm% hm : (WithDom _ dG ⋆ _) mX3)
  let gPtr := gens + BitVec.ofNat 64 (40 * ideal.length)
  obtain ⟨g0, g1, g2, g3, g4, hdSl, hG5⟩ := ca_ideal_region40_init
    (fperm% hSpG : (WithDom (region gPtr 40) dSlot ⋆ _) mX3)
  obtain ⟨og0, og1, og2, og3, og4, sG4⟩ := ca_store5_ib (v0 := 0#64) (v1 := 0#64) (v2 := 0#64)
    (v3 := 0#64) (v4 := BitVec.ofNat 64 es.length) hG5
  let m5 := storeMem (storeMem (storeMem (storeMem (storeMem mX3 i64 gPtr 0#64)
    i64 (gPtr + 8#64) 0#64) i64 (gPtr + 16#64) 0#64) i64 (gPtr + 24#64) 0#64)
    i64 (gPtr + 32#64) (BitVec.ofNat 64 es.length)
  have hGSl := ca_ideal_hdr_to_withDom_slot (m := m5) hdSl (by dsimp only [m5]; fperm sG4)
  have hldPoly := caCtxCoreAt_load_poly (fperm% hGSl : (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆ _) m5)
  have hNeGx : gPtr ≠ xsq := ca_ideal_slot_ne_xsq
    (fperm% hGSl : (WithDom (FmpzMpolySlot gPtr) dSlot ⋆ WithDom _ dXsq1 ⋆ _) m5)
  obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxCoreAt_split_poly_ib (m := m5)
    (fperm% hGSl : (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆ _) m5)
  refine ⟨og0, og1, og2, og3, og4, hldPoly, dArr, dSlot, dTail, FP, hdGSp, hMonoP, hReP, ?_⟩
  have hNeGx' : gens + BitVec.ofNat 64 (40 * ideal.length) ≠ xsq := hNeGx
  simp only [hNeGx', ↓reduceIte]
  obtain ⟨mPS, mR, hu, hd, hPS, hR⟩ := sep_iff.mp
    (fperm% hSpP : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stA arFx ⋆
        WithDom (FmpzMpolySlot gPtr) dSlot) ⋆
       (FP stA ⋆ WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
        WithDom (FmpzMpolyAt stA xsq xsqP) dXsq1 ⋆
        WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
        WithDom (FmpzMpolyArrayAt stA gens ideal) dArr ⋆
        WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
          (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R)) m5)
  have hRdX : FmpzMpolyReads stA mR xsq xsqP := by
    obtain ⟨mX, _, huX, hdX, hX, _⟩ := sep_iff.mp
      (fperm% hR : (WithDom (FmpzMpolyAt stA xsq xsqP) dXsq1 ⋆ _) mR)
    exact ⟨mX, by rw [← huX]; exact memSub_union_left hdX, hX.1⟩
  have hRdR : FmpzMpolyReads stA mR rad radP := by
    obtain ⟨mRd, _, huR, hdR, hRd, _⟩ := sep_iff.mp
      (fperm% hR : (WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆ _) mR)
    exact ⟨mRd, by rw [← huR]; exact memSub_union_left hdR, hRd.1⟩
  let PSubR : Mem 64 → Prop := fun m0 =>
    (gPtr ≠ xsq → FmpzMpolyReads stA m0 xsq xsqP) ∧ FmpzMpolyReads stA m0 rad radP ∧
    (FP stA ⋆ WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
     WithDom (FmpzMpolyAt stA xsq xsqP) dXsq1 ⋆ WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
     WithDom (FmpzMpolyArrayAt stA gens ideal) dArr ⋆
     WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
       (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) m0
  have h0 : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stA arFx ⋆
      WithDom (FmpzMpolySlot gPtr) dSlot) ⋆ PSubR) m5 :=
    sep_iff.mpr ⟨mPS, mR, hu, hd, hPS, ⟨fun _ => hRdX, hRdR, hR⟩⟩
  exact h0

private theorem ib_cons_split5 {ar ar1 ar2 : ArenaState}
    {dF dG dA dS dS' dT dR dX : BitVec 64 → Prop}
    (hE1 : ar.Extends ar1) (hE2 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar.Conserves ar1 dF (fun a => dF a ∨ dG a ∨ dR a ∨ dX a))
    (hdG : ∀ a, dG a ↔ dA a ∨ dS a ∨ dT a) (hC2 : ar1.Conserves ar2 dS dS') :
    ar.Conserves ar2 dF (fun a => dF a ∨ dA a ∨ dS' a ∨ dT a ∨ dR a ∨ dX a) := by
  refine ca_conserves_iff (ca_conserves_step_sub
    (dKeep := fun a => dF a ∨ dA a ∨ dT a ∨ dR a ∨ dX a)
    (dSub := dS) hE1 hE2 hwf2 (ca_conserves_iff hC1 fun a => ?_) hC2) fun _ => ?_
  · rw [hdG a]; simp only [or_left_comm, or_comm]
  · simp only [or_left_comm, or_comm]
private theorem ib_cons_split3 {ar ar1 ar2 : ArenaState} {dF dG dA dS dS' dT : BitVec 64 → Prop}
    (hE1 : ar.Extends ar1) (hE2 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar.Conserves ar1 dF (fun a => dF a ∨ dG a))
    (hdG : ∀ a, dG a ↔ dA a ∨ dS a ∨ dT a) (hC2 : ar1.Conserves ar2 dS dS') :
    ar.Conserves ar2 dF (fun a => dF a ∨ dA a ∨ dS' a ∨ dT a) := by
  refine ca_conserves_iff (ca_conserves_step_sub (dKeep := fun a => dF a ∨ dA a ∨ dT a)
    (dSub := dS) hE1 hE2 hwf2 (ca_conserves_iff hC1 fun a => ?_) hC2) fun _ => ?_
  · rw [hdG a]; simp only [or_left_comm, or_comm]
  · simp only [or_left_comm, or_comm]
private theorem ib_cons_swap_mid {ar ar1 ar2 : ArenaState} {dF dG dR dR' dX : BitVec 64 → Prop}
    (hE1 : ar.Extends ar1) (hE2 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar.Conserves ar1 dF (fun a => dF a ∨ dG a ∨ dR a ∨ dX a))
    (hC2 : ar1.Conserves ar2 dR dR') :
    ar.Conserves ar2 dF (fun a => dF a ∨ dG a ∨ dR' a ∨ dX a) := by
  refine ca_conserves_iff (ca_conserves_step_sub (dKeep := fun a => dF a ∨ dG a ∨ dX a)
    (dSub := dR) hE1 hE2 hwf2 (ca_conserves_iff hC1 fun _ => by
      simp only [or_left_comm, or_comm]) hC2) fun _ => by simp only [or_left_comm, or_comm]
private theorem ib_cons_swap_last {ar ar1 ar2 : ArenaState} {dF dG dR dX dX' : BitVec 64 → Prop}
    (hE1 : ar.Extends ar1) (hE2 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC1 : ar.Conserves ar1 dF (fun a => dF a ∨ dG a ∨ dR a ∨ dX a))
    (hC2 : ar1.Conserves ar2 dX dX') :
    ar.Conserves ar2 dF (fun a => dF a ∨ dG a ∨ dR a ∨ dX' a) := by
  refine ca_conserves_iff (ca_conserves_step_sub (dKeep := fun a => dF a ∨ dG a ∨ dR a)
    (dSub := dX) hE1 hE2 hwf2 (ca_conserves_iff hC1 fun _ => by
      simp only [or_left_comm, or_comm]) hC2) fun _ => by simp only [or_left_comm, or_comm]

private theorem ca_ideal_sub_post_retire {L : CaCtxLayout} {ctx f gens : BitVec 64}
    {st stA stS : PoolState} {ar arFx arS : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {subP : FmpzMpoly} {dF dG dArr dSlot dSlot' dTail dRadA dXsq1 :
      BitVec 64 → Prop} {Px Pr : Mem 64 → Prop} {FP : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {mS : Mem 64}
    (hStep0Fx : CaPolyStep st stA ar arFx) (hStepS : CaPolyStep stA stS arFx arS)
    (hCons0Fx : ar.Conserves arFx dF (fun a => dF a ∨ dG a ∨ dRadA a ∨ dXsq1 a))
    (hdGSp : ∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a)
    (hConsS : arFx.Conserves arS dSlot dSlot')
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' ar' ⋆ FP s' ⋆ R') m' →
      (CaCtxCoreAt L ctx s' ar' cs 1 0 ⋆ R') m')
    (hmS : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stS arS ⋆
      WithDom (FmpzMpolyAt stS (gens + BitVec.ofNat 64 (40 * ideal.length)) subP) dSlot' ⋆
      (FP stA ⋆ WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
       WithDom Px dXsq1 ⋆ WithDom Pr dRadA ⋆
       WithDom (FmpzMpolyArrayAt stA gens ideal) dArr ⋆
       WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
         (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R)) mS) :
    ∃ arS1 : ArenaState, CaPolyStep st stS ar arS1 ∧
      ar.Conserves arS1 dF (fun a => dF a ∨ dArr a ∨ dSlot' a ∨ dTail a) ∧
      (CaCtxCoreAt L ctx stS arS1 cs 1 0 ⋆
        WithDom (CaFieldFullAt stS f (.mpoly es [] false 1 [])) dF ⋆
        WithDom (FmpzMpolyArrayAt stS gens ideal) dArr ⋆
        WithDom (FmpzMpolyAt stS (gens + BitVec.ofNat 64 (40 * ideal.length)) subP) dSlot' ⋆
        WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
          (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) mS := by
  have hStep0S : CaPolyStep st stS ar arS :=
    ⟨hStepS.1, PoolState.Extends.trans hStep0Fx.2.1 hStepS.2.1,
     hStepS.2.2.1, ArenaState.Extends.trans hStep0Fx.2.2.2 hStepS.2.2.2⟩
  have hCons0S : ar.Conserves arS dF
      (fun a => dF a ∨ (dArr a ∨ dSlot' a ∨ dTail a) ∨ dRadA a ∨ dXsq1 a) :=
    ca_conserves_iff (ib_cons_split5 hStep0Fx.2.2.2 hStepS.2.2.2 hStepS.2.2.1 hCons0Fx hdGSp hConsS)
      fun a => ⟨fun h => h.elim Or.inl (fun h1 => h1.elim (fun ha => Or.inr (Or.inl (Or.inl ha)))
          (fun h2 => h2.elim (fun hs => Or.inr (Or.inl (Or.inr (Or.inl hs))))
            (fun h3 => h3.elim (fun ht => Or.inr (Or.inl (Or.inr (Or.inr ht))))
              (fun hrx => Or.inr (Or.inr hrx))))),
        fun h => h.elim Or.inl (fun h1 => h1.elim (fun h2 => h2.elim (fun ha => Or.inr (Or.inl ha))
            (fun h3 => h3.elim (fun hs => Or.inr (Or.inr (Or.inl hs)))
              (fun ht => Or.inr (Or.inr (Or.inr (Or.inl ht))))))
          (fun hrx => Or.inr (Or.inr (Or.inr (Or.inr hrx)))))⟩
  have hMF := sep_mono (P' := FP stS) (fun _ h => hMonoP stA stS _ hStepS.2.1 h)
    (fperm% hmS : (FP stA ⋆ _) mS)
  have hCS := hReP stS arS _ mS (fperm% hMF)
  have hCSm := withDom_mono_pred (P' := CaFieldFullAt stS f (.mpoly es [] false 1 []))
    (fun _ h => CaFieldFullAt.mono hStepS.2.1 h)
    (fperm% hCS : (WithDom (CaFieldFullAt stA f _) dF ⋆ _) mS)
  have hCSm2 := withDom_mono_pred (P' := FmpzMpolyArrayAt stS gens ideal)
    (fun _ h => fmpzMpolyArrayAt_mono hStepS.2.1 h)
    (fperm% hCSm : (WithDom (FmpzMpolyArrayAt stA gens ideal) dArr ⋆ _) mS)
  have hDRad := withDom_toMemDom (fperm% hCSm2 : (WithDom Pr dRadA ⋆ _) mS)
  have hDXsq := withDom_toMemDom (fperm% hDRad : (WithDom Px dXsq1 ⋆ _) mS)
  obtain ⟨arS1, harS1, hES1, hConsS1, hCS1⟩ :=
    ca_ideal_retire_two (m := mS) hStepS.2.2.1 hCons0S (fperm% hDXsq)
  exact ⟨arS1, ⟨hStep0S.1, hStep0S.2.1, harS1, ArenaState.Extends.trans hStep0S.2.2.2 hES1⟩,
    ca_conserves_iff hConsS1 fun _ => Iff.rfl, fperm% hCS1⟩

private theorem ca_ideal_qqbar_prep {L : CaCtxLayout} {ctx f gens glen : BitVec 64}
    {stL : PoolState} {arL : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {k : Nat} {P : FmpzPoly} {z : CComplex}
    {dF dG : BitVec 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64}
    (hklt : k < es.length) (heiLt : es[k]'hklt < cs.exts.length)
    (hkE : (cs.exts[es[k]'hklt]'heiLt).kind = .qqbar P z)
    (hIdLen : ideal.length = glen.toNat) (hglLt : glen.toNat < es.length)
    (hes24 : es.length < 2 ^ 24)
    (hml : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (es.length - ideal.length))) dG ⋆
      R) ml) :
    ∃ dArr dSlot dTail : BitVec 64 → Prop,
      (∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a) ∧
      (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆
        WithDom (FmpzMpolyInitSlot (gens + glen * (40 : BitVec 64))) dSlot ⋆
        (fun mR => CaPolyReadable L stL cs mR
          (L.extsPtr + BitVec.ofNat 64 (224 * es[k]'hklt) + 32#64) P ∧
          (WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
           WithDom (FmpzMpolyArrayAt stL gens ideal) dArr ⋆
           WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
             (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) mR)) ml := by
  obtain ⟨dArr, dSlot, dTail, hdGSp, hSpG⟩ :=
    ca_ideal_gens_split (ideal := ideal) (nv := es.length) (m := ml) (hIdLen.symm ▸ hglLt) hes24
      (fperm% hml : (WithDom _ dG ⋆ _) ml)
  have hGaddr : gens + glen * (40 : BitVec 64) = gens + BitVec.ofNat 64 (40 * ideal.length) := by
    rw [hIdLen, show (40 : BitVec 64) = 40#64 from rfl,
      ← bv64_mul_nat_ofNat 40 glen.toNat, bv64_ofNat_toNat_eq]
  have h1 := withDom_mono_pred
    (P' := FmpzMpolyInitSlot (gens + BitVec.ofNat 64 (40 * ideal.length)))
    (fun _ hx => Or.inr hx)
    (fperm% hSpG : (WithDom (region _ 40) dSlot ⋆ _) ml)
  rw [hGaddr]
  obtain ⟨mCS, mR, hu, hd, hCS, hR⟩ := sep_iff.mp
    (fperm% h1 : ((CaCtxCoreAt L ctx stL arL cs 1 0 ⋆
        WithDom (FmpzMpolyInitSlot (gens + BitVec.ofNat 64 (40 * ideal.length))) dSlot) ⋆
       (WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
        WithDom (FmpzMpolyArrayAt stL gens ideal) dArr ⋆
        WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
          (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R)) ml)
  let PQr : Mem 64 → Prop := fun m0 =>
    CaPolyReadable L stL cs m0 (L.extsPtr + BitVec.ofNat 64 (224 * es[k]'hklt) + 32#64) P ∧
    (WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
     WithDom (FmpzMpolyArrayAt stL gens ideal) dArr ⋆
     WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
       (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) m0
  have hQr : PQr mR :=
    ⟨Or.inr (Or.inl ⟨es[k]'hklt, cs.exts[es[k]'hklt]'heiLt, z,
      List.getElem?_eq_getElem heiLt, hkE, rfl⟩), hR⟩
  have hPack : ((CaCtxCoreAt L ctx stL arL cs 1 0 ⋆
      WithDom (FmpzMpolyInitSlot (gens + BitVec.ofNat 64 (40 * ideal.length))) dSlot) ⋆
      PQr) ml := sep_iff.mpr ⟨mCS, mR, hu, hd, hCS, hQr⟩
  exact ⟨dArr, dSlot, dTail, hdGSp, hPack⟩

private theorem ca_ideal_step_accept {L : CaCtxLayout} {ctx f gens glen : BitVec 64}
    {st st' : PoolState} {ar ar' : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {gNew : FmpzMpoly} {k : Nat}
    {dF dArr dSlot' dTail : BitVec 64 → Prop} {R : Mem 64 → Prop} {m' : Mem 64}
    (hklt : k < es.length) (hgle : glen.toNat ≤ k) (hIdLen : ideal.length = glen.toNat)
    (hes24 : es.length < 2 ^ 24) (hStep' : CaPolyStep st st' ar ar')
    (hIdOk : CaIdealOk cs es ideal) (hgNv : gNew.nvars = es.length)
    (hgHead : ∀ t, gNew.terms.head? = some t → t.coeff = 1)
    (hgEv : evalMpolyC gNew ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env = (0, 0))
    (hCons' : ar.Conserves ar' dF (fun a => dF a ∨ dArr a ∨ dSlot' a ∨ dTail a))
    (hm' : (CaCtxCoreAt L ctx st' ar' cs 1 0 ⋆
      WithDom (CaFieldFullAt st' f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyArrayAt st' gens ideal) dArr ⋆
      WithDom (FmpzMpolyAt st' (gens + BitVec.ofNat 64 (40 * ideal.length)) gNew) dSlot' ⋆
      WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
        (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) m') :
    CaIdealStepPost L ctx f gens st ar cs es dF R (k + 1) (glen + 1#64) m' := by
  have hgl1 : (glen + 1#64).toNat = glen.toNat + 1 :=
    fk_add1_tn (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hgle hklt))
      (ib_lt24_64 hes24))
  have hCan : mpolyIsCanonical gNew ∧ mpolyExpsU32 gNew.terms := by
    obtain ⟨_, _, _, _, ⟨⟨_, _, _, _, _, hC, hU, _⟩, _⟩, _⟩ :=
      sep_iff.mp (fperm% hm' : (WithDom (FmpzMpolyAt st' _ gNew) dSlot' ⋆ _) m')
    exact ⟨hC, hU⟩
  have hOk' : CaIdealOk cs es (ideal ++ [gNew]) := fun g hg => by
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hIdOk g hg
    · exact ⟨hgNv, hCan.1, hCan.2, hgHead, hgEv⟩
  have hApp := ca_ideal_gens_append (m := m') (fperm% hm')
  exact ⟨hgl1.symm ▸ Nat.add_le_add_right hgle 1, st', ar', ideal ++ [gNew],
    fun a => dArr a ∨ dSlot' a ∨ dTail a,
    hStep', by simp [hIdLen, hgl1], hOk', hCons', fperm% hApp⟩

private theorem ca_ideal_step_reject {L : CaCtxLayout} {ctx f gens glen : BitVec 64}
    {st stS : PoolState} {ar arS1 : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {subP : FmpzMpoly} {k : Nat}
    {dF dArr dSlot' dTail : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS : Mem 64}
    (hklt : k < es.length) (hgle : glen.toNat ≤ k) (hIdLen : ideal.length = glen.toNat)
    (hes24 : es.length < 2 ^ 24) (hStep0S1 : CaPolyStep st stS ar arS1)
    (hIdOk : CaIdealOk cs es ideal)
    (hConsS1 : ar.Conserves arS1 dF (fun a => dF a ∨ dArr a ∨ dSlot' a ∨ dTail a))
    (hmS : (CaCtxCoreAt L ctx stS arS1 cs 1 0 ⋆
      WithDom (CaFieldFullAt stS f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyArrayAt stS gens ideal) dArr ⋆
      WithDom (FmpzMpolyAt stS (gens + BitVec.ofNat 64 (40 * ideal.length)) subP) dSlot' ⋆
      WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
        (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) mS) :
    CaIdealStepPost L ctx f gens st ar cs es dF R (k + 1) glen mS := by
  obtain ⟨dSubBuf, dG', hdSp', hRej⟩ :=
    ca_ideal_gens_reject (ideal := ideal) (nv := es.length) (m := mS) hStep0S1.2.2.1
      (Nat.lt_of_le_of_lt (hIdLen.symm ▸ hgle) hklt) hes24 (fperm% hmS)
  exact ⟨Nat.le_trans hgle (Nat.le_succ _), stS, arS1.retire dSubBuf, ideal, dG',
    ⟨hStep0S1.1, hStep0S1.2.1, ArenaState.Wf.retire hStep0S1.2.2.1,
     ArenaState.Extends.trans hStep0S1.2.2.2 (ArenaState.Extends.retire arS1 dSubBuf)⟩,
    hIdLen, hIdOk,
    ca_conserves_retire_drop (ca_conserves_iff hConsS1 fun a => by
      rw [hdSp' a]; exact or_assoc.symm),
    fperm% hRej⟩

private theorem ca_ideal_al_gens {nv : Nat} (hPos : 0 < nv) (h24 : nv < 2 ^ 24) :
    (((if (BitVec.ofNat 64 nv * (40 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 nv * (40 : BitVec 64)).toNat) + 7) / 8) * 8 = 40 * nv := by
  have hnv : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ib_lt24_64 h24)]
  have hm40 : (BitVec.ofNat 64 nv * (40 : BitVec 64)).toNat = 40 * nv := by
    rw [BitVec.toNat_mul, hnv, show (40 : BitVec 64).toNat = 40 from rfl,
      Nat.mul_comm, Nat.mod_eq_of_lt (ib_lt24_mul40 h24)]
  rw [hm40, ite_eq_right (Nat.ne_of_gt (Nat.mul_pos (by decide) hPos))]
  have h1 : 40 * nv + 7 = 8 * (5 * nv) + 7 := by
    rw [← Nat.mul_assoc, show 8 * 5 = 40 from rfl]
  rw [h1, Nat.mul_add_div (by decide), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_right_comm]

private theorem ca_ideal_empty_memDom {P : Mem 64 → Prop} {m : Mem 64} (h : P m) :
    (MemDom (fun _ => False) ⋆ P) m :=
  sep_iff.mpr ⟨∅, m, (by ext k; simp [union_eq, getElem?_union]),
    (by rw [eq_empty_iff_forall_not_mem]; intro k hk; simp [inter_eq] at hk),
    (fun _ => by simp), h⟩

private theorem ca_ideal_gens_init_post {L : CaCtxLayout} {ctx f gens : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {es : List Nat}
    {dF : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hst : st.Wf) (hes24 : es.length < 2 ^ 24)
    (hGensEq : gens = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (har1 : (ar.bump (40 * es.length)).Wf) (hEA1 : ar.Extends (ar.bump (40 * es.length)))
    (hCtx1 : (CaCtxCoreAt L ctx st (ar.bump (40 * es.length)) cs 1 0 ⋆
      region gens (40 * es.length) ⋆
      WithDom (CaFieldFullAt st f (.mpoly es [] false 1 [])) dF ⋆ R) m1) :
    (0#64 : BitVec 64).toNat ≤ es.length ∧
      CaIdealStepPost L ctx f gens st ar cs es dF R (0#64 : BitVec 64).toNat 0#64 m1 := by
  obtain ⟨mReg, mRest1, hu1, hd1, hReg1, hRest1⟩ := sep_iff.mp
    (fperm% hCtx1 : (region gens (40 * es.length) ⋆
      (CaCtxCoreAt L ctx st (ar.bump (40 * es.length)) cs 1 0 ⋆
       WithDom (CaFieldFullAt st f (.mpoly es [] false 1 [])) dF ⋆ R)) m1)
  have hW0 : WithDom (FmpzMpolyArrayAt st gens [] ⋆
      region (gens + BitVec.ofNat 64 (40 * 0)) (40 * (es.length - 0)))
      (inRange gens (40 * es.length)) mReg :=
    ⟨by simp only [FmpzMpolyArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, emp_sep]
        exact hReg1, region_to_memDom (ib_lt24_mul40_le hes24) hReg1⟩
  have h0 := sep_iff.mpr ⟨mReg, mRest1, hu1, hd1, hW0, hRest1⟩
  exact ⟨Nat.zero_le _, Nat.le_refl _, st, ar.bump (40 * es.length), [],
    inRange gens (40 * es.length), ⟨hst, PoolState.Extends.refl st, har1, hEA1⟩, rfl,
    (fun _ hg => by cases hg),
    (by intro a; have hb := ArenaState.Delta.bump (ar := ar) (n := 40 * es.length) a
        rw [hGensEq, hb]; dsimp only [ArenaState.bump]
        exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (fun hi => Or.inr (Or.inr hi)))
            (fun hr => Or.inr (Or.inl hr)),
          fun h => h.elim (fun hf => Or.inl (Or.inl hf))
            (fun h1 => h1.elim Or.inr (fun hi => Or.inl (Or.inr hi)))⟩),
    fperm% h0⟩

private theorem ca_ideal_loop_addrs {extPtrF extsPtr k : BitVec 64} {eidx nv : Nat}
    (hklt : k.toNat < nv) (hnv24 : nv < 2 ^ 24) :
    (k + 1#64).toNat = k.toNat + 1 ∧
    extPtrF + k * (8 : BitVec 64) = extPtrF + BitVec.ofNat 64 (8 * k.toNat) ∧
    extsPtr + BitVec.ofNat 64 eidx * (224 : BitVec 64) =
      extsPtr + BitVec.ofNat 64 (224 * eidx) := by
  refine ⟨fk_add1_tn (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hklt) (ib_lt24_64 hnv24)), ?_, ?_⟩
  · rw [show (8 : BitVec 64) = 8#64 from rfl, ← bv64_mul_nat_ofNat 8 k.toNat,
      bv64_ofNat_toNat_eq]
  · rw [show (224 : BitVec 64) = 224#64 from rfl, bv64_mul_nat_ofNat 224]

private theorem ca_ideal_xsq_v_addrs {eX v : BitVec 64} {nv alX esVLen : Nat}
    (hvlt : v.toNat < nv) (hnv24 : nv < 2 ^ 24) (hAl1 : 1 ≤ alX) (hesVLen : esVLen = alX * nv) :
    (v + 1#64).toNat = v.toNat + 1 ∧ v.toNat < esVLen ∧
    eX + v * (4 : BitVec 64) = eX + BitVec.ofNat 64 (4 * v.toNat) := by
  refine ⟨fk_add1_tn (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hvlt) (ib_lt24_64 hnv24)), ?_, ?_⟩
  · have : nv ≤ alX * nv := by
      calc nv = 1 * nv := (Nat.one_mul _).symm
        _ ≤ alX * nv := Nat.mul_le_mul_right _ hAl1
    exact hesVLen.symm ▸ Nat.lt_of_lt_of_le hvlt this
  · rw [show (4 : BitVec 64) = 4#64 from rfl, ← bv64_mul_nat_ofNat 4 v.toNat,
      bv64_ofNat_toNat_eq]

private theorem ca_ideal_sqrt_arg_fail {L : CaCtxLayout} {ctx f gens glen rad xsq : BitVec 64}
    {st stL stA : PoolState} {ar arL arA : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {k : Nat} {dF dG dRadA : BitVec 64 → Prop}
    {Pr Px R : Mem 64 → Prop} {mA : Mem 64}
    (hgle : glen.toNat ≤ k) (hIdLen : ideal.length = glen.toNat)
    (hStepL : CaPolyStep st stL ar arL)
    (hER12 : arL.Extends ((arL.bump 40).bump 40))
    (hStepA : CaPolyStep stL stA ((arL.bump 40).bump 40) arA)
    (hConsR2 : ar.Conserves ((arL.bump 40).bump 40) dF
      (fun a => dF a ∨ dG a ∨ inRange rad 40 a ∨ inRange xsq 40 a))
    (hConsA : ((arL.bump 40).bump 40).Conserves arA (inRange rad 40) dRadA)
    (hIdOk : CaIdealOk cs es ideal)
    (hmA : (CaCtxCoreAt L ctx stA arA cs 1 0 ⋆ WithDom Pr dRadA ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      (WithDom Px (inRange xsq 40) ⋆
        (WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
          region (gens + BitVec.ofNat 64 (40 * ideal.length))
            (40 * (es.length - ideal.length))) dG ⋆ R))) mA) :
    CaIdealStepPost L ctx f gens st ar cs es dF R (k + 1) glen mA := by
  have hExt0R2 : ar.Extends ((arL.bump 40).bump 40) :=
    ArenaState.Extends.trans hStepL.2.2.2 hER12
  have hStep0A : CaPolyStep st stA ar arA :=
    ⟨hStepA.1, PoolState.Extends.trans hStepL.2.1 hStepA.2.1,
     hStepA.2.2.1, ArenaState.Extends.trans hExt0R2 hStepA.2.2.2⟩
  have hCons0A := ib_cons_swap_mid hExt0R2 hStepA.2.2.2 hStepA.2.2.1 hConsR2 hConsA
  have hmAm := withDom_mono_pred
    (P' := FmpzMpolyArrayAt stA gens ideal ⋆
      region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (es.length - ideal.length)))
    (fun _ hx => sep_mono (fun _ h => fmpzMpolyArrayAt_mono hStepA.2.1 h) hx)
    (fperm% hmA : (WithDom _ dG ⋆ _) mA)
  have hD1 := withDom_toMemDom (fperm% hmAm : (WithDom Pr dRadA ⋆ _) mA)
  have hD2 := withDom_toMemDom (fperm% hD1 : (WithDom Px (inRange xsq 40) ⋆ _) mA)
  obtain ⟨arA1, harA1, hEA1, hConsA1, hCA1⟩ :=
    ca_ideal_retire_two (m := mA) hStepA.2.2.1 hCons0A (fperm% hD2)
  exact ⟨Nat.le_trans hgle (Nat.le_succ _), stA, arA1, ideal, dG,
    ⟨hStep0A.1, hStep0A.2.1, harA1, ArenaState.Extends.trans hStep0A.2.2.2 hEA1⟩,
    hIdLen, hIdOk, hConsA1, fperm% hCA1⟩

private theorem ca_ideal_sub_oom_pack {L : CaCtxLayout} {ctx f : BitVec 64}
    {st stA stS : PoolState} {ar arFx arS : ArenaState} {cs : CaCtxState} {es : List Nat}
    {dF dG dArr dSlot dSlot' dTail dRadA dXsq1 : BitVec 64 → Prop}
    {P1 P2 P3 P4 P5 : Mem 64 → Prop} {FP : PoolState → Mem 64 → Prop}
    {R : Mem 64 → Prop} {mS : Mem 64}
    (hStep0Fx : CaPolyStep st stA ar arFx) (hStepS : CaPolyStep stA stS arFx arS)
    (hCons0Fx : ar.Conserves arFx dF (fun a => dF a ∨ dG a ∨ dRadA a ∨ dXsq1 a))
    (hdGSp : ∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a)
    (hConsS : arFx.Conserves arS dSlot dSlot')
    (hMonoP : ∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0)
    (hReP : ∀ s' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' ar' ⋆ FP s' ⋆ R') m' →
      (CaCtxCoreAt L ctx s' ar' cs 1 0 ⋆ R') m')
    (hmS : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stS arS ⋆ WithDom P2 dSlot' ⋆
      (FP stA ⋆ WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
       WithDom P5 dXsq1 ⋆ WithDom P4 dRadA ⋆ WithDom P1 dArr ⋆ WithDom P3 dTail ⋆ R)) mS) :
    CaPolyStep st stS ar arS ∧
    ar.Conserves arS dF (fun a => dF a ∨ dArr a ∨ dSlot' a ∨ dTail a ∨ dRadA a ∨ dXsq1 a) ∧
    (CaCtxCoreAt L ctx stS arS cs 1 0 ⋆
      WithDom (CaFieldFullAt stS f (.mpoly es [] false 1 [])) dF ⋆
      MemDom (fun a => dArr a ∨ dSlot' a ∨ dTail a ∨ dRadA a ∨ dXsq1 a) ⋆ R) mS := by
  have hMF := sep_mono (P' := FP stS) (fun _ h => hMonoP stA stS _ hStepS.2.1 h)
    (fperm% hmS : (FP stA ⋆ _) mS)
  have hCS := hReP stS arS _ mS (fperm% hMF)
  have hCSm := withDom_mono_pred (P' := CaFieldFullAt stS f (.mpoly es [] false 1 []))
    (fun _ h => CaFieldFullAt.mono hStepS.2.1 h)
    (fperm% hCS : (WithDom (CaFieldFullAt stA f _) dF ⋆ _) mS)
  have hM := ca_withDom5_to_memDom (d1 := dArr) (d2 := dSlot') (d3 := dTail) (d4 := dRadA)
    (d5 := dXsq1) (m := mS) (fperm% hCSm)
  exact ⟨⟨hStepS.1, PoolState.Extends.trans hStep0Fx.2.1 hStepS.2.1, hStepS.2.2.1,
      ArenaState.Extends.trans hStep0Fx.2.2.2 hStepS.2.2.2⟩,
    ib_cons_split5 hStep0Fx.2.2.2 hStepS.2.2.2 hStepS.2.2.1 hCons0Fx hdGSp hConsS, fperm% hM⟩

private theorem ca_ideal_qqbar_lc_sub1 {n : Nat} (h2 : 2 ≤ n) (h58 : n < 2 ^ 58) :
    (BitVec.ofNat 64 n - (1 : BitVec 64)) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (n - 1)) := by
  have hn64 : n < 2 ^ 64 := Nat.lt_trans h58 (by decide)
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  rw [show (8 : BitVec 64) = 8#64 from rfl, ← bv64_mul_nat_ofNat 8 (n - 1)]
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [show (1 : BitVec 64) = 1#64 from rfl,
    fk_sub1_tn (hn.symm ▸ Nat.lt_of_lt_of_le (by decide) h2), hn,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn64)]

private theorem ca_ideal_exit_fld_wf {L : CaCtxLayout} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} (hwf : cs.Wf L) (hesIn : ∀ i ∈ es, i < cs.exts.length)
    (hesPos : 0 < es.length) (hes24 : es.length < 2 ^ 24) (hesNodup : es.Nodup)
    (hIdOk : CaIdealOk cs es ideal) :
    (CaFieldEntry.mpoly es ideal false 1 []).Wf cs.exts := by
  refine ⟨⟨fun e he => ?_, fun g hg => (hIdOk g hg).2.2.2.2⟩,
    hesIn, hes24, fun g hg => let h := hIdOk g hg; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun _ => rfl, (fun h => by cases h), hesPos, hesNodup⟩
  simp only [CaFieldEntry.toRef, Bool.false_eq_true, ↓reduceIte, List.mem_map] at he
  obtain ⟨i, hi, rfl⟩ := he
  have hilt := hesIn i hi
  rw [List.getElem?_eq_getElem hilt]; exact (hwf.2.2.2.2.2.1 i hilt).1

private theorem ca_ideal_env_k {cs : CaCtxState} {es : List Nat} {k : Nat}
    (hklt : k < es.length) (heiLt : es[k]'hklt < cs.exts.length) :
    ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env k =
      (cs.exts[es[k]'hklt]'heiLt).kind.denote := by
  simp only [CaFieldRef.env, CaFieldEntry.toRef, Bool.false_eq_true, ↓reduceIte,
    List.getElem?_map, List.getElem?_eq_getElem hklt, List.getElem?_eq_getElem heiLt,
    Option.map_some]

private theorem ca_ideal_sqrt_oom_reg40 {L : CaCtxLayout} {ctx f p : BitVec 64} {st stL : PoolState}
    {ar arL : ArenaState} {cs : CaCtxState} {es : List Nat} {dF dG : BitVec 64 → Prop}
    {Pg R : Mem 64 → Prop} {m : Mem 64}
    (hStepL : CaPolyStep st stL ar arL) (har1 : (arL.bump 40).Wf) (hER1 : arL.Extends (arL.bump 40))
    (hCons : ar.Conserves (arL.bump 40) dF (fun a => dF a ∨ dG a ∨ inRange p 40 a))
    (hm : (CaCtxCoreAt L ctx stL (arL.bump 40) cs 1 0 ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      WithDom Pg dG ⋆ region p 40 ⋆ R) m) :
    CaPolyStep st stL ar (arL.bump 40) ∧
    ar.Conserves (arL.bump 40) dF (fun a => dF a ∨ dG a ∨ inRange p 40 a) ∧
    (CaCtxCoreAt L ctx stL (arL.bump 40) cs 1 0 ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      MemDom (fun a => dG a ∨ inRange p 40 a) ⋆ R) m := by
  have hM := ca_withDom_reg40_to_memDom (d1 := dG) (m := m) (fperm% hm)
  exact ⟨⟨hStepL.1, hStepL.2.1, har1, ArenaState.Extends.trans hStepL.2.2.2 hER1⟩, hCons,
    fperm% hM⟩

private theorem ca_ideal_sqrt_r2_prep {L : CaCtxLayout} {ctx f gens rad xsq : BitVec 64}
    {st stL : PoolState} {ar arL : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {k aidx : Nat} {argElem : CaElemRef}
    {dF dG : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR2 : Mem 64}
    (hklt : k < es.length) (heiLt : es[k]'hklt < cs.exts.length)
    (haIdx : (cs.exts[es[k]'hklt]'heiLt).argIdx = some aidx)
    (haLt : aidx < cs.args.length) (hgetA : cs.args[aidx]? = some argElem)
    (hStepL : CaPolyStep st stL ar arL) (hConsR1 : ar.Conserves (arL.bump 40) dF
      (fun a => dF a ∨ dG a ∨ inRange rad 40 a))
    (hER1 : arL.Extends (arL.bump 40)) (harR2 : ((arL.bump 40).bump 40).Wf)
    (hER2 : (arL.bump 40).Extends ((arL.bump 40).bump 40))
    (hxsqEq : xsq = (arL.bump 40).bufPtr + BitVec.ofNat 64 (arL.bump 40).top)
    (hCtxR2 : (CaCtxCoreAt L ctx stL ((arL.bump 40).bump 40) cs 1 0 ⋆ region rad 40 ⋆
      region xsq 40 ⋆ WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length))
          (40 * (es.length - ideal.length))) dG ⋆ R) mR2) :
    CaPolyStep st stL ar ((arL.bump 40).bump 40) ∧
    ar.Conserves ((arL.bump 40).bump 40) dF
      (fun a => dF a ∨ dG a ∨ inRange rad 40 a ∨ inRange xsq 40 a) ∧
    loadVal mR2 i64 (ctx + 72#64) = some L.argsPtr ∧
    loadVal mR2 i64 (L.extsPtr + BitVec.ofNat 64 (224 * es[k]'hklt) + 16#64) =
      some (BitVec.ofNat 64 aidx) ∧
    (CaCtxCoreAt L ctx stL ((arL.bump 40).bump 40) cs 1 0 ⋆
      WithDom (FmpzMpolyInitSlot rad) (inRange rad 40) ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L stL cs (L.argsPtr + BitVec.ofNat 64 aidx * (144 : BitVec 64)) argElem
        (WithDom (region xsq 40) (inRange xsq 40) ⋆
          (WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
            region (gens + BitVec.ofNat 64 (40 * ideal.length))
              (40 * (es.length - ideal.length))) dG ⋆ R))) mR2 := by
  have hStepR2 : CaPolyStep st stL ar ((arL.bump 40).bump 40) :=
    ⟨hStepL.1, hStepL.2.1, harR2,
     ArenaState.Extends.trans hStepL.2.2.2 (ArenaState.Extends.trans hER1 hER2)⟩
  have hConsR2 : ar.Conserves ((arL.bump 40).bump 40) dF
      (fun a => dF a ∨ dG a ∨ inRange rad 40 a ∨ inRange xsq 40 a) := by
    have hc := ca_conserves_bump_add (ArenaState.Extends.trans hStepL.2.2.2 hER1) harR2 hConsR1
    rw [← hxsqEq] at hc
    exact ca_conserves_iff hc fun _ => ⟨fun h => h.elim (fun h1 => h1.elim Or.inl
        (fun h2 => h2.elim (fun hg => Or.inr (Or.inl hg)) (fun hr => Or.inr (Or.inr (Or.inl hr)))))
      (fun hx => Or.inr (Or.inr (Or.inr hx))),
      fun h => h.elim (fun hf => Or.inl (Or.inl hf)) (fun h1 => h1.elim
        (fun hg => Or.inl (Or.inr (Or.inl hg))) (fun h2 => h2.elim
          (fun hr => Or.inl (Or.inr (Or.inr hr))) Or.inr))⟩
  have hArgPre := ca_ideal_arg_pre (rad := rad) (xsq := xsq)
    (R0 := WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
      region (gens + BitVec.ofNat 64 (40 * ideal.length))
        (40 * (es.length - ideal.length))) dG ⋆ R)
    (m := mR2) haLt hgetA (fperm% hCtxR2)
  have hldEArgR2 : loadVal mR2 i64 (L.extsPtr + BitVec.ofNat 64 (224 * es[k]'hklt) + 16#64) =
      some (BitVec.ofNat 64 aidx) := by
    have h := (caCtxCoreAt_load_ext_info heiLt
      (fperm% hCtxR2 : (CaCtxCoreAt L ctx stL _ cs 1 0 ⋆ _) mR2)).2
    rw [haIdx] at h; exact h
  exact ⟨hStepR2, hConsR2, caCtxCoreAt_load_args_ib (fperm% hCtxR2), hldEArgR2, hArgPre⟩

private theorem ca_ideal_sqrt_fit_ok {L : CaCtxLayout} {ctx f gens xsq rad cX eX : BitVec 64}
    {st stA : PoolState} {ar arA arFx : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {radP : FmpzMpoly} {alX : Nat} {csX : List (BitVec 64)}
    {esX : List (BitVec 32)} {dF dG dRadA dXsq1 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mX2 : Mem 64} (hAl1 : 1 ≤ alX) (hAl28 : alX < 2 ^ 28) (hes24 : es.length < 2 ^ 24)
    (hcsXLen : csX.length = alX) (hesXLen : esX.length = alX * es.length)
    (hStep0A : CaPolyStep st stA ar arA) (harFx : arFx.Wf) (hEFx : arA.Extends arFx)
    (hCons0A : ar.Conserves arA dF (fun a => dF a ∨ dG a ∨ dRadA a ∨ inRange xsq 40 a))
    (hConsFx : arA.Conserves arFx (inRange xsq 40) dXsq1)
    (hCtxX2W : (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆
      WithDom (cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆ cell64 (xsq + 16#64) 0#64 ⋆
        cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆
        cell64 (xsq + 32#64) (BitVec.ofNat 64 es.length) ⋆
        array64 cX csX ⋆ array (t := i32) eX esX) dXsq1 ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
      WithDom (FmpzMpolyArrayAt stA gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length))
          (40 * (es.length - ideal.length))) dG ⋆ R) mX2) :
    CaPolyStep st stA ar arFx ∧
    ar.Conserves arFx dF (fun a => dF a ∨ dG a ∨ dRadA a ∨ dXsq1 a) ∧
    4 * (alX * es.length) ≤ 2 ^ 64 ∧
    (∀ a, dXsq1 a ↔ inRange xsq 40 a ∨ inRange cX (8 * alX) a ∨
      inRange eX (4 * (alX * es.length)) a) ∧
    loadVal mX2 i64 xsq = some cX ∧ storeOk mX2 i64 cX ∧
    (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆
      (cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆ cell64 (xsq + 16#64) 0#64 ⋆
       cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆
       cell64 (xsq + 32#64) (BitVec.ofNat 64 es.length) ⋆
       array64 cX (csX.set 0 3#64) ⋆ array (t := i32) eX esX) ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
      WithDom (FmpzMpolyArrayAt stA gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length))
          (40 * (es.length - ideal.length))) dG ⋆ R) (storeMem mX2 i64 cX 3#64) := by
  have hStep0Fx : CaPolyStep st stA ar arFx :=
    ⟨hStep0A.1, hStep0A.2.1, harFx, ArenaState.Extends.trans hStep0A.2.2.2 hEFx⟩
  have hCons0Fx := ib_cons_swap_last hStep0A.2.2.2 hEFx harFx hCons0A hConsFx
  obtain ⟨hesXFit, hDomX1, hCtxX2F⟩ := ca_ideal_xsq_buf_unpack (mX2 := mX2) hAl28 hes24
    hcsXLen hesXLen (fperm% hCtxX2W)
  obtain ⟨okCx0, hStCx0⟩ := store_array64 3#64 (i := 0)
    (Nat.lt_of_lt_of_le (by decide) (hcsXLen ▸ hAl1))
    (fperm% hCtxX2F : (array64 cX csX ⋆ _) mX2)
  rw [show cX + BitVec.ofNat 64 (8 * 0) = cX by simp] at okCx0 hStCx0
  exact ⟨hStep0Fx, hCons0Fx, hesXFit, hDomX1, loadVal_cell64 (fperm% hCtxX2F),
    okCx0, fperm% hStCx0⟩

private theorem ca_ideal_fit_oom_pack {L : CaCtxLayout} {ctx f xsq : BitVec 64}
    {st stA : PoolState} {ar arA arFx : ArenaState} {cs : CaCtxState} {es : List Nat}
    {dF dG dRadA dXsq1 : BitVec 64 → Prop} {P1 P2 P3 R : Mem 64 → Prop} {mX2 : Mem 64}
    (hStep0A : CaPolyStep st stA ar arA) (harFx : arFx.Wf) (hEFx : arA.Extends arFx)
    (hCons0A : ar.Conserves arA dF (fun a => dF a ∨ dG a ∨ dRadA a ∨ inRange xsq 40 a))
    (hConsFx : arA.Conserves arFx (inRange xsq 40) dXsq1)
    (hC : (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆ WithDom P3 dXsq1 ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      WithDom P2 dRadA ⋆ WithDom P1 dG ⋆ R) mX2) :
    CaPolyStep st stA ar arFx ∧
    ar.Conserves arFx dF (fun a => dF a ∨ dG a ∨ dRadA a ∨ dXsq1 a) ∧
    (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      MemDom (fun a => dG a ∨ dRadA a ∨ dXsq1 a) ⋆ R) mX2 := by
  have hM := ca_withDom3_to_memDom (d1 := dG) (d2 := dRadA) (d3 := dXsq1) (m := mX2)
    (fperm% hC)
  exact ⟨⟨hStep0A.1, hStep0A.2.1, harFx, ArenaState.Extends.trans hStep0A.2.2.2 hEFx⟩,
    ib_cons_swap_last hStep0A.2.2.2 hEFx harFx hCons0A hConsFx, fperm% hM⟩

private theorem ca_ideal_qqbar_post_ok {L : CaCtxLayout} {ctx f gens glen : BitVec 64}
    {st stL : PoolState} {ar arL arP : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {P : FmpzPoly} {z : CComplex} {dstP : FmpzMpoly} {k : Nat}
    {dF dG dArr dSlot dSlot' dTail : BitVec 64 → Prop} {R : Mem 64 → Prop} {mP : Mem 64}
    (hklt : k < es.length) (heiLt : es[k]'hklt < cs.exts.length)
    (hkE : (cs.exts[es[k]'hklt]'heiLt).kind = .qqbar P z)
    (hPev : evalZPolyC P z = (0, 0)) (hPlen2 : 2 ≤ P.length) (hLead1 : polyLastD P 0 = 1)
    (hgle : glen.toNat ≤ k) (hIdLen : ideal.length = glen.toNat) (hes24 : es.length < 2 ^ 24)
    (hStepL : CaPolyStep st stL ar arL) (harP : arP.Wf) (hEP : arL.Extends arP)
    (hIdOk : CaIdealOk cs es ideal) (hConsL : ar.Conserves arL dF (fun a => dF a ∨ dG a))
    (hdGSp : ∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a) (hConsP : arL.Conserves arP dSlot dSlot')
    (hNvP : dstP.nvars = es.length)
    (hEvP : ∀ env, evalMpolyC dstP env = evalZPolyC P (env k))
    (hHeadP : ∀ t, dstP.terms.head? = some t → P ≠ [] → t.coeff = polyLastD P 0)
    (hmP : (CaCtxCoreAt L ctx stL arP cs 1 0 ⋆
      WithDom (FmpzMpolyAt stL (gens + glen * (40 : BitVec 64)) dstP) dSlot' ⋆
      (WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
       WithDom (FmpzMpolyArrayAt stL gens ideal) dArr ⋆
       WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
         (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R)) mP) :
    CaIdealStepPost L ctx f gens st ar cs es dF R (k + 1) (glen + 1#64) mP := by
  have hGaddr : gens + glen * (40 : BitVec 64) = gens + BitVec.ofNat 64 (40 * ideal.length) := by
    rw [hIdLen, show (40 : BitVec 64) = 40#64 from rfl, ← bv64_mul_nat_ofNat 40 glen.toNat,
      bv64_ofNat_toNat_eq]
  rw [hGaddr] at hmP
  exact ca_ideal_step_accept (dArr := dArr) (dSlot' := dSlot') (dTail := dTail) hklt hgle hIdLen
    hes24 ⟨hStepL.1, hStepL.2.1, harP, ArenaState.Extends.trans hStepL.2.2.2 hEP⟩ hIdOk hNvP
    (fun t ht => by
      have hPne : P ≠ [] := by intro h; rw [h] at hPlen2; simp at hPlen2
      rw [hHeadP t ht hPne, hLead1])
    (by rw [hEvP, ca_ideal_env_k hklt heiLt, hkE]; exact hPev)
    (ib_cons_split3 hStepL.2.2.2 hEP harP hConsL hdGSp hConsP)
    (fperm% hmP)

private theorem ca_ideal_qqbar_oom_pack {L : CaCtxLayout} {ctx f : BitVec 64}
    {st stL : PoolState} {ar arL arP : ArenaState} {cs : CaCtxState} {es : List Nat}
    {dF dG dArr dSlot dSlot' dTail : BitVec 64 → Prop} {P1 P2 P3 R : Mem 64 → Prop} {mP : Mem 64}
    (hStepL : CaPolyStep st stL ar arL) (harP : arP.Wf) (hEP : arL.Extends arP)
    (hConsL : ar.Conserves arL dF (fun a => dF a ∨ dG a))
    (hdGSp : ∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a) (hConsP : arL.Conserves arP dSlot dSlot')
    (hmP : (CaCtxCoreAt L ctx stL arP cs 1 0 ⋆ WithDom P2 dSlot' ⋆
      (WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
       WithDom P1 dArr ⋆ WithDom P3 dTail ⋆ R)) mP) :
    CaPolyStep st stL ar arP ∧
    ar.Conserves arP dF (fun a => dF a ∨ dArr a ∨ dSlot' a ∨ dTail a) ∧
    (CaCtxCoreAt L ctx stL arP cs 1 0 ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      MemDom (fun a => dArr a ∨ dSlot' a ∨ dTail a) ⋆ R) mP := by
  have hM := ca_withDom3_to_memDom (d1 := dArr) (d2 := dSlot') (d3 := dTail) (m := mP)
    (fperm% hmP)
  exact ⟨⟨hStepL.1, hStepL.2.1, harP, ArenaState.Extends.trans hStepL.2.2.2 hEP⟩,
    ib_cons_split3 hStepL.2.2.2 hEP harP hConsL hdGSp hConsP, fperm% hM⟩

private theorem ca_ideal_sqrt_arg_ok_prep {L : CaCtxLayout} {ctx f gens rad xsq : BitVec 64}
    {st stL stA : PoolState} {ar arL arA : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {radP : FmpzMpoly} {dF dG dRadA : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hStepL : CaPolyStep st stL ar arL) (hStepR2 : CaPolyStep st stL ar ((arL.bump 40).bump 40))
    (hStepA : CaPolyStep stL stA ((arL.bump 40).bump 40) arA)
    (hConsR2 : ar.Conserves ((arL.bump 40).bump 40) dF
      (fun a => dF a ∨ dG a ∨ inRange rad 40 a ∨ inRange xsq 40 a))
    (hConsA : ((arL.bump 40).bump 40).Conserves arA (inRange rad 40) dRadA)
    (hmA : (CaCtxCoreAt L ctx stA arA cs 1 0 ⋆ WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      (WithDom (region xsq 40) (inRange xsq 40) ⋆
        (WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
          region (gens + BitVec.ofNat 64 (40 * ideal.length))
            (40 * (es.length - ideal.length))) dG ⋆ R))) mA) :
    let m5 := storeMem (storeMem (storeMem (storeMem (storeMem mA i64 xsq 0#64)
      i64 (xsq + 8#64) 0#64) i64 (xsq + 16#64) 0#64) i64 (xsq + 24#64) 0#64)
      i64 (xsq + 32#64) (BitVec.ofNat 64 es.length)
    CaPolyStep st stA ar arA ∧
    ar.Conserves arA dF (fun a => dF a ∨ dG a ∨ dRadA a ∨ inRange xsq 40 a) ∧
    storeOk mA i64 xsq ∧ storeOk (storeMem mA i64 xsq 0#64) i64 (xsq + 8#64) ∧
    storeOk (storeMem (storeMem mA i64 xsq 0#64) i64 (xsq + 8#64) 0#64) i64 (xsq + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem mA i64 xsq 0#64) i64 (xsq + 8#64) 0#64)
      i64 (xsq + 16#64) 0#64) i64 (xsq + 24#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem mA i64 xsq 0#64) i64 (xsq + 8#64) 0#64)
      i64 (xsq + 16#64) 0#64) i64 (xsq + 24#64) 0#64) i64 (xsq + 32#64) ∧
    ∃ FAx : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr arA ⋆
        WithDom (fun m0 => ∃ c e : BitVec 64,
          (cell64 xsq c ⋆ cell64 (xsq + 8#64) e ⋆ cell64 (xsq + 16#64) 0#64 ⋆
           cell64 (xsq + 24#64) 0#64 ⋆ cell64 (xsq + 32#64) (BitVec.ofNat 64 es.length)) m0)
          (inRange xsq 40) ⋆
        (FAx ⋆ WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
         WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
         WithDom (FmpzMpolyArrayAt stA gens ideal ⋆
           region (gens + BitVec.ofNat 64 (40 * ideal.length))
             (40 * (es.length - ideal.length))) dG ⋆ R)) m5 ∧
      (∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ FAx ⋆ R') m' →
        (CaCtxCoreAt L ctx stA ar' cs 1 0 ⋆ R') m') := by
  dsimp only
  have hStep0A : CaPolyStep st stA ar arA :=
    ⟨hStepA.1, PoolState.Extends.trans hStepL.2.1 hStepA.2.1,
     hStepA.2.2.1, ArenaState.Extends.trans hStepR2.2.2.2 hStepA.2.2.2⟩
  have hCons0A := ib_cons_swap_mid hStepR2.2.2.2 hStepA.2.2.2 hStepA.2.2.1 hConsR2 hConsA
  have hmAm := withDom_mono_pred
    (P' := FmpzMpolyArrayAt stA gens ideal ⋆
      region (gens + BitVec.ofNat 64 (40 * ideal.length)) (40 * (es.length - ideal.length)))
    (fun _ hx => sep_mono (fun _ h => fmpzMpolyArrayAt_mono hStepA.2.1 h) hx)
    (fperm% hmA : (WithDom _ dG ⋆ _) mA)
  obtain ⟨ox0, ox1, ox2, ox3, ox4, FAx, hSpAx, hReAx⟩ :=
    ca_ideal_xsq_init_prep (nv := es.length) (mA := mA) (fperm% hmAm)
  exact ⟨hStep0A, hCons0A, ox0, ox1, ox2, ox3, ox4, FAx, fperm% hSpAx, hReAx⟩

private theorem ca_ideal_xsq_sub_prep {L : CaCtxLayout} {ctx f gens glen xsq rad cX eX : BitVec 64}
    {stA : PoolState} {arFx : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {radP : FmpzMpoly} {k alX : Nat} {csX : List (BitVec 64)}
    {esV : List (BitVec 32)} {dF dG dRadA dXsq1 : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mv : Mem 64}
    (hklt : k < es.length) (hlt : ideal.length < es.length) (hIdLen : ideal.length = glen.toNat)
    (hes24 : es.length < 2 ^ 24) (hAl1 : 1 ≤ alX) (hAl28 : alX < 2 ^ 28)
    (hcsXLen : csX.length = alX) (hesVLen : esV.length = alX * es.length)
    (hesXFit : 4 * (alX * es.length) ≤ 2 ^ 64)
    (hRowV : ∀ (j : Nat) (_ : j < es.length) (h1 : j < esV.length),
      esV[j]'h1 = BitVec.ofNat 32 (if j = k then 2 else 0))
    (hDomX1 : ∀ a, dXsq1 a ↔ inRange xsq 40 a ∨ inRange cX (8 * alX) a ∨
      inRange eX (4 * (alX * es.length)) a)
    (hmv : (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆
      (cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆ cell64 (xsq + 16#64) 0#64 ⋆
       cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆
       cell64 (xsq + 32#64) (BitVec.ofNat 64 es.length) ⋆
       array64 cX (csX.set 0 3#64) ⋆ array (t := i32) eX esV) ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
      WithDom (FmpzMpolyArrayAt stA gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length))
          (40 * (es.length - ideal.length))) dG ⋆ R) mv) :
    let mX3 := storeMem mv i64 (xsq + 16#64) 1#64
    let gPtr := gens + BitVec.ofNat 64 (40 * ideal.length)
    let m5 := storeMem (storeMem (storeMem (storeMem (storeMem mX3 i64 gPtr 0#64)
      i64 (gPtr + 8#64) 0#64) i64 (gPtr + 16#64) 0#64) i64 (gPtr + 24#64) 0#64)
      i64 (gPtr + 32#64) (BitVec.ofNat 64 es.length)
    gens + glen * (40 : BitVec 64) = gPtr ∧
    storeOk mv i64 (xsq + 16#64) ∧ storeOk mX3 i64 gPtr ∧
    storeOk (storeMem mX3 i64 gPtr 0#64) i64 (gPtr + 8#64) ∧
    storeOk (storeMem (storeMem mX3 i64 gPtr 0#64) i64 (gPtr + 8#64) 0#64) i64 (gPtr + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem mX3 i64 gPtr 0#64) i64 (gPtr + 8#64) 0#64)
      i64 (gPtr + 16#64) 0#64) i64 (gPtr + 24#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem mX3 i64 gPtr 0#64) i64 (gPtr + 8#64) 0#64)
      i64 (gPtr + 16#64) 0#64) i64 (gPtr + 24#64) 0#64) i64 (gPtr + 32#64) ∧
    loadVal m5 i64 ctx = some L.polyPtr ∧
    ∃ (dArr dSlot dTail : BitVec 64 → Prop) (FP : PoolState → Mem 64 → Prop),
      (∀ a, dG a ↔ dArr a ∨ dSlot a ∨ dTail a) ∧
      (∀ s1 s2 m0, s1.Extends s2 → FP s1 m0 → FP s2 m0) ∧
      (∀ s' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr s' ar' ⋆ FP s' ⋆ R') m' →
        (CaCtxCoreAt L ctx s' ar' cs 1 0 ⋆ R') m') ∧
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stA arFx ⋆
        WithDom (if gPtr = xsq then FmpzMpolyAt stA gPtr
            ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩
          else FmpzMpolySlot gPtr) dSlot ⋆
        (fun mR => (gPtr ≠ xsq → FmpzMpolyReads stA mR xsq
            ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩) ∧
          FmpzMpolyReads stA mR rad radP ∧
          (FP stA ⋆ WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
           WithDom (FmpzMpolyAt stA xsq
             ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k then 2 else 0⟩]⟩)
             dXsq1 ⋆
           WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
           WithDom (FmpzMpolyArrayAt stA gens ideal) dArr ⋆
           WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
             (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) mR)) m5 := by
  dsimp only
  have hGaddr : gens + glen * (40 : BitVec 64) = gens + BitVec.ofNat 64 (40 * ideal.length) := by
    rw [hIdLen, show (40 : BitVec 64) = 40#64 from rfl, ← bv64_mul_nat_ofNat 40 glen.toNat,
      bv64_ofNat_toNat_eq]
  obtain ⟨okXl, hStXl⟩ := store_cell64 1#64
    (fperm% hmv : (cell64 (xsq + 16#64) 0#64 ⋆ _) mv)
  let mX3 := storeMem mv i64 (xsq + 16#64) 1#64
  have hXsqAt := ca_ideal_xsq_to_at (st := stA) (cs := csX.set 0 3#64) (m := mX3) hklt hAl1
    (Nat.lt_trans hAl28 (by decide)) (by rw [List.length_set, hcsXLen]) hesVLen hesXFit
    (List.getElem_set_self (i := 0)
      (by rw [List.length_set, hcsXLen]; exact Nat.lt_of_lt_of_le (by decide) hAl1))
    hRowV hDomX1 (by dsimp only [mX3]; fperm hStXl)
  obtain ⟨og0, og1, og2, og3, og4, hldPoly5, dArr, dSlot, dTail, FP, hdGSp, hMonoP, hReP,
    hSubPre⟩ := ca_ideal_sub_prep (ideal := ideal) (mX3 := mX3) hlt hes24
    (fperm% hXsqAt)
  exact ⟨hGaddr, okXl, og0, og1, og2, og3, og4, hldPoly5, dArr, dSlot, dTail, FP, hdGSp, hMonoP,
    hReP, hSubPre⟩

private theorem ca_ideal_sub_accept_step {L : CaCtxLayout} {ctx f gens glen : BitVec 64}
    {st stS : PoolState} {ar arS1 : ArenaState} {cs : CaCtxState} {es : List Nat}
    {ideal : List FmpzMpoly} {radP subP : FmpzMpoly} {k : Nat} {zArg : CComplex}
    {dF dArr dSlot' dTail : BitVec 64 → Prop} {R : Mem 64 → Prop} {mS : Mem 64}
    (hklt : k < es.length) (heiLt : es[k]'hklt < cs.exts.length)
    (hkE : (cs.exts[es[k]'hklt]'heiLt).kind = .sqrtOf zArg)
    (hgle : glen.toNat ≤ k) (hIdLen : ideal.length = glen.toNat) (hes24 : es.length < 2 ^ 24)
    (hStep0S1 : CaPolyStep st stS ar arS1) (hIdOk : CaIdealOk cs es ideal)
    (hSubNv : subP.nvars = es.length) (hSubPos : 0 < subP.terms.length)
    (hLead1 : (subP.terms[0]'hSubPos).coeff = 1)
    (hSubEv : ∀ env, evalMpolyC subP env = CComplex.cSub
      (evalMpolyC ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length =>
        if j.1 = k then 2 else 0⟩]⟩ env) (evalMpolyC radP env))
    (hRadEv : evalMpolyC radP ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env = zArg)
    (hConsS1 : ar.Conserves arS1 dF (fun a => dF a ∨ dArr a ∨ dSlot' a ∨ dTail a))
    (hCS1 : (CaCtxCoreAt L ctx stS arS1 cs 1 0 ⋆
      WithDom (CaFieldFullAt stS f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyArrayAt stS gens ideal) dArr ⋆
      WithDom (FmpzMpolyAt stS (gens + BitVec.ofNat 64 (40 * ideal.length)) subP) dSlot' ⋆
      WithDom (region (gens + BitVec.ofNat 64 (40 * (ideal.length + 1)))
        (40 * (es.length - (ideal.length + 1)))) dTail ⋆ R) mS) :
    CaIdealStepPost L ctx f gens st ar cs es dF R (k + 1) (glen + 1#64) mS :=
  ca_ideal_step_accept hklt hgle hIdLen hes24 hStep0S1 hIdOk hSubNv
    (fun t ht => by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hSubPos, Option.some.injEq] at ht
      subst ht; exact hLead1)
    (by rw [hSubEv]
        exact evalMpolyC_xsq_sub_rad hklt
          (by rw [ca_ideal_env_k hklt heiLt, hkE]; rfl) hRadEv)
    hConsS1 hCS1

private c0_subexpr! ibSqrtSub from ca_field_build_ideal_algebraic_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT,
   to_group 1, entry, to_group 1, body 0]

private c0_subexpr_slice! ibMainSlice from ca_field_build_ideal_algebraic_body at []
  cut [kSqrt at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1, body 0, to_jnz 1, jnzT,
                 to_group 1, entry, to_group 1, body 0]]

private c0_subexpr! ibXsqSub from ibSqrtSub at
  [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, entry, to_jnz 1, jnzT]

private c0_subexpr_slice! ibSqrtSlice from ibSqrtSub at []
  cut [kXsq at [to_group 1, entry, to_jnz 1, jnzT, to_jnz 1, jnzT, to_jnz 1, jnzF, to_jnz 1, jnzF,
                to_group 1, entry, to_jnz 1, jnzT]]

private def IbRetOom (L : CaCtxLayout) (ctx f : BitVec 64) (st : PoolState) (ar : ArenaState)
    (cs : CaCtxState) (es : List Nat) (dF : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (stL : PoolState) (arCur : ArenaState) (dExtra : BitVec 64 → Prop) (m' : Mem 64),
    CaPolyStep st stL ar arCur → ar.Conserves arCur dF (fun a => dF a ∨ dExtra a) →
    (CaCtxCoreAt L ctx stL arCur cs 1 0 ⋆
     WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆ MemDom dExtra ⋆ R) m' →
    Q (0#64, ()) m'

private theorem ca_ideal_xsq_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx f gens glen k rad xsq : BitVec 64} {st stL stA : PoolState}
    {ar arL arA : ArenaState} {cs : CaCtxState} {es : List Nat} {ideal : List FmpzMpoly}
    {radP : FmpzMpoly} {zArg : CComplex} {dF dG dRadA : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {mA : Mem 64} {Jsa : Cont [i64]}
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" CaDeps.fmpzMpolySubSpec)
    (hklt : k.toNat < es.length) (heiLt : es[k.toNat]'hklt < cs.exts.length)
    (hkE : (cs.exts[es[k.toNat]'hklt]'heiLt).kind = .sqrtOf zArg)
    (hgle : glen.toNat ≤ k.toNat) (hIdLen : ideal.length = glen.toNat) (hes24 : es.length < 2 ^ 24)
    (hesNat : (BitVec.ofNat 64 es.length).toNat = es.length)
    (hStepL : CaPolyStep st stL ar arL) (hStepR2 : CaPolyStep st stL ar ((arL.bump 40).bump 40))
    (hStepA : CaPolyStep stL stA ((arL.bump 40).bump 40) arA) (hIdOk : CaIdealOk cs es ideal)
    (hConsR2 : ar.Conserves ((arL.bump 40).bump 40) dF
      (fun a => dF a ∨ dG a ∨ inRange rad 40 a ∨ inRange xsq 40 a))
    (hConsA : ((arL.bump 40).bump 40).Conserves arA (inRange rad 40) dRadA)
    (hRadNv : radP.nvars = es.length)
    (hRadEv : evalMpolyC radP ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env = zArg)
    (hRetOom : IbRetOom L ctx f st ar cs es dF R Q)
    (hJsa : ∀ g' m0, CaIdealStepPost L ctx f gens st ar cs es dF R (k.toNat + 1) g' m0 →
      Jsa (g', ()) m0)
    (hmA : (CaCtxCoreAt L ctx stA arA cs 1 0 ⋆ WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
      WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
      (WithDom (region xsq 40) (inRange xsq 40) ⋆
        (WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
          region (gens + BitVec.ofNat 64 (40 * ideal.length))
            (40 * (es.length - ideal.length))) dG ⋆ R))) mA) :
    wp Γ Q X (ibXsqSub ctx L.arenaPtr L.poolPtr (BitVec.ofNat 64 es.length) gens glen k rad xsq
      (Jsa, ())) mA := by
  unfold ibXsqSub
  obtain ⟨hStep0A, hCons0A, ox0, ox1, ox2, ox3, ox4, FAx, hSpAx, hReAx⟩ :=
    ca_ideal_sqrt_arg_ok_prep hStepL hStepR2 hStepA hConsR2 hConsA hmA
  fsteps_straight; refine wp_st_imm ox0 ?_; fsteps_straight; refine wp_st_imm ox1 ?_
  fsteps_straight; refine wp_st_imm ox2 ?_; fsteps_straight; refine wp_st_imm ox3 ?_
  fsteps_straight; refine wp_st ox4 ?_; fsteps_straight
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨arA, es.length, inRange xsq 40, FAx ⋆
    WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
    WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆ WithDom _ dG ⋆ R,
    hStepA.2.2.1, hes24, fperm% hSpAx,
    fun rcFx arFx dXsq1 cX eX alX csX esX mX2 hrcFx harFx hEFx hConsFx => ?_⟩
  dsimp only; refine ⟨fun h1fx hAl1X hAl28X hcsXLen hesXLen hmX2 => ?_, fun h0fx hmX2 => ?_⟩
  · subst h1fx; fbranch hbadfx _hfx; · exact absurd hbadfx (by decide)
    rw [show (1 : BitVec 64).toNat = 1 from rfl] at hAl1X
    have hCtxX2W := hReAx arFx (WithDom (cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆
        cell64 (xsq + 16#64) 0#64 ⋆ cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆
        cell64 (xsq + 32#64) (BitVec.ofNat 64 es.length) ⋆
        array64 cX csX ⋆ array (t := i32) eX esX) dXsq1 ⋆
        WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
        WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆ WithDom _ dG ⋆ R) mX2 (fperm% hmX2)
    obtain ⟨hStep0Fx, hCons0Fx, hesXFit, hDomX1, hldCx, okCx0, hStCx0⟩ :=
      ca_ideal_sqrt_fit_ok (mX2 := mX2) hAl1X hAl28X hes24 hcsXLen hesXLen hStep0A harFx hEFx
        hCons0A hConsFx (fperm% hCtxX2W)
    let csX1 := csX.set 0 3#64; let mX2a := storeMem mX2 i64 cX 3#64
    refine wp_ld hldCx ?_; fsteps_straight; rw [show cX + (0 : BitVec 64) * 8 = cX by simp]
    refine wp_st_imm okCx0 ?_; fsteps_straight
    fwhile_vars (μ := fun v => es.length - v.toNat)
      (inv := fun v mv => v.toNat ≤ es.length ∧
        ∃ esV : List (BitVec 32), esV.length = alX * es.length ∧
        (∀ (j : Nat) (_ : j < v.toNat) (h1 : j < esV.length),
          esV[j]'h1 = BitVec.ofNat 32 (if j = k.toNat then 2 else 0)) ∧
        (CaCtxCoreAt L ctx stA arFx cs 1 0 ⋆
         (cell64 xsq cX ⋆ cell64 (xsq + 8#64) eX ⋆ cell64 (xsq + 16#64) 0#64 ⋆
          cell64 (xsq + 24#64) (BitVec.ofNat 64 alX) ⋆
          cell64 (xsq + 32#64) (BitVec.ofNat 64 es.length) ⋆
          array64 cX csX1 ⋆ array (t := i32) eX esV) ⋆
         WithDom (CaFieldFullAt stA f (.mpoly es [] false 1 [])) dF ⋆
         WithDom (FmpzMpolyAt stA rad radP) dRadA ⋆
         WithDom (FmpzMpolyArrayAt stA gens ideal ⋆
           region (gens + BitVec.ofNat 64 (40 * ideal.length))
             (40 * (es.length - ideal.length))) dG ⋆ R) mv)
    · rintro ⟨hvle, esV, hesVLen, hRowV, hmv⟩
      fbranch hvlt hvge
      · rw [hesNat] at hvlt
        obtain ⟨hv1, hvLtE, heAddr⟩ := ca_ideal_xsq_v_addrs (eX := eX) hvlt hes24 hAl1X hesVLen
        let wE : BitVec 32 := BitVec.ofNat 32 (if v.toNat = k.toNat then 2 else 0)
        fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmv)) ?_; fsteps_straight
        refine wp_join_state1 (t := i32) (α := BitVec 32) id (fun w32 m' => m' = mv ∧ w32 = wE)
          (fun _ w32 m' ⟨hmEq, hwEq⟩ => by
            subst m'; subst w32; dsimp only [id]; fsteps_straight
            obtain ⟨okEv, hStEv⟩ := store_array (t := i32) wE (by decide) hvLtE
              (fperm% hmv : (array (t := i32) eX esV ⋆ _) mv)
            rw [heAddr]; refine wp_st32 okEv ?_; fsteps_straight
            refine hBack (v + 1#64) _ (hv1.symm ▸ fk_sub_dec hvlt)
              ⟨hv1.symm ▸ hvlt, esV.set v.toNat wE, by simp [hesVLen], fun j hj h1 => ?_,
               fperm% hStEv⟩
            by_cases hjv : j = v.toNat
            · subst hjv; rw [List.getElem_set_self (by rw [List.length_set]; exact hvLtE)]
            · rw [List.getElem_set_ne (Ne.symm hjv)]
              exact hRowV j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (by rw [hv1] at hj; exact hj))
                hjv) (by simpa using h1))
          (fun Jv hJv => by
            fsteps_straight; fbranch hveq hvne <;> fsteps_straight
            · exact hJv 2#32 mv ⟨rfl, by
                have hvn : v.toNat = k.toNat := congrArg BitVec.toNat hveq
                dsimp only [wE]; simp only [hvn, ↓reduceIte]⟩
            · exact hJv 0#32 mv ⟨rfl, by
                have hvn : v.toNat ≠ k.toNat := fun h => hvne (BitVec.eq_of_toNat_eq h)
                dsimp only [wE]; simp only [hvn, ↓reduceIte]⟩)
      · rw [hesNat] at hvge
        obtain ⟨hGaddr, okXl, og0, og1, og2, og3, og4, hldPoly5, dArr, dSlot, dTail, FP, hdGSp,
          hMonoP, hReP, hSubPre⟩ := ca_ideal_xsq_sub_prep hklt
            (Nat.lt_of_le_of_lt (hIdLen.symm ▸ hgle) hklt) hIdLen hes24 hAl1X hAl28X hcsXLen
            hesVLen hesXFit (fun j hj h1 => hRowV j (Nat.lt_of_lt_of_le hj hvge) h1) hDomX1 hmv
        fsteps_straight; refine wp_st_imm okXl ?_; fsteps_straight; rw [hGaddr]
        refine wp_st_imm og0 ?_; fsteps_straight; rw [hGaddr]; refine wp_st_imm og1 ?_
        fsteps_straight; rw [hGaddr]; refine wp_st_imm og2 ?_; fsteps_straight; rw [hGaddr]
        refine wp_st_imm og3 ?_; fsteps_straight; rw [hGaddr]; refine wp_st og4 ?_
        fsteps_straight; refine wp_ld hldPoly5 ?_; fsteps_straight; rw [hGaddr]
        refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
        refine ⟨L.poolPtr, L.arenaPtr, stA, arFx,
          ⟨es.length, [⟨1, List.ofFn fun j : Fin es.length => if j.1 = k.toNat then 2 else 0⟩]⟩,
          radP, dSlot, _, hStepA.1, harFx, ib_lt24_64 hes24, hRadNv.symm, hSubPre,
          fun rcS stS arS dSlot' subP mS hrcS hStepS hConsS => ?_⟩
        dsimp only; refine ⟨fun h1s hSubNv hSubEv hmS => ?_, fun h0s hmS => ?_⟩
        · subst h1s; fbranch hbads _hs; · exact absurd hbads (by decide)
          obtain ⟨arS1, hStep0S1, hConsS1, hCS1⟩ :=
            ca_ideal_sub_post_retire hStep0Fx hStepS hCons0Fx hdGSp hConsS hMonoP hReP hmS
          obtain ⟨cSub, hsSub, hSub56, hhsSubLen, hSubDen, hldSubC, hldSubL, hldSub0⟩ :=
            ca_ideal_mpolyAt_load_head (m := mS) (fperm% (withDom_elim
              (fperm% hCS1 : (WithDom (FmpzMpolyAt stS _ subP) dSlot' ⋆ _) mS)))
          have hSubNat : (BitVec.ofNat 64 subP.terms.length).toNat = subP.terms.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hSub56 (by decide))]
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (CaIdealStepPost L ctx f gens st ar cs es dF R (k.toNat + 1))
            (fun _ g' m0 h => by dsimp only [Blocks.get_here, id]; exact hJsa g' m0 h)
            (fun Jsub hJsub => ?_)
          fsteps_straight; rw [hGaddr]; refine wp_ld hldSubL ?_; fsteps_straight
          fbranch hSubPos hSubZero
          · rw [hSubNat, show (0 : BitVec 64).toNat = 0 from rfl] at hSubPos
            have hSubHs : 0 < hsSub.length := hhsSubLen.symm ▸ hSubPos
            have hHeadDen : BigInt.Denotes stS (hsSub[0]'hSubHs) (subP.terms[0]'hSubPos).coeff := by
              have h := (bigIntListDenotes_getElem_ib hSubDen (by simp; exact hSubPos)).2
              simpa only [List.getElem_map] using h
            obtain ⟨FPs, hSpPs, _⟩ := caCtxCoreAt_split_pool_ib (m := mS)
              (fperm% hCS1 : (CaCtxCoreAt L ctx stS arS1 cs 1 0 ⋆ _) mS)
            fsteps_straight; rw [hGaddr]; refine wp_ld hldSubC ?_; fsteps_straight
            refine wp_ld (v := hsSub[0]'hSubHs) (by simpa using hldSub0 hSubHs) ?_; fsteps_straight
            refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
            refine ⟨stS, (subP.terms[0]'hSubPos).coeff, 1, _, hStepS.1, hHeadDen,
              bigInt_denotes_one_ib stS, fperm% hSpPs, ?_⟩
            fbranch hSubMon hSubNonMon
            · fsteps_straight
              exact hJsub (glen + 1#64) mS (ca_ideal_sub_accept_step hklt heiLt hkE hgle hIdLen
                hes24 hStep0S1 hIdOk hSubNv hSubPos ((cmpInt64_eq_zero_iff_kit _ 1).mp hSubMon)
                hSubEv hRadEv hConsS1 hCS1)
            · fsteps_straight
              exact hJsub glen mS (ca_ideal_step_reject hklt hgle hIdLen hes24 hStep0S1 hIdOk
                hConsS1 hCS1)
          · fsteps_straight
            exact hJsub glen mS (ca_ideal_step_reject hklt hgle hIdLen hes24 hStep0S1 hIdOk hConsS1
              hCS1)
        · subst h0s; fbranch _hs hbads
          · obtain ⟨hStO, hCoO, hMO⟩ := ca_ideal_sub_oom_pack hStep0Fx hStepS hCons0Fx hdGSp hConsS
              hMonoP hReP hmS
            exact hRetOom stS arS _ mS hStO hCoO hMO
          · exact absurd rfl hbads
    · fsteps_straight; exact hJ 0#64 mX2a ⟨Nat.zero_le _, esX, hesXLen, fun _ hj _ => by simp at hj,
        by dsimp only [mX2a, csX1]; fperm hStCx0⟩
  · subst h0fx; fbranch _hfx hbadfx
    · have hC := hReAx arFx _ mX2 (fperm% hmX2)
      obtain ⟨hStO, hCoO, hMO⟩ := ca_ideal_fit_oom_pack (mX2 := mX2) hStep0A harFx hEFx hCons0A
        hConsFx (fperm% hC)
      exact hRetOom stA arFx _ mX2 hStO hCoO hMO
    · exact absurd rfl hbadfx

private theorem ca_ideal_sqrt_branch_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {L : CaCtxLayout} {ctx f gens glen k : BitVec 64} {st stL : PoolState}
    {ar arL : ArenaState} {cs : CaCtxState} {es : List Nat} {ideal : List FmpzMpoly}
    {dF dG : BitVec 64 → Prop} {R : Mem 64 → Prop} {ml : Mem 64} {Jg : Cont [i64]}
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hArgToMp : Γ.Has "ca_arg_to_integral_mpoly" caArgToIntegralMpolyFullSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" CaDeps.fmpzMpolySubSpec)
    (hwf : cs.Wf L) (hklt : k.toNat < es.length) (heiLt : es[k.toNat]'hklt < cs.exts.length)
    (hgle : glen.toNat ≤ k.toNat) (hIdLen : ideal.length = glen.toNat) (hes24 : es.length < 2 ^ 24)
    (hesIn : ∀ i ∈ es, i < cs.exts.length)
    (hesNat : (BitVec.ofNat 64 es.length).toNat = es.length)
    (hStepL : CaPolyStep st stL ar arL) (hIdOk : CaIdealOk cs es ideal)
    (hConsL : ar.Conserves arL dF (fun a => dF a ∨ dG a))
    (hldEKind : loadVal ml i64 (L.extsPtr + BitVec.ofNat 64 (224 * es[k.toNat]'hklt)) =
      some (caExtTag (cs.exts[es[k.toNat]'hklt]'heiLt).kind))
    (hldEArg : loadVal ml i64 (L.extsPtr + BitVec.ofNat 64 (224 * es[k.toNat]'hklt) + 16#64) =
      some (match (cs.exts[es[k.toNat]'hklt]'heiLt).argIdx with
        | some a => BitVec.ofNat 64 a | none => 0xFFFFFFFFFFFFFFFF#64))
    (hRetOom : IbRetOom L ctx f st ar cs es dF R Q)
    (hJg : ∀ g' m0, CaIdealStepPost L ctx f gens st ar cs es dF R (k.toNat + 1) g' m0 →
      Jg (g', ()) m0)
    (hml : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆
      WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
      WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
        region (gens + BitVec.ofNat 64 (40 * ideal.length))
          (40 * (es.length - ideal.length))) dG ⋆ R) ml) :
    wp Γ Q X (ibSqrtSub ctx f L.arenaPtr L.poolPtr (BitVec.ofNat 64 es.length) gens glen k
      (L.extsPtr + BitVec.ofNat 64 (224 * es[k.toNat]'hklt)) (Jg, ())) ml := by
  change wp Γ Q X (ibSqrtSlice ctx f L.arenaPtr glen
    (L.extsPtr + BitVec.ofNat 64 (224 * es[k.toNat]'hklt)) (Jg, ())
    (fun rad xsq Js => ibXsqSub ctx L.arenaPtr L.poolPtr (BitVec.ofNat 64 es.length) gens glen k
      rad xsq Js)) ml
  unfold ibSqrtSlice
  refine wp_join_state1 (t := i64) (α := BitVec 64) id
    (CaIdealStepPost L ctx f gens st ar cs es dF R (k.toNat + 1))
    (fun _ g' m0 h => by dsimp only [Blocks.get_here, id]; exact hJg g' m0 h) (fun Js hJs => ?_)
  refine wp_ld hldEKind ?_; fbranch hIsSqrt hNotSqrt
  · fsteps_straight; refine wp_ld hldEArg ?_; fbranch hHasArg hNoArg
    · cases hkE : (cs.exts[es[k.toNat]'hklt]'heiLt).kind with
      | qqbar _ _ | constPi | constLog2 | expOf _ | logOf _ | atanOf _ | atanhOf _ =>
        rw [hkE] at hIsSqrt; simp [caExtTag] at hIsSqrt
      | sqrtOf zArg =>
        have hWf2 := (hwf.2.2.2.2.2.1 (es[k.toNat]'hklt) heiLt).2.2
        rw [hkE] at hWf2
        obtain ⟨aidx, argElem, haIdx, hgetA, hargWf, hargSc, hargDen, _⟩ := hWf2
        have haLt : aidx < cs.args.length := by
          apply Classical.byContradiction; intro h
          rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hgetA; cases hgetA
        obtain ⟨FA1, hSpA1, hReA1⟩ := caCtxCoreAt_split_arena (m := ml)
          (fperm% hml : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆ _) ml)
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨arL, FA1 ⋆ WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
          WithDom _ dG ⋆ R, hStepL.2.2.1, fperm% hSpA1, fun rad mR1 hAR1 => ?_⟩
        dsimp only; rw [ca_ideal_al40] at hAR1
        rcases hAR1 with ⟨rfl, hmR1⟩ | ⟨hradEq, hneRad, _, harR1, hER1, hmR1⟩
        · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨arL, FA1 ⋆ WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆
            WithDom _ dG ⋆ R, hStepL.2.2.1, fperm% hmR1, fun xsq mR2 hAR2 => ?_⟩
          dsimp only; rw [ca_ideal_al40] at hAR2
          rcases hAR2 with ⟨rfl, hmR2⟩ | ⟨hxsqEq, _, _, harR2, hER2, hmR2⟩
          · fbranch _h0 hbad0
            · have hC := hReA1 arL _ mR2 (fperm% hmR2)
              exact hRetOom stL arL dG mR2 hStepL hConsL
                (fperm% (withDom_toMemDom (fperm% hC : (WithDom _ dG ⋆ _) mR2)))
            · exact absurd rfl hbad0
          · fbranch _h0 hbad0
            · have hC := hReA1 (arL.bump 40) _ mR2 (fperm% hmR2)
              have hConsO : ar.Conserves (arL.bump 40) dF
                  (fun a => dF a ∨ dG a ∨ inRange xsq 40 a) := by
                have hc := ca_conserves_bump_add hStepL.2.2.2 harR2 hConsL
                rw [← hxsqEq] at hc; exact ca_conserves_iff hc fun _ => or_assoc
              obtain ⟨hStO, hCoO, hMO⟩ := ca_ideal_sqrt_oom_reg40 (p := xsq) (dF := dF) (dG := dG)
                (m := mR2) hStepL harR2 hER2 hConsO (fperm% hC)
              exact hRetOom stL (arL.bump 40) _ mR2 hStO hCoO hMO
            · exact absurd rfl hbad0
        · have hConsR1 : ar.Conserves (arL.bump 40) dF
              (fun a => dF a ∨ dG a ∨ inRange rad 40 a) := by
            have hc := ca_conserves_bump_add hStepL.2.2.2 harR1 hConsL
            rw [← hradEq] at hc; exact ca_conserves_iff hc fun _ => or_assoc
          refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨arL.bump 40, region rad 40 ⋆ FA1 ⋆
            WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆ WithDom _ dG ⋆ R,
            harR1, fperm% hmR1, fun xsq mR2 hAR2 => ?_⟩
          dsimp only; rw [ca_ideal_al40] at hAR2
          rcases hAR2 with ⟨rfl, hmR2⟩ | ⟨hxsqEq, hneXsq, _, harR2, hER2, hmR2⟩
          · fbranch hbad0 _hne0; · exact absurd hbad0 hneRad
            fbranch _h0 hbad0
            · have hC := hReA1 (arL.bump 40) _ mR2 (fperm% hmR2)
              obtain ⟨hStO, hCoO, hMO⟩ := ca_ideal_sqrt_oom_reg40 (m := mR2) hStepL harR1 hER1
                hConsR1 (fperm% hC)
              exact hRetOom stL (arL.bump 40) _ mR2 hStO hCoO hMO
            · exact absurd rfl hbad0
          · fbranch hbad0 _hne0; · exact absurd hbad0 hneRad
            fbranch hbad0 _hne0; · exact absurd hbad0 hneXsq
            have hCtxR2 := hReA1 ((arL.bump 40).bump 40) (region rad 40 ⋆ region xsq 40 ⋆
              WithDom (CaFieldFullAt stL f (.mpoly es [] false 1 [])) dF ⋆ WithDom _ dG ⋆ R)
              mR2 (fperm% hmR2)
            obtain ⟨hStepR2, hConsR2, hldArgsR2, hldEArgR2, hArgPre⟩ :=
              ca_ideal_sqrt_r2_prep (mR2 := mR2) hklt heiLt haIdx haLt hgetA hStepL hConsR1 hER1
                harR2 hER2 hxsqEq (fperm% hCtxR2)
            refine wp_join_state1 (t := i64) (α := BitVec 64) id
              (CaIdealStepPost L ctx f gens st ar cs es dF R (k.toNat + 1))
              (fun _ g' m0 h => by dsimp only [Blocks.get_here, id]; exact hJs g' m0 h)
              (fun Jsa hJsa => ?_)
            fsteps_straight; refine wp_ld hldArgsR2 ?_; fsteps_straight
            refine wp_ld (v := BitVec.ofNat 64 aidx) (by simpa using hldEArgR2) ?_; fsteps_straight
            refine wp_call_spec hArgToMp ?_; dsimp only [vals, Arg.val]
            refine ⟨L, stL, (arL.bump 40).bump 40, cs, argElem, es, inRange rad 40, dF,
              WithDom (region xsq 40) (inRange xsq 40) ⋆
                (WithDom (FmpzMpolyArrayAt stL gens ideal ⋆
                  region (gens + BitVec.ofNat 64 (40 * ideal.length))
                    (40 * (es.length - ideal.length))) dG ⋆ R),
              hStepL.1, harR2, hargWf, hargSc, hesIn, hes24, hArgPre,
              fun rcA stA arA dRadA radP mA hrcA hStepA hConsA => ?_⟩
            dsimp only; refine ⟨fun h1a hRadNv hRadEv hmA => ?_, fun h0a hmA => ?_⟩
            · subst h1a; fbranch _ha hbada
              · exact ca_ideal_xsq_sub_wp hBiCmp hFit hSub hklt heiLt hkE hgle hIdLen hes24 hesNat
                  hStepL hStepR2 hStepA hIdOk hConsR2 hConsA hRadNv (hRadEv zArg hargDen) hRetOom
                  hJsa hmA
              · exact absurd hbada (by decide)
            · subst h0a; fbranch hbada _ha; · exact absurd hbada (by decide)
              · exact hJsa glen mA (ca_ideal_sqrt_arg_fail hgle hIdLen hStepL
                  (ArenaState.Extends.trans hER1 hER2) hStepA hConsR2 hConsA hIdOk hmA)
    · fsteps_straight; exact hJs glen ml ⟨Nat.le_trans hgle (Nat.le_succ _), stL, arL, ideal, dG,
        hStepL, hIdLen, hIdOk, hConsL, hml⟩
  · fsteps_straight; exact hJs glen ml ⟨Nat.le_trans hgle (Nat.le_succ _), stL, arL, ideal, dG,
      hStepL, hIdLen, hIdOk, hConsL, hml⟩

public section

/-! ## 17. `ca_field_build_ideal_algebraic_wp` -/

theorem ca_field_build_ideal_algebraic_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hFromPoly : Γ.Has "ca_mpoly_from_fmpz_poly_var" caMpolyFromFmpzPolyVarFullSpec)
    (hArgToMp : Γ.Has "ca_arg_to_integral_mpoly" caArgToIntegralMpolyFullSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" CaDeps.fmpzMpolySubSpec) :
    ∀ xs m Q X, caFieldBuildIdealAlgebraicFullSpec xs m Q X →
      Func.wp Γ ca_field_build_ideal_algebraic.body xs m Q X := by
  rintro ⟨ctx, f, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, es, dF, R, hst, har, hesIn, hesPos, hes24, hesNodup,
    hm, hQ⟩
  have hwf : cs.Wf L := (caCtxCoreAt_unpack (fperm% hm : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m)).1
  have hesNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ib_lt24_64 hes24)]
  have hldLen0 : loadVal m i64 (f + 8#64) = some (BitVec.ofNat 64 es.length) := by
    obtain ⟨_, hlen, _, _⟩ := ca_ideal_field_load_ext (m := m) hesPos
      (fperm% (withDom_elim (fperm% hm : (WithDom _ dF ⋆ _) m)))
    exact hlen
  have hRetOom : IbRetOom L ctx f st ar cs es dF R Q := fun stL arCur dExtra m' hStepL hConsL hm' =>
    by
    obtain ⟨arFin, dF96, harFin, hEFin, hConsFin, hCFin⟩ :=
      ca_ideal_oom_retire hStepL.2.2.1 hConsL hm'
    exact (hQ 0#64 stL arFin dF96 [] m' (Or.inl rfl)
      ⟨hStepL.1, hStepL.2.1, harFin, ArenaState.Extends.trans hStepL.2.2.2 hEFin⟩ hConsFin).2
      rfl hCFin
  dsimp only [Func.wp, ca_field_build_ideal_algebraic]
  change wp Γ Q X (ibMainSlice ctx f fun arena pool nv gens glen k e Js =>
    ibSqrtSub ctx f arena pool nv gens glen k e Js) m
  unfold ibMainSlice
  refine wp_ld (caCtxCoreAt_load_poly (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (caCtxCoreAt_load_arena (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (caCtxCoreAt_load_poly (fperm% hm)) ?_; fsteps_straight
  refine wp_ld (caCtxCoreAt_load_pool_ib (fperm% hm)) ?_; fsteps_straight
  refine wp_ld hldLen0 ?_
  fbranch hbad0 _hnz0
  · have := congrArg BitVec.toNat hbad0
    rw [hesNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
    exact absurd this (Nat.ne_of_gt hesPos)
  · fsteps_straight
    obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m)
      (fperm% hm : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, FA ⋆ WithDom (CaFieldFullAt st f (.mpoly es [] false 1 [])) dF ⋆ R, har,
      fperm% hSpA, fun gens m1 hA1 => ?_⟩
    dsimp only; rw [ca_ideal_al_gens hesPos hes24] at hA1
    rcases hA1 with ⟨rfl, hm1⟩ | ⟨hGensEq, hneGens, _, har1, hEA1, hm1⟩
    · fbranch _h0 hbad0
      · have hC1 := hReA ar _ m1 (fperm% hm1)
        exact hRetOom st ar (fun _ => False) m1
          ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
          (ca_conserves_iff (ArenaState.Conserves.refl ar dF) fun _ =>
            ⟨Or.inl, fun h => h.elim id False.elim⟩)
          (fperm% (ca_ideal_empty_memDom hC1))
      · exact absurd rfl hbad0
    · fbranch hbad0 _hne0; · exact absurd hbad0 hneGens
      · have hCtx1 := hReA (ar.bump (40 * es.length)) (region gens (40 * es.length) ⋆
          WithDom (CaFieldFullAt st f (.mpoly es [] false 1 [])) dF ⋆ R) m1 (fperm% hm1)
        fwhile_vars (μ := fun _glen k => es.length - k.toNat)
          (inv := fun glen k ml => k.toNat ≤ es.length ∧
            CaIdealStepPost L ctx f gens st ar cs es dF R k.toNat glen ml)
        · rintro ⟨hkle, hgle, stL, arL, ideal, dG, hStepL, hIdLen, hIdOk, hConsL, hml⟩
          fbranch hklt hkge
          · rw [hesNat] at hklt
            have heiLt : es[k.toNat]'hklt < cs.exts.length := hesIn _ (List.getElem_mem hklt)
            obtain ⟨extPtrF, _, hldFExtP, hldFExtK⟩ := ca_ideal_field_load_ext (m := ml) hklt
              (fperm% (withDom_elim (fperm% hml : (WithDom _ dF ⋆ _) ml)))
            obtain ⟨hldEKind, hldEArg⟩ := caCtxCoreAt_load_ext_info heiLt
              (fperm% hml : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆ _) ml)
            obtain ⟨hk1, hfExtAddr, heAddr⟩ := ca_ideal_loop_addrs
              (extPtrF := extPtrF) (extsPtr := L.extsPtr) (eidx := es[k.toNat]'hklt) hklt hes24
            fsteps_straight; refine wp_ld (caCtxCoreAt_load_exts_ib (fperm% hml)) ?_
            fsteps_straight; refine wp_ld hldFExtP ?_; fsteps_straight
            rw [hfExtAddr]; refine wp_ld hldFExtK ?_; fsteps_straight; rw [heAddr]
            let hBackOuter := hBack
            refine wp_join_state1 (t := i64) (α := BitVec 64) id
              (CaIdealStepPost L ctx f gens st ar cs es dF R (k.toNat + 1))
              (fun _ glen' m' hpost => by
                dsimp only [id]; fsteps_straight
                exact hBackOuter glen' (k + 1#64) m' (hk1.symm ▸ fk_sub_dec hklt)
                  ⟨hk1.symm ▸ hklt, hk1.symm ▸ hpost⟩)
              (fun Jg hJg => ?_)
            refine wp_join0 (fun m' => m' = ml)
              (fun _ m' hm' => by
                subst m'; dsimp only [Blocks.get_here]
                exact ca_ideal_sqrt_branch_wp hAlloc hBiCmp hArgToMp hFit hSub hwf hklt heiLt hgle
                  hIdLen hes24 hesIn hesNat hStepL hIdOk hConsL hldEKind hldEArg hRetOom hJg hml)
              (fun Jelse hJelse => by
                fsteps_straight; refine wp_ld hldEKind ?_; fsteps_straight
                fbranch hIsQq hNotQq
                · cases hkE : (cs.exts[es[k.toNat]'hklt]'heiLt).kind with
                  | constPi | constLog2 | expOf _ | logOf _ | sqrtOf _ | atanOf _ | atanhOf _ =>
                    rw [hkE] at hIsQq; simp [caExtTag] at hIsQq
                  | qqbar P z =>
                    have hWe := hwf.2.2.2.2.2.1 (es[k.toNat]'hklt) heiLt
                    have hPev : evalZPolyC P z = (0, 0) := by
                      have := hWe.1; rw [hkE] at this; exact this.2
                    have hPlen2 : 2 ≤ P.length := by
                      have := hWe.2.2; rw [hkE] at this; exact this.2.2.1
                    obtain ⟨cPtrQ, lcH, hPlt58, hLcDen, hldQC, hldQL, hldQLc⟩ :=
                      caCtxCoreAt_load_ext_qqbar_lc heiLt hkE hPlen2
                        (fperm% hml : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆ _) ml)
                    have hPnat : (BitVec.ofNat 64 P.length).toNat = P.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hPlt58 (by decide))]
                    fsteps_straight; refine wp_ld hldQL ?_; fsteps_straight
                    fbranch _hge2 hbad2
                    · fsteps_straight; refine wp_ld hldQC ?_; fsteps_straight
                      refine wp_ld hldQL ?_; fsteps_straight
                      refine wp_ld (v := lcH)
                        (by rw [ca_ideal_qqbar_lc_sub1 hPlen2 hPlt58]; exact hldQLc) ?_
                      fsteps_straight
                      refine wp_join_state1 (t := i64) (α := BitVec 64) id
                        (CaIdealStepPost L ctx f gens st ar cs es dF R (k.toNat + 1))
                        (fun _ g' m0 h => by dsimp only [Blocks.get_here, id]; exact hJg g' m0 h)
                        (fun Jq hJq => ?_)
                      obtain ⟨FP, hSpP, _⟩ := caCtxCoreAt_split_pool_ib (m := ml)
                        (fperm% hml : (CaCtxCoreAt L ctx stL arL cs 1 0 ⋆ _) ml)
                      refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
                      refine ⟨stL, polyLastD P 0, 1, _, hStepL.1, hLcDen,
                        bigInt_denotes_one_ib stL, fperm% hSpP, ?_⟩
                      fbranch hMonic hNonMonic
                      · have hLead1 : polyLastD P 0 = 1 :=
                          (cmpInt64_eq_zero_iff_kit _ 1).mp hMonic
                        obtain ⟨dArr, dSlot, dTail, hdGSp, hFromPre⟩ :=
                          ca_ideal_qqbar_prep hklt heiLt hkE hIdLen (Nat.lt_of_le_of_lt hgle hklt)
                            hes24 hml
                        fsteps_straight; refine wp_call_spec hFromPoly ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨L, stL, arL, cs, 1, P, dSlot, _, hStepL.1, hStepL.2.2.1,
                          by rw [hesNat]; exact hklt, by rw [hesNat]; exact hes24, hFromPre,
                          fun rcP arP dSlot' dstP mP hrcP harP hEP hConsP => ?_⟩
                        dsimp only; refine ⟨fun h1p hNvP hEvP hHeadP hmP => ?_, fun h0p hmP => ?_⟩
                        · subst h1p; fbranch hbadp _hp; · exact absurd hbadp (by decide)
                          fsteps_straight
                          exact hJq (glen + 1#64) mP (ca_ideal_qqbar_post_ok hklt heiLt hkE hPev
                            hPlen2 hLead1 hgle hIdLen hes24 hStepL harP hEP hIdOk hConsL hdGSp
                            hConsP (by rw [hNvP, hesNat]) hEvP hHeadP hmP)
                        · subst h0p; fbranch _hp hbadp
                          · obtain ⟨hStO, hCoO, hMO⟩ := ca_ideal_qqbar_oom_pack hStepL harP hEP
                              hConsL hdGSp hConsP hmP
                            exact hRetOom stL arP _ mP hStO hCoO hMO
                          · exact absurd rfl hbadp
                      · exact hJq glen ml ⟨Nat.le_trans hgle (Nat.le_succ _), stL, arL, ideal, dG,
                          hStepL, hIdLen, hIdOk, hConsL, hml⟩
                    · rw [hPnat, show (2 : BitVec 64).toNat = 2 from rfl] at hbad2
                      exact absurd hbad2 (Nat.not_lt_of_ge hPlen2)
                · fsteps_straight; exact hJelse ml rfl)
          · rw [hesNat] at hkge
            obtain ⟨ok56, ok64, ok72, arFin, dF', harFin, hEFin, hConsFin, hCFin⟩ :=
              ca_ideal_finish_field hStepL.2.2.1 hes24 (hIdLen.symm ▸ Nat.le_trans hgle hkle)
                hConsL hml
            rw [hIdLen, bv64_ofNat_toNat_eq] at ok72 hCFin
            fsteps_straight; refine wp_st ok56 ?_; fsteps_straight
            refine wp_st ok64 ?_; fsteps_straight; refine wp_st ok72 ?_; fsteps_straight
            exact (hQ 1#64 stL arFin dF' ideal _ (Or.inr rfl)
              ⟨hStepL.1, hStepL.2.1, harFin, ArenaState.Extends.trans hStepL.2.2.2 hEFin⟩
              hConsFin).1 rfl (ca_ideal_exit_fld_wf hwf hesIn hesPos hes24 hesNodup hIdOk) hCFin
        · fsteps_straight
          exact hJ 0#64 0#64 m1 (ca_ideal_gens_init_post (m1 := m1) hst hes24 hGensEq har1 hEA1
            (fperm% hCtx1))

end

end LeanQbe.T.Examples.Flint.Proofs
