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
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium Integral Conversion & Algebraic Ideal (`16`–`17`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` functions 16–17:
* `ca_arg_to_integral_mpoly` (Fn 16)
* `ca_field_build_ideal_algebraic` (Fn 17).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaField
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Pure Algebra & Conservation Helpers -/

private theorem bigInt_denotes_one_id (st : PoolState) : BigInt.Denotes st 3#64 1 :=
  Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩

private theorem bigIntListDenotes_getElem_id {st : PoolState} {hs : List (BitVec 64)}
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

private theorem cmpInt64_eq_zero_iff (a b : Int) : cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]; constructor <;> intro h
    · exact absurd h (by decide)
    · omega
  · by_cases hgt : b < a
    · simp only [hlt, hgt, ↓reduceIte]; constructor <;> intro h
      · exact absurd h (by decide)
      · omega
    · simp only [hlt, hgt, ↓reduceIte]; constructor <;> intro _
      · omega
      · trivial

private theorem evalQPolyC_normalise (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyNormalise p) z = evalQPolyC p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [qPolyNormalise]
    cases hn : qPolyNormalise cs with
    | nil =>
      have h0 : evalQPolyC cs z = (0, 0) := by rw [← ih, hn]; rfl
      simp only [evalQPolyC, h0]
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte, evalQPolyC, CReal.ofRat_zero]
        apply CComplex.ext <;> simp only [CComplex.cAdd, CComplex.cMul] <;> grind
      · simp only [hc, ↓reduceIte, evalQPolyC]
    | cons a rest =>
      have h1 : evalQPolyC (a :: rest) z = evalQPolyC cs z := by rw [← hn, ih]
      simp only [evalQPolyC] at h1 ⊢; rw [h1]

private theorem evalQPolyC_qPolyOfZPoly_one (zs : FmpzPoly) (z : CComplex) :
    evalQPolyC (qPolyOfZPoly zs 1) z = evalZPolyC zs z := by
  unfold qPolyOfZPoly
  rw [evalQPolyC_normalise]
  induction zs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, evalQPolyC, evalZPolyC, ih]
    congr 1; congr 1; congr 1; grind

private theorem rat_eq_intCast_of_den_eq_one {q : Rat} (hd : q.den = 1) :
    q = (q.num : Rat) := by
  have h := Rat.num_divInt_den q
  rw [hd, show ((1 : Nat) : Int) = 1 from rfl, Rat.divInt_eq_div] at h
  grind

private theorem cReal_one_ne_zero_id : (1 : CReal) ≠ 0 := by grind

private theorem caComplexDiv_one_id (z : CComplex) : caComplexDiv z (1, 0) = z := by
  unfold caComplexDiv caComplexInv
  have h1 : (1 : CReal) * 1 + 0 * 0 = 1 := by grind
  have hinv : (1 : CReal)⁻¹ = 1 := by
    have := CReal.mul_inv_cancel (x := 1) cReal_one_ne_zero_id
    grind
  dsimp only; rw [h1, hinv]
  apply CComplex.ext <;> simp only [CComplex.cMul] <;> grind

private theorem ca_conserves_bump_retire {ar ar2 : ArenaState} {al : Nat}
    {d0 d2 : BitVec 64 → Prop} (hExt : (ar.bump al).Extends ar2) (hwf2 : ar2.Wf)
    (hCons : (ar.bump al).Conserves ar2 d0 d2) :
    ar.Conserves (ar2.retire (inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) al)) d0 d2 := by
  intro k
  have hc := hCons k
  have hd := ArenaState.Delta.trans (ArenaState.Extends.bump ar al) hExt hwf2 k
  have hb := ArenaState.Delta.bump (ar := ar) (n := al) k
  have hr : ar.Delta (ar2.retire (inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) al)) k ↔
      ar.Delta ar2 k := Iff.rfl
  rw [hr, hd, hb]
  dsimp only [ArenaState.retire, ArenaState.bump] at hc ⊢
  grind

/-! ## Shared `CaCtxCoreAt`, `WithDom`, & Header Helpers -/

private theorem caCtxCoreAt_load_pool_id {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 L.polyPtr = some L.poolPtr := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨_, _, _, hq⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
        st ar ⋆ _) m)
  exact loadVal_cell64 (by framecalc using hq)

private theorem caCtxCoreAt_split_pool {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (BiPool.At L.poolPtr st ⋆ F ⋆ R) m ∧
      (∀ (mF : Mem 64), F mF →
        ∀ (ai : Nat) (halt : ai < cs.args.length),
          memSub (cs.argSnap ai) mF ∧
          CaFullAt st (L.argsPtr + BitVec.ofNat 64 (144 * ai)) (cs.args[ai]'halt) (cs.argSnap ai)) ∧
      ∀ (R' : Mem 64 → Prop) (m' : Mem 64),
        (BiPool.At L.poolPtr st ⋆ F ⋆ R') m' →
        (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R') m' := by
  obtain ⟨hwf, hfs, has, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨mQ, mT, rfl, hdQ, ⟨h1, h2, h3, hQm⟩, hT⟩ := sep_iff.mp
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap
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
  refine ⟨F, ?_, fun mF hF ai halt => ?_, fun R' m' hm' => ?_⟩
  · have hTot := sep_iff.mpr ⟨mQ, mT, rfl, hdQ, hQm, hT⟩; dsimp only [F]; framecalc using hTot
  · dsimp only [F] at hF
    exact caArgArrayAt_extract_snap halt
      (by framecalc using hF : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mF)
  · dsimp only [F] at hm'
    have hq' := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap) (m := m')
      h1 h2 h3 (by framecalc using hm')
    exact caCtxCoreAt_pack hwf hfs has (by framecalc using hq')

private theorem caCtxCoreAt_load_field_nf_ext0 {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip fi e0 : Nat}
    {nfMod : FmpqPoly} {R : Mem 64 → Prop} {m : Mem 64} (hi : fi < cs.fields.length)
    (hf : cs.fields[fi]'hi = .nf e0 nfMod)
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) = some extPtr ∧
      loadVal m i64 extPtr = some (BitVec.ofNat 64 e0) := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caFieldArrayAt_split_idx hi
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hf] at hs
  obtain ⟨mF, _, rfl, hd, ⟨extPtr, hF⟩, _⟩ := sep_iff.mp hs
  have hsub := memSub_union_left hd
  refine ⟨extPtr, loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hF)), ?_⟩
  simp only [array64] at hF
  exact loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hF))

private theorem caCtxCoreAt_load_mpoly_is_vieta {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fSkip aSkip fi : Nat}
    {es : List Nat} {id : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : fi < cs.fields.length)
    (hf : cs.fields[fi]'hi = .mpoly es id iv sc vp)
    (hm : (CaCtxCoreAt L ctxPtr st ar cs fSkip aSkip ⋆ R) m) :
    loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) =
      some (if iv then 1#64 else 0#64) := by
  obtain ⟨_, _, _, hu⟩ := caCtxCoreAt_unpack hm
  obtain ⟨_, hs, _, _⟩ := caFieldArrayAt_split_idx hi
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  rw [hf] at hs
  obtain ⟨mF, _, rfl, hd, ⟨_, _, _, _, _, _, _, hF⟩, _⟩ := sep_iff.mp hs
  exact loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hF))

private theorem fmpzMpolyHdr_memDom_id {p w0 w1 w2 w3 w4 : BitVec 64} {m : Mem 64}
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) m) : MemDom (inRange p 40) m := by
  have ha : array64 p [w0, w1, w2, w3, w4] m := by
    simp only [array64]
    rw [show p + 8 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
        show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
        show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl]
    framecalc using hm
  exact region_to_memDom (by decide) (array64_to_region (by simp) ha)

private theorem fmpzMpolyBufCells_memDom_id {p cPtr ePtr v2 v3 v4 : BitVec 64}
    {cs : List (BitVec 64)} {es : List (BitVec 32)} {m : Mem 64}
    (hcs : 8 * cs.length ≤ 2 ^ 64) (hes : 4 * es.length ≤ 2 ^ 64)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) v2 ⋆
      cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4 ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) m) :
    MemDom (fun k => inRange p 40 k ∨ inRange cPtr (8 * cs.length) k ∨
      inRange ePtr (4 * es.length) k) m := by
  obtain ⟨mH, mCE, rfl, hd1, hH, hCE⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) v2 ⋆
        cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4) ⋆
       (array64 cPtr cs ⋆ array (t := i32) ePtr es)) m)
  obtain ⟨mC, mE, rfl, hd2, hC, hE⟩ := sep_iff.mp hCE
  have dH := fmpzMpolyHdr_memDom_id hH
  have dC : MemDom (inRange cPtr (8 * cs.length)) mC :=
    region_to_memDom hcs (array64_to_region hcs hC)
  have dE : MemDom (inRange ePtr (4 * es.length)) mE :=
    region_to_memDom hes (array_bits_to_region (b := 4) hes hE)
  intro k; simp only [union_eq, mem_union_iff, dH k, dC k, dE k]

private theorem fmpzMpolyInitSlot_unpack_id {p : BitVec 64} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom (FmpzMpolyInitSlot p) dP ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 : BitVec 64, (∀ k, dP k ↔ inRange p 40 k) ∧
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, ⟨hInit, hdP⟩, hR⟩ := sep_iff.mp hm
  have h5 : ∃ w0 w1 w2 w3 w4 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) mP := by
    rcases hInit with ⟨c, e, nv, hEmp⟩ | hReg
    · exact ⟨c, e, 0#64, 0#64, nv, hEmp⟩
    · obtain ⟨ws, hlen, harr⟩ := region_to_array64C 5 p (by decide) hReg
      rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | _⟩⟩⟩⟩⟩
      all_goals first | simp at hlen | skip
      simp only [array64] at harr
      exact ⟨w0, w1, w2, w3, w4, by framecalc using harr⟩
  obtain ⟨w0, w1, w2, w3, w4, hC⟩ := h5
  refine ⟨w0, w1, w2, w3, w4, fun k => (hdP k).symm.trans (fmpzMpolyHdr_memDom_id hC k), ?_⟩
  have h0 := sep_iff.mpr ⟨mP, mR, rfl, hd, hC, hR⟩; framecalc using h0

private theorem fmpzMpolyHdr_pack_id {p w0 w1 w2 w3 w4 : BitVec 64} {dP : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hD : ∀ k, dP k ↔ inRange p 40 k)
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m) :
    (WithDom (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (by framecalc using hm : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) ⋆ R) m)
  exact sep_iff.mpr ⟨mP, mR, rfl, hd,
    ⟨hP, fun k => (fmpzMpolyHdr_memDom_id hP k).trans (hD k).symm⟩, hR⟩

private theorem ca_store5_id {p w0 w1 w2 w3 w4 v0 v1 v2 v3 v4 : BitVec 64}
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
  obtain ⟨ok0, s0⟩ := store_cell64 v0 (by framecalc using hm : (cell64 p w0 ⋆ _) m)
  obtain ⟨ok1, s1⟩ := store_cell64 v1 (by framecalc using s0 : (cell64 (p + 8#64) w1 ⋆ _)
    (storeMem m i64 p v0))
  obtain ⟨ok2, s2⟩ := store_cell64 v2 (by framecalc using s1 : (cell64 (p + 16#64) w2 ⋆ _)
    (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1))
  obtain ⟨ok3, s3⟩ := store_cell64 v3 (by framecalc using s2 : (cell64 (p + 24#64) w3 ⋆ _)
    (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1) i64 (p + 16#64) v2))
  obtain ⟨ok4, s4⟩ := store_cell64 v4 (by framecalc using s3 : (cell64 (p + 32#64) w4 ⋆ _)
    (storeMem (storeMem (storeMem (storeMem m i64 p v0) i64 (p + 8#64) v1)
      i64 (p + 16#64) v2) i64 (p + 24#64) v3))
  exact ⟨ok0, ok1, ok2, ok3, ok4, by framecalc using s4⟩

private theorem fmpzMpolyEmpty_to_slot_id {p nv : BitVec 64} {m : Mem 64}
    (h : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) nv) m) : FmpzMpolySlot p m :=
  ⟨0, 0#64, 0#64, nv, 0, [], [], Nat.le_refl 0, rfl, by decide, by simp,
    by simp only [array64_nil, array]; framecalc using h⟩

private theorem fmpzMpolyEmpty_to_at_id {st : PoolState} {p : BitVec 64} {nv : Nat} {m : Mem 64}
    (h : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv)) m) :
    FmpzMpolyAt st p ⟨nv, []⟩ m :=
  ⟨0#64, 0#64, [], [], [], ⟨(fun _ ht => by cases ht), trivial⟩, (fun _ ht => by cases ht),
    rfl, by decide, by simp, trivial, by
      simp only [List.append_nil, List.length_nil, array64_nil, array, mpolyEncodeExps,
        List.flatMap_nil]
      framecalc using h⟩

private theorem fmpzMpolySingle_to_withDom_at {st : PoolState} {p cPtr ePtr cH : BitVec 64}
    {cVal : Int} {nv alloc : Nat} {cs : List (BitVec 64)} {es : List (BitVec 32)}
    {expVal : List Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hNz : cVal ≠ 0) (hExpLen : expVal.length = nv) (hExpU32 : ∀ e ∈ expVal, e < 2 ^ 32)
    (hAl1 : 1 ≤ alloc) (hAl56 : alloc < 2 ^ 56) (hcs : cs.length = alloc)
    (hes : es.length = alloc * nv) (hesFit : 4 * (alloc * nv) ≤ 2 ^ 64)
    (hDen : BigInt.Denotes st cH cVal) (hcs0 : cs[0]'(by omega) = cH)
    (hEnc : ∀ (j : Nat) (hj : j < nv) (h1 : j < es.length),
      es[j]'h1 = BitVec.ofNat 32 (expVal[j]'(by omega)))
    (hD : ∀ k, dP k ↔ inRange p 40 k ∨ inRange cPtr (8 * alloc) k ∨
      inRange ePtr (4 * (alloc * nv)) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) 1#64 ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es ⋆ R) m) :
    (WithDom (FmpzMpolyAt st p ⟨nv, [⟨cVal, expVal⟩]⟩) dP ⋆ R) m := by
  obtain ⟨mP, mR, rfl, hd, hP, hR⟩ := sep_iff.mp
    (by framecalc using hm : ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) 1#64 ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 cPtr cs ⋆ array (t := i32) ePtr es) ⋆ R) m)
  have hdom := fmpzMpolyBufCells_memDom_id (by omega) (by rw [hes]; exact hesFit) hP
  rw [hcs, hes] at hdom
  have hTake1 : cs.take 1 = [cH] := by
    cases cs with | nil => simp at hcs; omega | cons x xs => simp at hcs0; subst hcs0; rfl
  have hTakeE : es.take nv = expVal.map (BitVec.ofNat 32) := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_map, hes, hExpLen, Nat.min_eq_left]
      calc nv = 1 * nv := (Nat.one_mul nv).symm
        _ ≤ alloc * nv := Nat.mul_le_mul_right nv hAl1
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_map]
      exact hEnc j (by rw [List.length_map, hExpLen] at hj2; exact hj2) (by
        rw [List.length_take] at hj1; omega)
  have hAt : FmpzMpolyAt st p ⟨nv, [⟨cVal, expVal⟩]⟩ mP := by
    refine ⟨cPtr, ePtr, [cH], cs.drop 1, es.drop nv,
      ⟨fun t ht => by simp at ht; subst ht; exact ⟨hNz, hExpLen⟩, trivial⟩,
      fun t ht => by simp at ht; subst ht; exact hExpU32, rfl, by simp [hcs]; omega,
      by simp [hes, hcs, Nat.sub_mul], ⟨hDen, trivial⟩, ?_⟩
    have hcsSp : [cH] ++ cs.drop 1 = cs := by rw [← hTake1, List.take_append_drop]
    have hesSp : mpolyEncodeExps [⟨cVal, expVal⟩] ++ es.drop nv = es := by
      simp only [mpolyEncodeExps, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [← hTakeE, List.take_append_drop]
    have hallocEq : 1 + (cs.drop 1).length = alloc := by simp [hcs]; omega
    simp only [List.length_singleton, hallocEq, hcsSp, hesSp]
    exact hP
  exact sep_iff.mpr ⟨mP, mR, rfl, hd, ⟨hAt, fun k => (hdom k).trans (hD k).symm⟩, hR⟩

private theorem ca_retire_region24_core {L : CaCtxLayout} {ctx zp : BitVec 64} {st : PoolState}
    {ar ar2 : ArenaState} {cs : CaCtxState} {fSkip aSkip : Nat} {dOut dOut2 : BitVec 64 → Prop}
    {w0 w1 w2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : (ar.bump 24).Extends ar2) (har2 : ar2.Wf)
    (hCons : (ar.bump 24).Conserves ar2 dOut dOut2)
    (hzpEq : zp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hm : (CaCtxCoreAt L ctx st ar2 cs fSkip aSkip ⋆
      cell64 zp w0 ⋆ cell64 (zp + 8#64) w1 ⋆ cell64 (zp + 16#64) w2 ⋆ R) m) :
    ∃ arF : ArenaState, arF.Wf ∧ ar.Extends arF ∧ ar.Conserves arF dOut dOut2 ∧
      (CaCtxCoreAt L ctx st arF cs fSkip aSkip ⋆ R) m := by
  obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m)
    (by framecalc using hm : (CaCtxCoreAt L ctx st ar2 cs fSkip aSkip ⋆ _) m)
  have hDom24 : (FlintArenaAt L.arenaPtr ar2 ⋆ MemDom (inRange zp 24) ⋆ FA ⋆ R) m := by
    have h0 := sep_mono (P' := MemDom (inRange zp 24)) (fun m0 hx => by
        have ha : array64 zp [w0, w1, w2] m0 := by
          simp only [array64]
          rw [show zp + 8 + 8 = zp + 16#64 by rw [BitVec.add_assoc]; rfl]; framecalc using hx
        exact region_to_memDom (by decide) (array64_to_region (by simp) ha))
      (by framecalc using hSpA :
        ((cell64 zp w0 ⋆ cell64 (zp + 8#64) w1 ⋆ cell64 (zp + 16#64) w2) ⋆ _) m)
    framecalc using h0
  have hAbs := arena_absorb_memDom (by framecalc using hDom24 :
    (FlintArenaAt L.arenaPtr ar2 ⋆ MemDom (inRange zp 24) ⋆ _) m)
  have hCF := hReA (ar2.retire (inRange zp 24)) R m (by framecalc using hAbs)
  refine ⟨ar2.retire (inRange zp 24), ArenaState.Wf.retire har2,
    ArenaState.Extends.trans (ArenaState.Extends.bump ar 24)
      (ArenaState.Extends.trans hExt (ArenaState.Extends.retire ar2 _)),
    by rw [hzpEq]; exact ca_conserves_bump_retire hExt har2 hCons, hCF⟩

private theorem qPolyNormalise_mem_of_mem {p : FmpqPoly} {q : Rat}
    (h : q ∈ qPolyNormalise p) : q ∈ p := by
  induction p with
  | nil => simp [qPolyNormalise] at h
  | cons a rest ih =>
    simp only [qPolyNormalise] at h
    cases hn : qPolyNormalise rest with
    | nil =>
      rw [hn] at h
      by_cases ha : a = 0
      · simp [ha] at h
      · simp only [ha, ↓reduceIte, List.mem_singleton] at h; subst h; exact List.mem_cons_self ..
    | cons b bs =>
      rw [hn] at h; rw [List.mem_cons] at h ⊢
      rcases h with rfl | hb
      · exact Or.inl rfl
      · exact Or.inr (ih (by rw [hn]; exact hb))

private theorem qPolyNormalise_map_zPolyNormalise {zs : FmpzPoly} {den : Nat} (hd : 0 < den) :
    qPolyNormalise (zs.map fun (c : Int) => (c : Rat) / (den : Rat)) =
      (zPolyNormalise zs).map fun (c : Int) => (c : Rat) / (den : Rat) := by
  induction zs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, qPolyNormalise, zPolyNormalise, ih]
    cases hn : zPolyNormalise rest with
    | nil =>
      simp only [List.map_nil]
      have hiff : ((a : Rat) / (den : Rat) = 0) ↔ a = 0 := by
        constructor
        · intro h
          have hd0 : (den : Rat) ≠ 0 := by
            intro h0; have := congrArg Rat.num h0; simp at this; omega
          have h1 : (a : Rat) = 0 := by grind
          have := congrArg Rat.num h1; simpa using this
        · intro ha; subst ha; grind
      by_cases ha : a = 0
      · subst ha; have hz0 : (0 : Rat) / (den : Rat) = 0 := by grind
        simp [hz0]
      · have hnz0 : (a : Rat) / (den : Rat) ≠ 0 := fun h => ha (hiff.mp h)
        simp [ha, hnz0]
    | cons b bs => simp

private theorem qPolyOfZPoly_den_eq_one {zs : FmpzPoly} {den : Nat} (hd : 0 < den)
    (hNorm : zPolyIsNormal zs) (hNil : zs = [] → den = 1)
    (hGcd : zs ≠ [] → Nat.gcd (zPolyContent zs) den = 1)
    (hInt : ∀ q ∈ qPolyOfZPoly zs den, q.den = 1) : den = 1 := by
  by_cases hz : zs = []
  · exact hNil hz
  · have hEq : qPolyOfZPoly zs den = zs.map (fun (c : Int) => (c : Rat) / (den : Rat)) := by
      unfold qPolyOfZPoly
      rw [qPolyNormalise_map_zPolyNormalise hd, ← hNorm]
    have hdvdAll : ∀ c ∈ zs, den ∣ c.natAbs := by
      intro c hc
      have hq : ((c : Rat) / (den : Rat)).den = 1 :=
        hInt _ (by rw [hEq]; exact List.mem_map_of_mem hc)
      have hnum := Rat.num_divInt_den ((c : Rat) / (den : Rat))
      rw [hq, Rat.divInt_eq_div] at hnum
      have hmul : (c : Rat) = ((((c : Rat) / (den : Rat)).num : Int) : Rat) * (den : Rat) := by
        have hd0 : (den : Rat) ≠ 0 := by intro h0; have := congrArg Rat.num h0; simp at this; omega
        grind
      have hint : c = ((c : Rat) / (den : Rat)).num * (den : Int) := by
        let k : Int := ((c : Rat) / (den : Rat)).num * (den : Int)
        have h1 : (c : Rat) = (k : Rat) := by dsimp only [k]; rw [hmul]; grind
        have h2 := congrArg Rat.num h1
        simpa [Rat.num_intCast] using h2
      have habs : c.natAbs = (((c : Rat) / (den : Rat)).num).natAbs * den := by
        have h := congrArg Int.natAbs hint
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      exact ⟨(((c : Rat) / (den : Rat)).num).natAbs, by rw [habs, Nat.mul_comm]⟩
    have hdvdCont : den ∣ zPolyContent zs := by
      unfold zPolyContent
      suffices h : ∀ (l : List Int) (g : Nat), den ∣ g → (∀ c ∈ l, den ∣ c.natAbs) →
          den ∣ l.foldl (fun acc c => Nat.gcd acc c.natAbs) g from
        h zs 0 (Nat.dvd_zero den) hdvdAll
      intro l; induction l with
      | nil => intro g hg _; exact hg
      | cons a rest ih =>
        intro g hg hall
        exact ih _ (Nat.dvd_gcd hg (hall a (List.mem_cons_self ..)))
          (fun c hc => hall c (List.mem_cons_of_mem _ hc))
    have hdvd1 : den ∣ 1 := by
      rw [← hGcd hz]; exact Nat.dvd_gcd hdvdCont (Nat.dvd_refl den)
    exact Nat.eq_one_of_dvd_one hdvd1

private theorem ca_nf_prep_from_poly {L : CaCtxLayout} {ctx out argPtr dstF zp : BitVec 64}
    {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {fi : Nat} {poly : FmpqPoly}
    {es : List Nat} {dOut dF : BitVec 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hPolyInt : ∀ q ∈ poly, q.den = 1)
    (hCtx2 : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆ region zp 24 ⋆
      WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr (.nf fi poly) R) m2) :
    ∃ (zs : FmpzPoly) (cP : BitVec 64) (alloc : Nat),
      poly = qPolyOfZPoly zs 1 ∧
      loadVal m2 i64 (argPtr + 32#64) = some cP ∧
      storeOk m2 i64 zp ∧
      loadVal (storeMem m2 i64 zp cP) i64 (argPtr + 32#64 + 16#64) =
        some (BitVec.ofNat 64 zs.length) ∧
      storeOk (storeMem m2 i64 zp cP) i64 (zp + 8#64) ∧
      loadVal (storeMem (storeMem m2 i64 zp cP) i64 (zp + 8#64) (BitVec.ofNat 64 zs.length))
        i64 (argPtr + 32#64 + 24#64) = some (BitVec.ofNat 64 alloc) ∧
      storeOk (storeMem (storeMem m2 i64 zp cP) i64 (zp + 8#64) (BitVec.ofNat 64 zs.length))
        i64 (zp + 16#64) ∧
      (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot out) dOut ⋆
        (fun mR => CaPolyReadable L st cs mR zp zs ∧
          ((cell64 zp cP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 zs.length) ⋆
            cell64 (zp + 16#64) (BitVec.ofNat 64 alloc)) ⋆
           WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ R) mR))
        (storeMem (storeMem (storeMem m2 i64 zp cP) i64 (zp + 8#64) (BitVec.ofNat 64 zs.length))
          i64 (zp + 16#64) (BitVec.ofNat 64 alloc)) := by
  obtain ⟨mZ0, mRest0, huZ0, hdZ0, hReg24, hRest0⟩ := sep_iff.mp
    (by framecalc using hCtx2 : (region zp 24 ⋆ (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆
      WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr (.nf fi poly) R)) m2)
  obtain ⟨wsZ, hwsZLen, hwsZArr⟩ := region_to_array64C 3 zp (by decide) hReg24
  rcases wsZ with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | _⟩⟩⟩
  all_goals first | simp at hwsZLen | skip
  simp only [array64] at hwsZArr
  have hZcells : (cell64 zp z0 ⋆ cell64 (zp + 8#64) z1 ⋆ cell64 (zp + 16#64) z2) mZ0 := by
    rw [show zp + 8 + 8 = zp + 16#64 by rw [BitVec.add_assoc]; rfl] at hwsZArr
    framecalc using hwsZArr
  have hArgFromRest : CaReads st mRest0 argPtr (.nf fi poly) := by
    obtain ⟨mC, mRest, hu, hd', hC, hRest⟩ := sep_iff.mp
      (by framecalc using hRest0 : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆
        (WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
          cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
         WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
         CaReadPre L st cs argPtr (.nf fi poly) R)) mRest0)
    obtain ⟨mRd, mO, hu2, hd2, hRd, hO⟩ := sep_iff.mp
      (by framecalc using hRest : (CaReadPre L st cs argPtr (.nf fi poly) R ⋆ _) mRest)
    have hCrd := caReadable_to_caReads_core (sep_iff.mpr ⟨mC, mRd, rfl, by
      rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
      by_cases hkr : k ∈ mRd
      · have hnc : k ∉ mC := fun hkc =>
          (eq_empty_iff_forall_not_mem.mp hd' k) (by
            rw [inter_eq, mem_inter_iff]; refine ⟨hkc, ?_⟩
            rw [← hu2, union_eq, mem_union_iff]; exact Or.inl hkr)
        simp [hkr, Std.ExtHashMap.getElem?_eq_none hnc]
      · simp [hkr], hC, hRd⟩)
    have hsub : memSub (mC.union mRd) mRest0 := by
      intro k v hv; rw [← hu, union_eq, getElem?_union]
      rw [union_eq, getElem?_union] at hv
      cases hmRd : mRd[k]? with
      | some vr =>
        rw [hmRd] at hv
        have hr : mRest[k]? = some vr := by
          rw [← hu2, union_eq, getElem?_union, hmRd]
          have hno : mO[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hko =>
            (eq_empty_iff_forall_not_mem.mp hd2 k) (by
              rw [inter_eq, mem_inter_iff]
              exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmRd]; rfl), hko⟩)
          simp [hno]
        rw [hr]; exact hv
      | none =>
        rw [hmRd] at hv; simp only [Option.none_or] at hv
        have hnr : mRest[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkr =>
          (eq_empty_iff_forall_not_mem.mp hd' k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl), hkr⟩)
        rw [hnr]; simp [hv]
    exact CaReads.mono_mem hsub hCrd
  obtain ⟨_, _, _, mFp, hsubFp, zs, den, hdenPos, hNormZ, hNilZ, hGcdZ, hPolyEq,
    cP, hd, hs, tail, _, hhsLen, hAl58, hDenZs, _, hFpCells⟩ := hArgFromRest
  have hsubR0m2 : memSub mRest0 m2 := by rw [← huZ0]; exact memSub_union_right
  have hden1 : den = 1 :=
    qPolyOfZPoly_den_eq_one hdenPos hNormZ hNilZ hGcdZ (by rw [← hPolyEq]; exact hPolyInt)
  rw [hden1] at hPolyEq
  let alloc := hs.length + tail.length
  have hldCR : loadVal mRest0 i64 (argPtr + 32#64) = some cP :=
    loadVal_of_memSub hsubFp (loadVal_cell64 (by framecalc using hFpCells))
  have hldLR : loadVal mRest0 i64 (argPtr + 32#64 + 16#64) = some (BitVec.ofNat 64 zs.length) :=
    loadVal_of_memSub hsubFp (loadVal_cell64 (by framecalc using hFpCells))
  have hldAR : loadVal mRest0 i64 (argPtr + 32#64 + 24#64) = some (BitVec.ofNat 64 alloc) :=
    loadVal_of_memSub hsubFp (loadVal_cell64 (by framecalc using hFpCells))
  have hPin : (cell64 zp z0 ⋆ cell64 (zp + 8#64) z1 ⋆ cell64 (zp + 16#64) z2 ⋆
      Eq mRest0) m2 := by
    have h0 := sep_iff.mpr ⟨mZ0, mRest0, huZ0, hdZ0, hZcells, (rfl : mRest0 = mRest0)⟩
    framecalc using h0
  obtain ⟨okZ0, sZ0⟩ := store_cell64 cP (by framecalc using hPin : (cell64 zp z0 ⋆ _) m2)
  obtain ⟨okZ1, sZ1⟩ := store_cell64 (BitVec.ofNat 64 zs.length)
    (by framecalc using sZ0 : (cell64 (zp + 8#64) z1 ⋆ _) (storeMem m2 i64 zp cP))
  obtain ⟨okZ2, sZ2⟩ := store_cell64 (BitVec.ofNat 64 alloc)
    (by framecalc using sZ1 : (cell64 (zp + 16#64) z2 ⋆ _)
      (storeMem (storeMem m2 i64 zp cP) i64 (zp + 8#64) (BitVec.ofNat 64 zs.length)))
  have hldL_m2a : loadVal (storeMem m2 i64 zp cP) i64 (argPtr + 32#64 + 16#64) =
      some (BitVec.ofNat 64 zs.length) := by
    obtain ⟨mR', _, hu', hd', rfl, _⟩ := sep_iff.mp
      (by framecalc using sZ0 : (Eq mRest0 ⋆ _) (storeMem m2 i64 zp cP))
    exact loadVal_of_memSub (by rw [← hu']; exact memSub_union_left hd') hldLR
  have hldA_m2b : loadVal (storeMem (storeMem m2 i64 zp cP) i64 (zp + 8#64)
      (BitVec.ofNat 64 zs.length)) i64 (argPtr + 32#64 + 24#64) =
      some (BitVec.ofNat 64 alloc) := by
    obtain ⟨mR', _, hu', hd', rfl, _⟩ := sep_iff.mp
      (by framecalc using sZ1 : (Eq mRest0 ⋆ _)
        (storeMem (storeMem m2 i64 zp cP) i64 (zp + 8#64) (BitVec.ofNat 64 zs.length)))
    exact loadVal_of_memSub (by rw [← hu']; exact memSub_union_left hd') hldAR
  let m2c := storeMem (storeMem (storeMem m2 i64 zp cP) i64 (zp + 8#64)
    (BitVec.ofNat 64 zs.length)) i64 (zp + 16#64) (BitVec.ofNat 64 alloc)
  obtain ⟨mZFin, mR0', huFin, hdFin, hZFin, rfl⟩ := sep_iff.mp
    (by dsimp only [m2c]; framecalc using sZ2 :
      ((cell64 zp cP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 zs.length) ⋆
        cell64 (zp + 16#64) (BitVec.ofNat 64 alloc)) ⋆ Eq mRest0) m2c)
  obtain ⟨mC, mRest1, hu1, hd1, hC, hRest1⟩ := sep_iff.mp
    (by framecalc using hRest0 : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆
      (WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
       (WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
        CaReadPre L st cs argPtr (.nf fi poly) R))) mRest0)
  obtain ⟨mO, mDR, hu2, hd2, ⟨hOHdr, hdO0⟩, hDR⟩ := sep_iff.mp hRest1
  obtain ⟨mDf, mRd, hu3, hd3, hDf, hArgRd, hR⟩ := sep_iff.mp hDR
  have hDisjSub : ∀ {mA mB mX : Mem 64}, mA.inter mB = ∅ → memSub mX mB → mA.inter mX = ∅ := by
    intro mA mB mX hd' hs
    rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
    by_cases hkx : k ∈ mX
    · obtain ⟨vx, hvx⟩ :=
        Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hkx)
      have hkb : k ∈ mB := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hs k vx hvx]; rfl)
      have hna : k ∉ mA := fun hka =>
        (eq_empty_iff_forall_not_mem.mp hd' k) (by rw [inter_eq, mem_inter_iff]; exact ⟨hka, hkb⟩)
      simp [hkx, Std.ExtHashMap.getElem?_eq_none hna]
    · simp [hkx]
  have hInterSymm : ∀ {mA mB : Mem 64}, mA.inter mB = ∅ → mB.inter mA = ∅ := by
    intro mA mB h; rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
    by_cases hka : k ∈ mA
    · have hnb : k ∉ mB := fun hkb =>
        (eq_empty_iff_forall_not_mem.mp h k) (by rw [inter_eq, mem_inter_iff]; exact ⟨hka, hkb⟩)
      simp [hka, Std.ExtHashMap.getElem?_eq_none hnb]
    · simp [hka]
  have hsubDR : memSub mDR mRest0 :=
    memSub_trans (m2 := mRest1) (by rw [← hu2]; exact memSub_union_right)
      (by rw [← hu1]; exact memSub_union_right)
  have hdZDR : mZFin.inter mDR = ∅ := hDisjSub hdFin hsubDR
  let mNewR := mZFin.union mDR
  have hNewFram : ((cell64 zp cP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 zs.length) ⋆
      cell64 (zp + 16#64) (BitVec.ofNat 64 alloc)) ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ R) mNewR := by
    have h0 := sep_iff.mpr
      ⟨mZFin, mDR, rfl, hdZDR, hZFin, sep_iff.mpr ⟨mDf, mRd, hu3, hd3, hDf, hR⟩⟩
    dsimp only [mNewR]; framecalc using h0
  have hsubZNR : memSub mZFin mNewR := memSub_union_left hdZDR
  have hldZ0 : loadVal mNewR i64 zp = some cP :=
    loadVal_of_memSub hsubZNR (loadVal_cell64 (by framecalc using hZFin))
  have hldZ8 : loadVal mNewR i64 (zp + 8#64) = some (BitVec.ofNat 64 zs.length) :=
    loadVal_of_memSub hsubZNR (loadVal_cell64 (by framecalc using hZFin))
  have hldZ16 : loadVal mNewR i64 (zp + 16#64) = some (BitVec.ofNat 64 alloc) :=
    loadVal_of_memSub hsubZNR (loadVal_cell64 (by framecalc using hZFin))
  have hPolyRd : CaPolyReadable L st cs mNewR zp zs := by
    rcases hArgRd with hDirect | ⟨ai, halt, rfl, hgetA⟩ | ⟨_, _, _, _, _, _, _, _, hEq, _⟩
    · obtain ⟨_, _, _, mFp', hsubFp', zs', den', _, hNormZ', _, _, _,
        cP', hd', hs', tail', _, hhsLen', _, hDenZs', _, hFpCells'⟩ := hDirect
      have hsubFp'NR : memSub mFp' mNewR :=
        memSub_trans hsubFp' (memSub_trans (m2 := mDR) (by rw [← hu3]; exact memSub_union_right)
          memSub_union_right)
      have hsubFp'R0 : memSub mFp' mRest0 :=
        memSub_trans hsubFp'
          (memSub_trans (m2 := mDR) (by rw [← hu3]; exact memSub_union_right) hsubDR)
      have hEqC : cP' = cP := Option.some.inj
        ((loadVal_of_memSub hsubFp'R0 (loadVal_cell64 (by framecalc using hFpCells'))).symm.trans
          hldCR)
      have hEqL : BitVec.ofNat 64 zs'.length = BitVec.ofNat 64 zs.length := Option.some.inj
        ((loadVal_of_memSub hsubFp'R0 (loadVal_cell64 (by framecalc using hFpCells'))).symm.trans
          hldLR)
      have hLenEq : zs'.length = zs.length := by
        have := congrArg BitVec.toNat hEqL
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hzsEq : zs' = zs := by
        apply List.ext_getElem hLenEq
        intro k hk1 hk2
        have hlt1 : k < (hs' ++ tail').length := by simp; omega
        have hlt2 : k < (hs ++ tail).length := by simp; omega
        have hl1 := loadVal_of_memSub hsubFp'R0 (loadVal_array64 hlt1
          (by framecalc using hFpCells' : (array64 cP' (hs' ++ tail') ⋆ _) mFp'))
        have hl2 := loadVal_of_memSub hsubFp (loadVal_array64 hlt2
          (by framecalc using hFpCells : (array64 cP (hs ++ tail) ⋆ _) mFp))
        rw [hEqC, List.getElem_append_left (by omega)] at hl1
        rw [List.getElem_append_left (by omega)] at hl2
        have hhsEq : hs'[k]'(by omega) = hs[k]'(by omega) := Option.some.inj (hl1.symm.trans hl2)
        have hd1' := (bigIntListDenotes_getElem_id hDenZs' hk1).2
        have hd2' := (bigIntListDenotes_getElem_id hDenZs hk2).2
        dsimp only at hd1' hd2'; rw [hhsEq] at hd1'; exact BigInt.Denotes.eq_unique hd1' hd2'
      subst hzsEq; subst hEqC
      exact Or.inl ⟨cP', hs', alloc, hNormZ, hhsLen', by dsimp only [alloc]; omega, hAl58, hDenZs',
        hldZ0, hldZ8, hldZ16, fun k hk => by
          have hlt : k < (hs' ++ tail').length := by simp; omega
          have hld := loadVal_array64 hlt
            (by framecalc using hFpCells' : (array64 cP' (hs' ++ tail') ⋆ _) mFp')
          rw [List.getElem_append_left hk] at hld
          exact loadVal_of_memSub hsubFp'NR hld⟩
    · obtain ⟨_, _, _, huC⟩ := caCtxCoreAt_unpack (R := emp) (by rw [sep_emp]; exact hC)
      obtain ⟨hsubSnap, hAtSnap⟩ := caArgArrayAt_extract_snap halt
        (by framecalc using huC : (CaArgArrayAt st L.argsPtr cs.args cs.argSnap 0 ⋆ _) mC)
      have hDisjSnapNR : (cs.argSnap ai).inter mNewR = ∅ := by
        have hdCM : mC.inter mZFin = ∅ :=
          hInterSymm (hDisjSub hdFin (by rw [← hu1]; exact memSub_union_left hd1))
        have hdCDR : mC.inter mDR = ∅ :=
          hDisjSub hd1 (by rw [← hu2]; exact memSub_union_right)
        have hdCN : mC.inter mNewR = ∅ := by
          rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
          by_cases hkn : k ∈ mNewR
          · have hnc : k ∉ mC := fun hkc => by
              rw [show mNewR = mZFin.union mDR from rfl, union_eq, mem_union_iff] at hkn
              rcases hkn with hkz | hkd
              · exact (eq_empty_iff_forall_not_mem.mp hdCM k)
                  (by rw [inter_eq, mem_inter_iff]; exact ⟨hkc, hkz⟩)
              · exact (eq_empty_iff_forall_not_mem.mp hdCDR k)
                  (by rw [inter_eq, mem_inter_iff]; exact ⟨hkc, hkd⟩)
            simp [hkn, Std.ExtHashMap.getElem?_eq_none hnc]
          · simp [hkn]
        exact hInterSymm (hDisjSub (hInterSymm hdCN) hsubSnap)
      have hEqA : cs.args[ai]'halt = .nf fi poly :=
        Option.some.inj ((List.getElem?_eq_getElem halt).symm.trans hgetA)
      rw [hEqA] at hAtSnap; unfold CaFullAt at hAtSnap; dsimp only at hAtSnap
      obtain ⟨mFp', _, huFp', hdFp', ⟨zs', den', _, hNormZ', _, _, _,
        cP', hd', hs', tail', _, hhsLen', _, hDenZs', _, hFpCells'⟩, _⟩ := sep_iff.mp
        (by framecalc using hAtSnap : (FmpqPolyAt st _ poly ⋆ _) (cs.argSnap ai))
      have hsubFp'Snap : memSub mFp' (cs.argSnap ai) := by
        rw [← huFp']; exact memSub_union_left hdFp'
      have hsubFp'R0 : memSub mFp' mRest0 :=
        memSub_trans hsubFp'Snap
          (memSub_trans hsubSnap (by rw [← hu1]; exact memSub_union_left hd1))
      have hEqC : cP' = cP := Option.some.inj
        ((loadVal_of_memSub hsubFp'R0 (loadVal_cell64 (by framecalc using hFpCells'))).symm.trans
          hldCR)
      have hEqL : BitVec.ofNat 64 zs'.length = BitVec.ofNat 64 zs.length := Option.some.inj
        ((loadVal_of_memSub hsubFp'R0 (loadVal_cell64 (by framecalc using hFpCells'))).symm.trans
          hldLR)
      have hLenEq : zs'.length = zs.length := by
        have := congrArg BitVec.toNat hEqL
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this
      have hzsEq : zs' = zs := by
        apply List.ext_getElem hLenEq
        intro k hk1 hk2
        have hlt1 : k < (hs' ++ tail').length := by simp; omega
        have hlt2 : k < (hs ++ tail).length := by simp; omega
        have hl1 := loadVal_of_memSub hsubFp'R0 (loadVal_array64 hlt1
          (by framecalc using hFpCells' : (array64 cP' (hs' ++ tail') ⋆ _) mFp'))
        have hl2 := loadVal_of_memSub hsubFp (loadVal_array64 hlt2
          (by framecalc using hFpCells : (array64 cP (hs ++ tail) ⋆ _) mFp))
        rw [hEqC, List.getElem_append_left (by omega)] at hl1
        rw [List.getElem_append_left (by omega)] at hl2
        have hhsEq : hs'[k]'(by omega) = hs[k]'(by omega) := Option.some.inj (hl1.symm.trans hl2)
        have hd1' := (bigIntListDenotes_getElem_id hDenZs' hk1).2
        have hd2' := (bigIntListDenotes_getElem_id hDenZs hk2).2
        dsimp only at hd1' hd2'; rw [hhsEq] at hd1'; exact BigInt.Denotes.eq_unique hd1' hd2'
      subst hzsEq; subst hEqC
      refine Or.inr (Or.inr ⟨ai, fi, poly, halt, hgetA, hDisjSnapNR,
        cP', hs', alloc, hNormZ, hhsLen', by dsimp only [alloc]; omega, hAl58, hDenZs',
        loadVal_of_memSub memSub_union_right hldZ0,
        loadVal_of_memSub memSub_union_right hldZ8,
        loadVal_of_memSub memSub_union_right hldZ16, fun k hk => ?_⟩)
      have hlt : k < (hs' ++ tail').length := by simp; omega
      have hld := loadVal_array64 hlt
        (by framecalc using hFpCells' : (array64 cP' (hs' ++ tail') ⋆ _) mFp')
      rw [List.getElem_append_left hk] at hld
      exact loadVal_of_memSub (memSub_trans hsubFp'Snap (memSub_union_left hDisjSnapNR)) hld
    · cases hEq
  have hm2cPack : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot out) dOut ⋆
      (fun mR => CaPolyReadable L st cs mR zp zs ∧
        ((cell64 zp cP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 zs.length) ⋆
          cell64 (zp + 16#64) (BitVec.ofNat 64 alloc)) ⋆
         WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ R) mR)) m2c := by
    have h0 : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot out) dOut ⋆
        Eq mNewR) m2c := by
      have hOInit : WithDom (FmpzMpolyInitSlot out) dOut mO :=
        ⟨Or.inl ⟨0#64, 0#64, BitVec.ofNat 64 es.length, hOHdr⟩, hdO0⟩
      have hSep : ((CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot out) dOut) ⋆
          Eq mNewR) m2c := by
        have hdCO : mC.inter mO = ∅ :=
          hDisjSub hd1 (by rw [← hu2]; exact memSub_union_left hd2)
        have hCO : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot out) dOut)
            (mC.union mO) := sep_iff.mpr ⟨mC, mO, rfl, hdCO, hC, hOInit⟩
        have hdCON : (mC.union mO).inter mNewR = ∅ := by
          have hdZM : mZFin.inter (mC.union mO) = ∅ :=
            hDisjSub hdFin (by
              intro k v hv; rw [← hu1, union_eq, getElem?_union]
              rw [union_eq, getElem?_union] at hv
              cases hmO : mO[k]? with
              | some vo =>
                rw [hmO] at hv
                have hr : mRest1[k]? = some vo := by
                  rw [← hu2, union_eq, getElem?_union, hmO]
                  have hnd : mDR[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkd =>
                    (eq_empty_iff_forall_not_mem.mp hd2 k) (by
                      rw [inter_eq, mem_inter_iff]
                      exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmO]; rfl), hkd⟩)
                  simp [hnd]
                rw [hr]; exact hv
              | none =>
                rw [hmO] at hv; simp only [Option.none_or] at hv
                have hnr : mRest1[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkr =>
                  (eq_empty_iff_forall_not_mem.mp hd1 k) (by
                    rw [inter_eq, mem_inter_iff]
                    exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl), hkr⟩)
                rw [hnr]; simp [hv])
          have hdDRM : mDR.inter (mC.union mO) = ∅ := by
            rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
            by_cases hku : k ∈ mC.union mO
            · have hnd : mDR[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkd => by
                rw [union_eq, mem_union_iff] at hku
                rcases hku with hkc | hko
                · exact (eq_empty_iff_forall_not_mem.mp hd1 k) (by
                    rw [inter_eq, mem_inter_iff]; refine ⟨hkc, ?_⟩
                    rw [← hu2, union_eq, mem_union_iff]; exact Or.inr hkd)
                · exact (eq_empty_iff_forall_not_mem.mp hd2 k)
                    (by rw [inter_eq, mem_inter_iff]; exact ⟨hko, hkd⟩)
              simp [hnd]
            · have hnc : k ∉ mC := fun h => hku (by rw [union_eq, mem_union_iff]; exact Or.inl h)
              have hno : k ∉ mO := fun h => hku (by rw [union_eq, mem_union_iff]; exact Or.inr h)
              simp [hnc, hno]
          apply hInterSymm; rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
          by_cases hku : k ∈ mC.union mO
          · have hnn : mNewR[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkn => by
              rw [show mNewR = mZFin.union mDR from rfl, union_eq, mem_union_iff] at hkn
              rcases hkn with hkz | hkd
              · exact (eq_empty_iff_forall_not_mem.mp hdZM k)
                  (by rw [inter_eq, mem_inter_iff]; exact ⟨hkz, hku⟩)
              · exact (eq_empty_iff_forall_not_mem.mp hdDRM k)
                  (by rw [inter_eq, mem_inter_iff]; exact ⟨hkd, hku⟩)
            simp [hnn]
          · simp only [hku, ↓reduceIte]
        have huCON : (mC.union mO).union mNewR = m2c := by
          rw [← huFin, ← hu1, ← hu2]; ext k
          simp only [mNewR, union_eq, getElem?_union]
          cases hDRk : mDR[k]? with
          | some vd =>
            have hOk : mO[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hko =>
              (eq_empty_iff_forall_not_mem.mp hd2 k) (by
                rw [inter_eq, mem_inter_iff]
                exact ⟨hko, Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hDRk]; rfl)⟩)
            have hCk : mC[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkc =>
              (eq_empty_iff_forall_not_mem.mp hd1 k) (by
                rw [inter_eq, mem_inter_iff]; refine ⟨hkc, ?_⟩
                rw [← hu2, union_eq, mem_union_iff]
                exact Or.inr (Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hDRk]; rfl)))
            have hZk : mZFin[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkz =>
              (eq_empty_iff_forall_not_mem.mp hdZDR k) (by
                rw [inter_eq, mem_inter_iff]
                exact ⟨hkz, Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hDRk]; rfl)⟩)
            simp [hOk, hCk, hZk]
          | none =>
            cases hZk : mZFin[k]? with
            | some vz =>
              have hOk : mO[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hko =>
                (eq_empty_iff_forall_not_mem.mp hdFin k) (by
                  rw [inter_eq, mem_inter_iff]
                  refine ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hZk]; rfl), ?_⟩
                  rw [← hu1, ← hu2, union_eq, mem_union_iff, union_eq, mem_union_iff]
                  exact Or.inr (Or.inl hko))
              have hCk : mC[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkc =>
                (eq_empty_iff_forall_not_mem.mp hdFin k) (by
                  rw [inter_eq, mem_inter_iff]
                  refine ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hZk]; rfl), ?_⟩
                  rw [← hu1, union_eq, mem_union_iff]; exact Or.inl hkc)
              simp [hOk, hCk]
            | none => simp
        exact sep_iff.mpr ⟨mC.union mO, mNewR, huCON, hdCON, hCO, rfl⟩
      framecalc using hSep
    have h1 := sep_mono
      (P' := fun mR => CaPolyReadable L st cs mR zp zs ∧
        ((cell64 zp cP ⋆ cell64 (zp + 8#64) (BitVec.ofNat 64 zs.length) ⋆
          cell64 (zp + 16#64) (BitVec.ofNat 64 alloc)) ⋆
         WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ R) mR)
      (fun _ h => by subst h; exact ⟨hPolyRd, hNewFram⟩)
      (by framecalc using h0 : (Eq mNewR ⋆ _) m2c)
    framecalc using h1
  exact ⟨zs, cP, alloc, hPolyEq, loadVal_of_memSub hsubR0m2 hldCR, okZ0, hldL_m2a, okZ1, hldA_m2b,
    okZ2, hm2cPack⟩

private theorem ca_extract_reads_id {L : CaCtxLayout} {ctx argPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {arg : CaElemRef} {R0 R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ CaReadPre L st cs argPtr arg R ⋆ R0) m) :
    CaReads st m argPtr arg := by
  obtain ⟨mC, mRest, hu, hd, hC, hRest⟩ := sep_iff.mp
    (by framecalc using hm :
      (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ (CaReadPre L st cs argPtr arg R ⋆ R0)) m)
  obtain ⟨mRd, mO, hu2, hd2, hRd, _⟩ := sep_iff.mp hRest
  have hCrd := caReadable_to_caReads_core (sep_iff.mpr ⟨mC, mRd, rfl, by
    rw [inter_eq]; ext k; simp only [getElem?_inter, getElem?_empty]
    by_cases hkr : k ∈ mRd
    · have hnc : k ∉ mC := fun hkc =>
        (eq_empty_iff_forall_not_mem.mp hd k) (by
          rw [inter_eq, mem_inter_iff]; refine ⟨hkc, ?_⟩
          rw [← hu2, union_eq, mem_union_iff]; exact Or.inl hkr)
      simp [hkr, Std.ExtHashMap.getElem?_eq_none hnc]
    · simp [hkr], hC, hRd⟩)
  have hsub : memSub (mC.union mRd) m := by
    intro k v hv; rw [← hu, union_eq, getElem?_union]; rw [union_eq, getElem?_union] at hv
    cases hmRd : mRd[k]? with
    | some vr =>
      rw [hmRd] at hv
      have hr : mRest[k]? = some vr := by
        rw [← hu2, union_eq, getElem?_union, hmRd]
        have hno : mO[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hko =>
          (eq_empty_iff_forall_not_mem.mp hd2 k) (by
            rw [inter_eq, mem_inter_iff]
            exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hmRd]; rfl), hko⟩)
        simp [hno]
      rw [hr]; exact hv
    | none =>
      rw [hmRd] at hv; simp only [Option.none_or] at hv
      have hnr : mRest[k]? = none := Std.ExtHashMap.getElem?_eq_none fun hkr =>
        (eq_empty_iff_forall_not_mem.mp hd k) (by
          rw [inter_eq, mem_inter_iff]
          exact ⟨Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl), hkr⟩)
      rw [hnr]; simp [hv]
  exact CaReads.mono_mem hsub hCrd

private theorem ca_arg_init_hdr_id {L : CaCtxLayout} {ctx out argPtr dstF : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {arg : CaElemRef} {es : List Nat}
    {dOut dF : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot out) dOut ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr arg R) m) :
    let m1 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 out 0#64)
      i64 (out + 8#64) 0#64) i64 (out + 16#64) 0#64) i64 (out + 24#64) 0#64)
      i64 (out + 32#64) (BitVec.ofNat 64 es.length)
    loadVal m i64 (dstF + 8#64) = some (BitVec.ofNat 64 es.length) ∧
    storeOk m i64 out ∧ storeOk (storeMem m i64 out 0#64) i64 (out + 8#64) ∧
    storeOk (storeMem (storeMem m i64 out 0#64) i64 (out + 8#64) 0#64) i64 (out + 16#64) ∧
    storeOk (storeMem (storeMem (storeMem m i64 out 0#64) i64 (out + 8#64) 0#64)
      i64 (out + 16#64) 0#64) i64 (out + 24#64) ∧
    storeOk (storeMem (storeMem (storeMem (storeMem m i64 out 0#64) i64 (out + 8#64) 0#64)
      i64 (out + 16#64) 0#64) i64 (out + 24#64) 0#64) i64 (out + 32#64) ∧
    (CaCtxCoreAt L ctx st ar cs 1 0 ⋆
      WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr arg R) m1 := by
  dsimp only
  have hldDstLen : loadVal m i64 (dstF + 8#64) = some (BitVec.ofNat 64 es.length) := by
    have hm' := withDom_elim (by framecalc using hm :
      (WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ _) m)
    obtain ⟨mDf, _, hu, hd, ⟨_, _, _, _, _, _, _, hDf⟩, _⟩ := sep_iff.mp hm'
    exact loadVal_of_memSub (by rw [← hu]; exact memSub_union_left hd)
      (loadVal_cell64 (by framecalc using hDf))
  obtain ⟨w0, w1, w2, w3, w4, hdOut, hm5⟩ := fmpzMpolyInitSlot_unpack_id
    (by framecalc using hm : (WithDom (FmpzMpolyInitSlot out) dOut ⋆ _) m)
  obtain ⟨ok0, ok1, ok2, ok3, ok4, s4⟩ := ca_store5_id (v0 := 0#64) (v1 := 0#64) (v2 := 0#64)
    (v3 := 0#64) (v4 := BitVec.ofNat 64 es.length) hm5
  let m1 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 out 0#64) i64 (out + 8#64) 0#64)
    i64 (out + 16#64) 0#64) i64 (out + 24#64) 0#64) i64 (out + 32#64) (BitVec.ofNat 64 es.length)
  have h0 := fmpzMpolyHdr_pack_id hdOut
    (by dsimp only [m1]; framecalc using s4 : (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆
      cell64 (out + 16#64) 0#64 ⋆ cell64 (out + 24#64) 0#64 ⋆
      cell64 (out + 32#64) (BitVec.ofNat 64 es.length) ⋆ _) m1)
  exact ⟨hldDstLen, ok0, ok1, ok2, ok3, ok4, by dsimp only [m1] at h0; framecalc using h0⟩

private theorem ca_rat_fit_unpack_id {L : CaCtxLayout} {ctx out argPtr dstF cOut eOut : BitVec 64}
    {st : PoolState} {ar1 : ArenaState} {cs : CaCtxState} {q : Rat} {es : List Nat}
    {alloc : Nat} {cs0 : List (BitVec 64)} {es0 : List (BitVec 32)} {dOut1 dF : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m2 : Mem 64}
    (hAl28 : alloc < 2 ^ 28) (hes24 : es.length < 2 ^ 24)
    (hcs0Len : cs0.length = alloc) (hes0Len : es0.length = alloc * es.length)
    (hCtx2W : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆
      WithDom (cell64 out cOut ⋆ cell64 (out + 8#64) eOut ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) (BitVec.ofNat 64 alloc) ⋆
        cell64 (out + 32#64) (BitVec.ofNat 64 es.length) ⋆
        array64 cOut cs0 ⋆ array (t := i32) eOut es0) dOut1 ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr (.rat q) R) m2) :
    4 * (alloc * es.length) ≤ 2 ^ 64 ∧
    (∀ k, dOut1 k ↔ inRange out 40 k ∨ inRange cOut (8 * alloc) k ∨
      inRange eOut (4 * (alloc * es.length)) k) ∧
    ((CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆
      (cell64 out cOut ⋆ cell64 (out + 8#64) eOut ⋆ cell64 (out + 16#64) 0#64 ⋆
       cell64 (out + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (out + 32#64) (BitVec.ofNat 64 es.length) ⋆
       array64 cOut cs0 ⋆ array (t := i32) eOut es0) ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr (.rat q) R) m2) ∧
    ∃ hNum2 : BitVec 64, BigInt.Denotes st hNum2 q.num ∧
      loadVal m2 i64 (argPtr + 16#64) = some hNum2 := by
  obtain ⟨mP2, mRest2, huP2, hdP2, ⟨hBuf2, hdOut1⟩, hRest2⟩ := sep_iff.mp
    (by framecalc using hCtx2W : (WithDom _ dOut1 ⋆ _) m2)
  have hesFit : 4 * (alloc * es.length) ≤ 2 ^ 64 := by
    have : alloc * es.length < 2 ^ 28 * 2 ^ 24 := Nat.mul_lt_mul_of_lt_of_lt hAl28 hes24; omega
  have hDomBuf2 := fmpzMpolyBufCells_memDom_id (by omega) (by rw [hes0Len]; exact hesFit) hBuf2
  rw [hcs0Len, hes0Len] at hDomBuf2
  have hD1Eq : ∀ k, dOut1 k ↔ inRange out 40 k ∨ inRange cOut (8 * alloc) k ∨
      inRange eOut (4 * (alloc * es.length)) k := fun k => (hdOut1 k).symm.trans (hDomBuf2 k)
  have hFlat : (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆
      (cell64 out cOut ⋆ cell64 (out + 8#64) eOut ⋆ cell64 (out + 16#64) 0#64 ⋆
       cell64 (out + 24#64) (BitVec.ofNat 64 alloc) ⋆
       cell64 (out + 32#64) (BitVec.ofNat 64 es.length) ⋆
       array64 cOut cs0 ⋆ array (t := i32) eOut es0) ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr (.rat q) R) m2 := by
    have h0 := sep_iff.mpr ⟨mP2, mRest2, huP2, hdP2, hBuf2, hRest2⟩; framecalc using h0
  obtain ⟨_, _, mBr2, hsubBr2, hNum2, _, hBr2C, hNum2D, _⟩ :=
    ca_extract_reads_id (m := m2) (by framecalc using hFlat)
  exact ⟨hesFit, hD1Eq, hFlat, hNum2, hNum2D,
    loadVal_of_memSub hsubBr2 (loadVal_cell64 (by framecalc using hBr2C))⟩

private theorem ca_mpolyq_is_one_pre_id {L : CaCtxLayout} {ctx out argPtr dstF : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {Nx Dx : FmpzMpoly}
    {es : List Nat} {dOut dF : BitVec 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆
      WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr (.mpolyQ fi Nx Dx) R) m1) :
    ∃ FP : Mem 64 → Prop,
      (BiPool.At L.poolPtr st ⋆ (fun mR =>
        FmpzMpolyReads st mR (argPtr + 104#64) Dx ∧
        (FP ⋆ WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
          cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
          WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
          CaReadPre L st cs argPtr (.mpolyQ fi Nx Dx) R) mR)) m1 := by
  obtain ⟨FP, hSpP, hSnapP, _⟩ := caCtxCoreAt_split_pool (m := m1)
    (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m1)
  refine ⟨FP, ?_⟩
  obtain ⟨mPool, mR, hu, hd, hPool, hR⟩ := sep_iff.mp
    (by framecalc using hSpP :
      (BiPool.At L.poolPtr st ⋆
       (FP ⋆ WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
         cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
        WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
        CaReadPre L st cs argPtr (.mpolyQ fi Nx Dx) R)) m1)
  refine sep_iff.mpr ⟨mPool, mR, hu, hd, hPool, ?_, hR⟩
  obtain ⟨mF, mRest, huF, hdF, hF, hRest⟩ := sep_iff.mp
    (by framecalc using hR :
      (FP ⋆ (WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
       WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
       CaReadPre L st cs argPtr (.mpolyQ fi Nx Dx) R)) mR)
  obtain ⟨mRd, _, huRd, hdRd, ⟨hArgRd, _⟩, _⟩ := sep_iff.mp
    (by framecalc using hRest : (CaReadPre L st cs argPtr (.mpolyQ fi Nx Dx) R ⋆ _) mRest)
  have hsubRdR : memSub mRd mR :=
    memSub_trans (m2 := mRest) (by rw [← huRd]; exact memSub_union_left hdRd)
      (by rw [← huF]; exact memSub_union_right)
  have hsubFR : memSub mF mR := by rw [← huF]; exact memSub_union_left hdF
  have hAddr104 : argPtr + 64#64 + 40#64 = argPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
  rcases hArgRd with hDirect | ⟨ai, halt, rfl, hgetA⟩ | hSh
  · obtain ⟨_, _, _, _, _, mD, hsubD, hAtD⟩ := hDirect
    rw [hAddr104] at hAtD; exact ⟨mD, memSub_trans hsubD hsubRdR, hAtD⟩
  · obtain ⟨hsubSnap, hAtSnap⟩ := hSnapP mF hF ai halt
    have hEqA : cs.args[ai]'halt = .mpolyQ fi Nx Dx :=
      Option.some.inj ((List.getElem?_eq_getElem halt).symm.trans hgetA)
    rw [hEqA] at hAtSnap
    obtain ⟨_, _, _, _, _, mD, hsubD, hAtD⟩ :=
      caFullAt_to_caReads (R := emp) (m := cs.argSnap ai) (by framecalc using hAtSnap)
    rw [hAddr104] at hAtD
    exact ⟨mD, memSub_trans hsubD (memSub_trans hsubSnap hsubFR), hAtD⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hxEq, _, _, _, _, hDenSh, _⟩ := hSh
    cases hxEq; obtain ⟨mD, hsubD, hAtD⟩ := hDenSh
    exact ⟨mD, memSub_trans hsubD hsubRdR, hAtD⟩

private theorem ca_mpolyq_remap_pre_id {L : CaCtxLayout} {ctx out argPtr dstF : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {Nx Dx : FmpzMpoly}
    {sf : CaFieldEntry} {es : List Nat} {dOut dF : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m1 : Mem 64} (hgetF : cs.fields[fi]? = some sf)
    (hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆
      WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
      WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
      CaReadPre L st cs argPtr (.mpolyQ fi Nx Dx) R) m1) :
    (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ WithDom (FmpzMpolyInitSlot out) dOut ⋆
      (fun mR =>
        (FmpzMpolyReads st mR (argPtr + 64#64) Nx ∨
         ∃ xPtr fi0 Nx0 Dx0, CaReadable L st cs mR xPtr (.mpolyQ fi0 Nx0 Dx0) ∧
           ((argPtr + 64#64 = xPtr + 64#64 ∧ Nx = Nx0) ∨
            (argPtr + 64#64 = xPtr + 104#64 ∧ Nx = Dx0))) ∧
        CaFieldReadable L st cs mR (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) sf ∧
        CaFieldReadable L st cs mR dstF (.mpoly es [] false 1 []) ∧
        (WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ R) mR)) m1 := by
  obtain ⟨mC, mRest, hu, hd, hC, hRest⟩ := sep_iff.mp
    (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆
      (WithDom (cell64 out 0#64 ⋆ cell64 (out + 8#64) 0#64 ⋆ cell64 (out + 16#64) 0#64 ⋆
        cell64 (out + 24#64) 0#64 ⋆ cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) dOut ⋆
       (WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
        CaReadPre L st cs argPtr (.mpolyQ fi Nx Dx) R))) m1)
  obtain ⟨mO, mDR, huO, hdO, ⟨hOHdr, hdO0⟩, hDR⟩ := sep_iff.mp hRest
  obtain ⟨mDf, mRd, huDf, hdDf, hDf, hArgRd, hR⟩ := sep_iff.mp hDR
  have hSlotOut : WithDom (FmpzMpolyInitSlot out) dOut mO :=
    ⟨Or.inl ⟨0#64, 0#64, BitVec.ofNat 64 es.length, hOHdr⟩, hdO0⟩
  let PRem : Mem 64 → Prop := fun mR =>
    (FmpzMpolyReads st mR (argPtr + 64#64) Nx ∨
     ∃ xPtr fi0 Nx0 Dx0, CaReadable L st cs mR xPtr (.mpolyQ fi0 Nx0 Dx0) ∧
       ((argPtr + 64#64 = xPtr + 64#64 ∧ Nx = Nx0) ∨
        (argPtr + 64#64 = xPtr + 104#64 ∧ Nx = Dx0))) ∧
    CaFieldReadable L st cs mR (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) sf ∧
    CaFieldReadable L st cs mR dstF (.mpoly es [] false 1 []) ∧
    (WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ R) mR
  have hDR' : PRem mDR :=
    ⟨Or.inr ⟨argPtr, fi, Nx, Dx,
        CaReadable.mono_mem (by rw [← huDf]; exact memSub_union_right) hArgRd, Or.inl ⟨rfl, rfl⟩⟩,
      Or.inr ⟨fi, hgetF, by rw [bv64_mul_nat_ofNat 96 fi]⟩,
      Or.inl ⟨mDf, by rw [← huDf]; exact memSub_union_left hdDf, hDf.1⟩,
      sep_iff.mpr ⟨mDf, mRd, huDf, hdDf, hDf, hR⟩⟩
  have hRest' : (WithDom (FmpzMpolyInitSlot out) dOut ⋆ PRem) mRest :=
    sep_iff.mpr ⟨mO, mDR, huO, hdO, hSlotOut, hDR'⟩
  have hPack : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆
      (WithDom (FmpzMpolyInitSlot out) dOut ⋆ PRem)) m1 :=
    sep_iff.mpr ⟨mC, mRest, hu, hd, hC, hRest'⟩
  dsimp only [PRem] at hPack; rw [sep_assoc]; exact hPack

private theorem ca_arg_mpoly_remap_eval_id {cs : CaCtxState} {fi : Nat}
    {es esS : List Nat} {idS : List FmpzMpoly} {ivS : Bool} {sS : Int} {vpS : FmpzPoly}
    {Nx Dx outP : FmpzMpoly} (hesIn : ∀ i ∈ es, i < cs.exts.length)
    (hgetF : cs.fields[fi]? = some (.mpoly esS idS ivS sS vpS))
    (hSfWf : (CaFieldEntry.mpoly esS idS ivS sS vpS).Wf cs.exts)
    (hSfSc : (CaFieldEntry.mpoly esS idS ivS sS vpS).scale = 1)
    (hDxOne : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩])
    (hEvR : ∀ extEnv : Nat → CComplex,
      evalMpolyC outP (fun j => match (CaFieldEntry.mpoly es [] false 1 []).extIdxs[j]? with
        | some e => extEnv e | none => (0, 0)) =
      evalMpolyC Nx (fun v => match (CaFieldEntry.mpoly esS idS ivS sS vpS).extIdxs[v]? with
        | some e => extEnv e | none => (0, 0))) :
    ∀ z : CComplex, caDen cs.toRef (.mpolyQ fi Nx Dx) = some z →
      evalMpolyC outP ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env = z := by
  intro z hz
  let sf : CaFieldEntry := .mpoly esS idS ivS sS vpS
  let extEnv : Nat → CComplex := fun e =>
    match cs.exts[e]? with | some ent => ent.kind.denote | none => (0, 0)
  have hEnvD : ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env =
      fun j => match (CaFieldEntry.mpoly es [] false 1 []).extIdxs[j]? with
        | some e => extEnv e | none => (0, 0) := by
    funext j; unfold CaFieldRef.env CaFieldEntry.toRef CaFieldEntry.extIdxs
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_map]
    cases hj : es[j]? with
    | none => rfl
    | some e =>
      have heLt : e < cs.exts.length := hesIn e (List.mem_of_getElem? hj)
      simp only [Option.map_some, List.getElem?_eq_getElem heLt, extEnv]
  have hEnvS : (sf.toRef cs.exts).env =
      fun v => match sf.extIdxs[v]? with | some e => extEnv e | none => (0, 0) := by
    funext v; unfold CaFieldRef.env; dsimp only [sf, CaFieldEntry.toRef, CaFieldEntry.extIdxs]
    cases ivS with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_map]
      cases hv : esS[v]? with
      | none => rfl
      | some e =>
        have heLt : e < cs.exts.length := hSfWf.2.1 e (List.mem_of_getElem? hv)
        simp only [Option.map_some, List.getElem?_eq_getElem heLt, extEnv]
    | true =>
      have hs1 : sS = 1 := by simpa [sf, CaFieldEntry.scale] using hSfSc
      subst hs1; simp only [↓reduceIte, List.getElem?_map]
      cases hv : esS[v]? with
      | none => rfl
      | some e =>
        simp only [Option.map_some, CaExtKind.denote, Rat.intCast_one, CReal.ofRat_one, extEnv]
        exact one_cMul_pair _
  have hRemEq : evalMpolyC outP ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env =
      evalMpolyC Nx (sf.toRef cs.exts).env := by
    rw [hEnvD, hEnvS]; exact hEvR extEnv
  rw [hRemEq]; dsimp only [sf]
  have hDxEv : evalMpolyC Dx (CaFieldEntry.toRef cs.exts (.mpoly esS idS ivS sS vpS)).env =
      (1, 0) := by
    have h1 := evalMpolyC_const
      (CaFieldEntry.toRef cs.exts (.mpoly esS idS ivS sS vpS)).env Dx.nvars 1
    unfold evalMpolyC at h1 ⊢; rw [hDxOne]; exact h1
  have h1nz : ((1, 0) : CComplex) ≠ (0, 0) := by
    intro h; have := congrArg Prod.fst h; dsimp only at this
    exact cReal_one_ne_zero_id this
  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hgetF, Option.map_some,
    hDxEv, h1nz, ↓reduceIte, caComplexDiv_one_id, Option.some.injEq] at hz
  exact hz

public section

/-! ## 16. `ca_arg_to_integral_mpoly_wp` -/

theorem ca_arg_to_integral_mpoly_wp (Γ : Env)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hVarPos : Γ.Has "ca_field_var_pos" caFieldVarPosFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFromPoly : Γ.Has "ca_mpoly_from_fmpz_poly_var" caMpolyFromFmpzPolyVarFullSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hRemap : Γ.Has "ca_mpoly_remap" caMpolyRemapFullSpec) :
    ∀ xs m Q X, caArgToIntegralMpolyFullSpec xs m Q X →
      Func.wp Γ ca_arg_to_integral_mpoly.body xs m Q X := by
  rintro ⟨ctx, out, argPtr, dstF, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, arg, es, dOut, dF, R, hst, har, hargWf, hargSc, hesIn, hes24, hm, hQ⟩
  have hwf : cs.Wf L := (caCtxCoreAt_unpack (by framecalc using hm :
    (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m)).1
  have hEcap64 : cs.exts.length < 2 ^ 64 := by have := hwf.1.2.2.2.2.1; have := hwf.2.1; omega
  have hesNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hldDstLen, ok0, ok1, ok2, ok3, ok4, hm1W⟩ := ca_arg_init_hdr_id hm
  let m1 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 out 0#64) i64 (out + 8#64) 0#64)
    i64 (out + 16#64) 0#64) i64 (out + 24#64) 0#64) i64 (out + 32#64) (BitVec.ofNat 64 es.length)
  change (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _ ⋆ _ ⋆ _) m1 at hm1W
  have hRet0 : ∀ (st' : PoolState) (ar' : ArenaState) (dOut' : BitVec 64 → Prop) (m' : Mem 64),
      CaPolyStep st st' ar ar' → ar.Conserves ar' dOut dOut' →
      (CaCtxCoreAt L ctx st' ar' cs 1 0 ⋆ WithDom (FmpzMpolySlot out) dOut' ⋆
       WithDom (CaFieldFullAt st' dstF (.mpoly es [] false 1 [])) dF ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' dOut' m' hStep hCons hm' =>
      (hQ 0#64 st' ar' dOut' ⟨0, []⟩ m' (Or.inl rfl) hStep hCons).2 rfl hm'
  have hRet0Early : Q (0#64, ()) m1 := by
    have hSl := withDom_mono_pred (fun _ hx => fmpzMpolyEmpty_to_slot_id hx)
      (by framecalc using hm1W : (WithDom _ dOut ⋆ _) m1)
    have hDrop := sep_mono (P' := R) (fun _ h => h.2)
      (by framecalc using hSl : (CaReadPre L st cs argPtr arg R ⋆ _) m1)
    exact hRet0 st ar dOut m1 ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
      (ArenaState.Conserves.refl ar dOut) (by framecalc using hDrop)
  have hArgReads1 : CaReads st m1 argPtr arg :=
    ca_extract_reads_id (m := m1) (by framecalc using hm1W)
  have hldFields1 : loadVal m1 i64 (ctx + 48#64) = some L.fieldsPtr :=
    caCtxCoreAt_load_fields (by framecalc using hm1W)
  dsimp only [Func.wp, ca_arg_to_integral_mpoly, ca_arg_to_integral_mpoly_body]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.polyPtr, caCtxCoreAt_load_poly (by framecalc using hm), ?_⟩
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.poolPtr, caCtxCoreAt_load_pool_id (by framecalc using hm), ?_⟩
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.polyPtr, caCtxCoreAt_load_poly (by framecalc using hm), ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]
  refine ⟨L.arenaPtr, caCtxCoreAt_load_arena (by framecalc using hm), ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨BitVec.ofNat 64 es.length, hldDstLen, ?_⟩
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok0, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok1, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok2, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok3, ?_⟩
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok4, ?_⟩
  cases arg with
  | special tag =>
    obtain ⟨_, hldSp, _⟩ := hArgReads1
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨BitVec.ofNat 64 tag, hldSp, ?_⟩
    fbranch hSpNz hSpZ
    · exact hRet0Early
    · have h0 := congrArg BitVec.toNat hSpZ
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hargWf.2,
        show (0 : BitVec 64).toNat = 0 from rfl] at h0
      have hpos := hargWf.1; omega
  | rat q =>
    obtain ⟨hldFi, hldSp, mBr, hsubBr, hNum, hDen, hBrCells, hNumD, hDenD⟩ := hArgReads1
    have hldQnum : loadVal m1 i64 (argPtr + 16#64) = some hNum :=
      loadVal_of_memSub hsubBr (loadVal_cell64 (by framecalc using hBrCells))
    have hldQden : loadVal m1 i64 (argPtr + 16#64 + 8#64) = some hDen :=
      loadVal_of_memSub hsubBr (loadVal_cell64 (by framecalc using hBrCells))
    have h0lt : 0 < cs.fields.length := by
      cases h : cs.fields with
      | nil => have := hwf.2.2.2.2.1; rw [h] at this; cases this
      | cons _ _ => exact Nat.zero_lt_succ _
    have hldKind0 : loadVal m1 i64 (L.fieldsPtr + 0#64 * 96#64) = some 0#64 := by
      have h0 := caCtxCoreAt_load_field_kind (m := m1) h0lt (by framecalc using hm1W)
      have hf0 : cs.fields[0]'h0lt = .qq :=
        Option.some.inj ((List.getElem?_eq_getElem h0lt).symm.trans hwf.2.2.2.2.1)
      rw [hf0] at h0; simpa [caFieldKindBv] using h0
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h0; · exact absurd rfl hbad
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨L.fieldsPtr, hldFields1, ?_⟩
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨0#64, hldFi, ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨0#64, by simpa using hldKind0, ?_⟩
    fbranch _hQq hbadQq
    · rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      rw [wp_load]; dsimp only [Arg.val]
      refine ⟨hDen, by
        rw [show argPtr + 16#64 + 8#64 = argPtr + 24#64 by rw [BitVec.add_assoc]; rfl] at hldQden
        exact hldQden, ?_⟩
      obtain ⟨FP, hSpP, _, _⟩ := caCtxCoreAt_split_pool (m := m1)
        (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m1)
      refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, (q.den : Int), 1, _, hst, hDenD, bigInt_denotes_one_id st,
        by dsimp only [m1] at hSpP; framecalc using hSpP, ?_⟩
      fbranch hDenNe hDenEq
      · exact hRet0Early
      · have hqDen1 : q.den = 1 := by
          have h := (cmpInt64_eq_zero_iff (q.den : Int) 1).mp hDenEq; omega
        have hqEq : q = (q.num : Rat) := rat_eq_intCast_of_den_eq_one hqDen1
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
        rw [wp_load]; dsimp only [Arg.val]; refine ⟨hNum, hldQnum, ?_⟩
        fbranch hNumZ hNumNz
        · have hqn0 : q.num = 0 := (BigInt.Denotes.eq_one_iff hNumD).mp hNumZ
          have hq0 : q = 0 := by rw [hqEq, hqn0]; rfl
          have hAt0 := withDom_mono_pred
            (fun _ hx => fmpzMpolyEmpty_to_at_id (st := st) (nv := es.length) hx)
            (by framecalc using hm1W : (WithDom _ dOut ⋆ _) m1)
          have hDrop := sep_mono (P' := R) (fun _ h => h.2)
            (by framecalc using hAt0 : (CaReadPre L st cs argPtr (.rat q) R ⋆ _) m1)
          exact (hQ 1#64 st ar dOut ⟨es.length, []⟩ m1 (Or.inr rfl)
            ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
            (ArenaState.Conserves.refl ar dOut)).1 rfl rfl
            (fun z hz => by
              simp only [caDen, hq0, CReal.ofRat_zero, Option.some.injEq] at hz
              rw [← hz]; rfl)
            (by framecalc using hDrop)
        · have hqnNz : q.num ≠ 0 := fun h => hNumNz ((BigInt.Denotes.eq_one_iff hNumD).mpr h)
          obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m1)
            (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m1)
          have hFitPre : (FlintArenaAt L.arenaPtr ar ⋆
              WithDom (fun m0 => ∃ c e : BitVec 64, (cell64 out c ⋆ cell64 (out + 8#64) e ⋆
                cell64 (out + 16#64) 0#64 ⋆ cell64 (out + 24#64) 0#64 ⋆
                cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) m0) dOut ⋆
              (FA ⋆ WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
                CaReadPre L st cs argPtr (.rat q) R)) m1 := by
            have h0 := withDom_mono_pred
              (P' := fun m0 => ∃ c e : BitVec 64, (cell64 out c ⋆ cell64 (out + 8#64) e ⋆
                cell64 (out + 16#64) 0#64 ⋆ cell64 (out + 24#64) 0#64 ⋆
                cell64 (out + 32#64) (BitVec.ofNat 64 es.length)) m0)
              (fun _ hx => ⟨0#64, 0#64, hx⟩) (by framecalc using hSpA : (WithDom _ dOut ⋆ _) m1)
            framecalc using h0
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar, es.length, dOut,
            FA ⋆ WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
            CaReadPre L st cs argPtr (.rat q) R, har, hes24, hFitPre,
            fun rcF ar1 dOut1 cOut eOut alloc cs0 es0 m2 hrcF har1 hEA1 hCons1 => ?_⟩
          dsimp only; refine ⟨fun h1f hAl1 hAl28 hcs0Len hes0Len hm2 => ?_, fun h0f hm2 => ?_⟩
          · subst h1f; fbranch hbadf _hf; · exact absurd hbadf (by decide)
            rw [show (1 : BitVec 64).toNat = 1 from rfl] at hAl1
            have hCtx2W := hReA ar1 (WithDom (cell64 out cOut ⋆ cell64 (out + 8#64) eOut ⋆
                cell64 (out + 16#64) 0#64 ⋆ cell64 (out + 24#64) (BitVec.ofNat 64 alloc) ⋆
                cell64 (out + 32#64) (BitVec.ofNat 64 es.length) ⋆ array64 cOut cs0 ⋆
                array (t := i32) eOut es0) dOut1 ⋆
                WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
                CaReadPre L st cs argPtr (.rat q) R) m2 (by framecalc using hm2)
            obtain ⟨hesFit, hD1Eq, hCtx2Flat, hNum2, hNum2D, hldQnum2⟩ :=
              ca_rat_fit_unpack_id (m2 := m2) hAl28 hes24 hcs0Len hes0Len
                (by framecalc using hCtx2W)
            obtain ⟨okC0, hStC0⟩ := store_array64 hNum2 (i := 0) (by omega)
              (by framecalc using hCtx2Flat : (array64 cOut cs0 ⋆ _) m2)
            rw [show cOut + BitVec.ofNat 64 (8 * 0) = cOut by simp] at okC0 hStC0
            let cs1 := cs0.set 0 hNum2
            let m2a := storeMem m2 i64 cOut hNum2
            rw [wp_load]; dsimp only [Arg.val]
            refine ⟨cOut, loadVal_cell64 (by framecalc using hCtx2Flat), ?_⟩
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
            rw [wp_load]; dsimp only [Arg.val]; refine ⟨hNum2, hldQnum2, ?_⟩
            rw [show cOut + (0 : BitVec 64) * 8 = cOut by simp, wp_store]
            dsimp only [Arg.val]; refine ⟨okC0, ?_⟩
            fwhile_vars (μ := fun v => es.length - v.toNat)
              (inv := fun v mv => v.toNat ≤ es.length ∧ ∃ esV : List (BitVec 32),
                esV.length = alloc * es.length ∧
                (∀ (j : Nat) (_ : j < v.toNat) (h1 : j < esV.length), esV[j]'h1 = 0#32) ∧
                (CaCtxCoreAt L ctx st ar1 cs 1 0 ⋆
                 (cell64 out cOut ⋆ cell64 (out + 8#64) eOut ⋆ cell64 (out + 16#64) 0#64 ⋆
                  cell64 (out + 24#64) (BitVec.ofNat 64 alloc) ⋆
                  cell64 (out + 32#64) (BitVec.ofNat 64 es.length) ⋆
                  array64 cOut cs1 ⋆ array (t := i32) eOut esV) ⋆
                 WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
                 CaReadPre L st cs argPtr (.rat q) R) mv)
            · rintro ⟨hvle, esV, hesVLen, hZeroV, hmv⟩
              fbranch hvlt hvge
              · rw [hesNat] at hvlt
                have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hvLtE : v.toNat < esV.length := by
                  have : es.length ≤ alloc * es.length := by
                    calc es.length = 1 * es.length := (Nat.one_mul _).symm
                      _ ≤ alloc * es.length := Nat.mul_le_mul_right _ hAl1
                  omega
                have heAddr : eOut + v * (4 : BitVec 64) =
                    eOut + BitVec.ofNat 64 (4 * v.toNat) := by
                  rw [show (4 : BitVec 64) = 4#64 from rfl, ← bv64_mul_nat_ofNat 4 v.toNat,
                    bv64_ofNat_toNat_eq]
                obtain ⟨okEv, hStEv⟩ := store_array (t := i32) 0#32 (by decide) hvLtE
                  (by framecalc using hmv : (array (t := i32) eOut esV ⋆ _) mv)
                wp_unfold
                refine ⟨eOut, loadVal_cell64 (by framecalc using hmv),
                  by rw [heAddr]; exact okEv, ?_⟩
                rw [heAddr]
                refine hBack (v + 1#64) _ (by rw [hv1]; omega)
                  ⟨by rw [hv1]; omega, esV.set v.toNat 0#32, by simp [hesVLen],
                   fun j hj h1 => ?_, by framecalc using hStEv⟩
                by_cases hjv : j = v.toNat
                · subst hjv; rw [List.getElem_set_self (by simp [hvLtE])]
                · rw [List.getElem_set_ne (by omega)]
                  exact hZeroV j (by rw [hv1] at hj; omega) (by simpa using h1)
              · rw [hesNat] at hvge
                obtain ⟨okL, hStL⟩ := store_cell64 1#64
                  (by framecalc using hmv : (cell64 (out + 16#64) 0#64 ⋆ _) mv)
                wp_unfold; refine ⟨okL, ?_⟩
                have hAtFin := fmpzMpolySingle_to_withDom_at (st := st) (p := out) (cs := cs1)
                  (cVal := q.num) (expVal := List.replicate es.length 0)
                  (m := storeMem mv i64 (out + 16#64) 1#64) hqnNz (by simp)
                  (fun e he => by simp at he; rcases he with ⟨_, rfl⟩; decide) hAl1 (by omega)
                  (by dsimp only [cs1]; rw [List.length_set, hcs0Len]) hesVLen hesFit hNum2D
                  (by simp only [cs1]; exact List.getElem_set_self (by simp [hcs0Len]; omega))
                  (fun j hj h1 => by rw [hZeroV j (by omega) h1, List.getElem_replicate])
                  hD1Eq (by framecalc using hStL)
                have hDrop := sep_mono (P' := R) (fun _ h => h.2)
                  (by framecalc using hAtFin :
                    (CaReadPre L st cs argPtr (.rat q) R ⋆ _) (storeMem mv i64 (out + 16#64) 1#64))
                exact (hQ 1#64 st ar1 dOut1 ⟨es.length, [⟨q.num, List.replicate es.length 0⟩]⟩ _
                  (Or.inr rfl) ⟨hst, PoolState.Extends.refl st, har1, hEA1⟩ hCons1).1 rfl rfl
                  (fun z hz => by
                    simp only [caDen, Option.some.injEq] at hz; rw [← hz, hqEq]
                    exact evalMpolyC_const _ es.length q.num)
                  (by framecalc using hDrop)
            · wp_unfold; exact hJ 0#64 m2a ⟨Nat.zero_le _, es0, hes0Len,
                fun _ hj _ => by simp at hj, by dsimp only [m2a, cs1]; framecalc using hStC0⟩
          · subst h0f; fbranch _hf hbadf
            · have hC2 := hReA ar1 (WithDom (FmpzMpolySlot out) dOut1 ⋆
                  WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
                  CaReadPre L st cs argPtr (.rat q) R) m2 (by framecalc using hm2)
              have hDrop := sep_mono (P' := R) (fun _ h => h.2)
                (by framecalc using hC2 : (CaReadPre L st cs argPtr (.rat q) R ⋆ _) m2)
              exact hRet0 st ar1 dOut1 m2 ⟨hst, PoolState.Extends.refl st, har1, hEA1⟩ hCons1
                (by framecalc using hDrop)
            · exact absurd rfl hbadf
    · exact absurd rfl hbadQq
  | nf fi poly =>
    obtain ⟨hfiLt, ⟨e0, nfMod, hgetF⟩, _⟩ := hargWf
    have hfiEq : cs.fields[fi]'hfiLt = .nf e0 nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hgetF)
    have he0Lt : e0 < cs.exts.length := by
      have hfw := hwf.2.2.2.2.2.2.1 (.nf e0 nfMod) (List.mem_of_getElem? hgetF)
      obtain ⟨_, _, _, hge, _⟩ := hfw.2
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hge; cases hge
    obtain ⟨hldFi, hldSp, _, mFp, hsubFp, zs, den, hdenPos, hNormZ, _, _, hPolyEq,
      cP, hd, hs, tail, _, hhsLen, hAl58, hDenZs, hDenD, hFpCells⟩ := hArgReads1
    have hldFpD : loadVal m1 i64 (argPtr + 32#64 + 8#64) = some hd :=
      loadVal_of_memSub hsubFp (loadVal_cell64 (by framecalc using hFpCells))
    have hldKind1 : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 1#64 := by
      have h0 := caCtxCoreAt_load_field_kind (m := m1) hfiLt (by framecalc using hm1W)
      rw [hfiEq] at h0; rw [← bv64_mul_nat_ofNat 96 fi] at h0; exact h0
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h0; · exact absurd rfl hbad
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨L.fieldsPtr, hldFields1, ?_⟩
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨BitVec.ofNat 64 fi, hldFi, ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨1#64, by simpa using hldKind1, ?_⟩
    fbranch hbadQ _hNotQ; · exact absurd hbadQ (by decide)
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨1#64, by simpa using hldKind1, ?_⟩
    fbranch _hNf hbadNf
    · wp_unfold
      refine ⟨hd, by
        rw [show argPtr + 32#64 + 8#64 = argPtr + 40#64 by rw [BitVec.add_assoc]; rfl] at hldFpD
        exact hldFpD, ?_⟩
      obtain ⟨FP, hSpP, _, _⟩ := caCtxCoreAt_split_pool (m := m1)
        (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m1)
      refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, (den : Int), 1, _, hst, hDenD, bigInt_denotes_one_id st,
        by dsimp only [m1] at hSpP; framecalc using hSpP, ?_⟩
      fbranch hDenNe hDenEq
      · exact hRet0Early
      · have hden1 : den = 1 := by
          have h := (cmpInt64_eq_zero_iff (den : Int) 1).mp hDenEq; omega
        obtain ⟨extPtrS, hldExtPS, hldE0S⟩ :=
          caCtxCoreAt_load_field_nf_ext0 (m := m1) hfiLt hfiEq (by framecalc using hm1W)
        rw [← bv64_mul_nat_ofNat 96 fi] at hldExtPS
        have hDfRd : CaFieldReads st m1 dstF (.mpoly es [] false 1 []) := by
          have hm1' := withDom_elim (by framecalc using hm1W :
            (WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ _) m1)
          obtain ⟨mDf, _, hu, hd', hDf, _⟩ := sep_iff.mp hm1'
          exact ⟨mDf, by rw [← hu]; exact memSub_union_left hd', hDf⟩
        wp_unfold
        refine ⟨extPtrS, by simpa using hldExtPS, BitVec.ofNat 64 e0, by simpa using hldE0S, ?_⟩
        refine wp_call_spec hVarPos ?_; dsimp only [vals, Arg.val]
        refine ⟨st, .mpoly es [] false 1 [], hst, fun i hi => Nat.lt_trans (hesIn i hi) hEcap64,
          hDfRd, fun pos hposLe hposHit _ => ?_⟩
        dsimp only
        have hposNat : (BitVec.ofNat 64 pos).toNat = pos := by
          simp only [CaFieldEntry.extIdxs] at hposLe
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        fbranch hPosGe hPosLt
        · exact hRet0Early
        · rw [hposNat, hesNat] at hPosLt
          have he0Nat : (BitVec.ofNat 64 e0).toNat = e0 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hesPos : es[pos]? = some e0 := by rw [← he0Nat]; exact hposHit hPosLt
          obtain ⟨FA, hSpA, hReA⟩ := caCtxCoreAt_split_arena (m := m1)
            (by framecalc using hm1W : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ _) m1)
          refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
          refine ⟨ar, FA ⋆ WithDom _ dOut ⋆
            WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
            CaReadPre L st cs argPtr (.nf fi poly) R, har,
            by dsimp only [m1] at hSpA; framecalc using hSpA, fun zp m2 hA2 => ?_⟩
          dsimp only
          rcases hA2 with ⟨rfl, hm2⟩ | ⟨hzpEq, hneZp, _, har1, hEA1, hm2⟩
          · fbranch _h0 hbad0
            · have hC2 := hReA ar _ m2 (by framecalc using hm2)
              have hSl := withDom_mono_pred (fun _ hx => fmpzMpolyEmpty_to_slot_id hx)
                (by framecalc using hC2 : (WithDom _ dOut ⋆ _) m2)
              have hDrop := sep_mono (P' := R) (fun _ h => h.2)
                (by framecalc using hSl : (CaReadPre L st cs argPtr (.nf fi poly) R ⋆ _) m2)
              exact hRet0 st ar dOut m2
                ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
                (ArenaState.Conserves.refl ar dOut) (by framecalc using hDrop)
            · exact absurd rfl hbad0
          · fbranch hbad0 _hne0; · exact absurd hbad0 hneZp
            · let ar1 := ar.bump 24
              have hCtx2 := hReA ar1 (region zp 24 ⋆ WithDom _ dOut ⋆
                WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆
                CaReadPre L st cs argPtr (.nf fi poly) R) m2 (by framecalc using hm2)
              have hPolyInt : ∀ q ∈ poly, q.den = 1 := fun q hq => by
                rw [hPolyEq, hden1] at hq
                obtain ⟨c, _, rfl⟩ := List.mem_map.mp (qPolyNormalise_mem_of_mem hq)
                rw [show (c : Rat) / ((1 : Nat) : Rat) = (c : Rat) by grind]; simp
              obtain ⟨zs2, cP2, alloc2, hPolyEq2, hldC2, okZ0, hldL2, okZ1, hldA2, okZ2,
                hFromPre⟩ := ca_nf_prep_from_poly (m2 := m2) hPolyInt (by framecalc using hCtx2)
              rw [show argPtr + 32#64 + 16#64 = argPtr + 48#64 by rw [BitVec.add_assoc]; rfl]
                at hldL2
              rw [show argPtr + 32#64 + 24#64 = argPtr + 56#64 by rw [BitVec.add_assoc]; rfl]
                at hldA2
              wp_unfold
              refine ⟨cP2, hldC2, okZ0, BitVec.ofNat 64 zs2.length, hldL2, okZ1,
                BitVec.ofNat 64 alloc2, hldA2, okZ2, ?_⟩
              refine wp_call_spec hFromPoly ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st, ar1, cs, 1, zs2, dOut, _, hst, har1,
                by rw [hposNat, hesNat]; exact hPosLt, by rw [hesNat]; exact hes24, hFromPre,
                fun rcP ar2 dOut2 dstP m3 hrcP har2 hEA2 hCons2 => ?_⟩
              dsimp only; refine ⟨fun h1p hDstNv hDstEv _ hm3 => ?_, fun h0p hm3 => ?_⟩
              · subst h1p
                obtain ⟨arF, harF, hEAF, hConsF, hCF⟩ := ca_retire_region24_core (m := m3)
                  hEA2 har2 hCons2 hzpEq (by framecalc using hm3)
                have hEvalZ : ∀ z, caDen cs.toRef (.nf fi poly) = some z →
                    evalMpolyC dstP ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env =
                      z := fun z hz => by
                  rw [hDstEv]
                  have henv : ((CaFieldEntry.mpoly es [] false 1 []).toRef cs.exts).env pos =
                      (cs.exts[e0]'he0Lt).kind.denote := by
                    simp only [CaFieldRef.env, CaFieldEntry.toRef, Bool.false_eq_true, ↓reduceIte,
                      List.getElem?_map, hesPos, List.getElem?_eq_getElem he0Lt, Option.map_some]
                  rw [hposNat, henv]
                  have hzEq : z = evalQPolyC poly (cs.exts[e0]'he0Lt).kind.denote := by
                    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hgetF, Option.map_some,
                      CaFieldEntry.toRef, List.getElem?_eq_getElem he0Lt, CaFieldRef.env,
                      List.getElem?_cons_zero, Option.some.injEq] at hz
                    exact hz.symm
                  rw [hzEq, hPolyEq2, evalQPolyC_qPolyOfZPoly_one]
                exact (hQ 1#64 st arF dOut2 dstP m3 (Or.inr rfl)
                  ⟨hst, PoolState.Extends.refl st, harF, hEAF⟩ hConsF).1 rfl
                  (by rw [hDstNv, hesNat]) hEvalZ (by framecalc using hCF)
              · subst h0p
                obtain ⟨arF, harF, hEAF, hConsF, hCF⟩ := ca_retire_region24_core (m := m3)
                  hEA2 har2 hCons2 hzpEq (by framecalc using hm3)
                exact hRet0 st arF dOut2 m3 ⟨hst, PoolState.Extends.refl st, harF, hEAF⟩ hConsF
                  (by framecalc using hCF)
    · exact absurd rfl hbadNf
  | mpolyQ fi Nx Dx =>
    obtain ⟨esS, idS, ivS, sS, vpS, hgetF, hNxNv, hDxNv, _, _, _⟩ := hargWf
    have hfiLt : fi < cs.fields.length := by
      apply Classical.byContradiction; intro h
      rw [List.getElem?_eq_none (by omega)] at hgetF; cases hgetF
    let sf : CaFieldEntry := .mpoly esS idS ivS sS vpS
    have hfiEq : cs.fields[fi]'hfiLt = sf :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hgetF)
    have hSfWf := hwf.2.2.2.2.2.2.1 sf (List.mem_of_getElem? hgetF)
    have hSfSc : sf.scale = 1 := by
      simp only [caFieldScale, caElemFieldIdx, hgetF, Option.map_some, Option.getD_some] at hargSc
      exact hargSc
    obtain ⟨hldFi, hldSp, _, _, _, hDenRd1⟩ := hArgReads1
    have hldKind2 : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 2#64 := by
      have h0 := caCtxCoreAt_load_field_kind (m := m1) hfiLt (by framecalc using hm1W)
      rw [hfiEq] at h0; rw [← bv64_mul_nat_ofNat 96 fi] at h0; exact h0
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h0; · exact absurd rfl hbad
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨L.fieldsPtr, hldFields1, ?_⟩
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨BitVec.ofNat 64 fi, hldFi, ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨2#64, by simpa using hldKind2, ?_⟩
    fbranch hbadQ _hNotQ; · exact absurd hbadQ (by decide)
    rw [wp_load]; dsimp only [Arg.val]; refine ⟨2#64, by simpa using hldKind2, ?_⟩
    fbranch hbadNf _hNotNf; · exact absurd hbadNf (by decide)
    have hldIv : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 80#64) =
        some (if ivS then 1#64 else 0#64) := by
      have h0 := caCtxCoreAt_load_mpoly_is_vieta (m := m1) hfiLt hfiEq (by framecalc using hm1W)
      rw [← bv64_mul_nat_ofNat 96 fi] at h0; exact h0
    wp_unfold; refine ⟨if ivS then 1#64 else 0#64, by simpa using hldIv, ?_⟩
    fbranch hIsVieta hNotVieta
    · exact hRet0Early
    · obtain ⟨_, hIsOnePre⟩ := ca_mpolyq_is_one_pre_id hm1W
      refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val]
      refine ⟨st, Dx, _, hst, hIsOnePre, ?_⟩
      fbranch hNotOne hIsOneDx
      · exact hRet0Early
      · have hDxOne : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩] := by
          by_cases h : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩]
          · exact h
          · simp [h] at hIsOneDx
        have hRemapPre := ca_mpolyq_remap_pre_id hgetF hm1W
        refine wp_call_spec hRemap ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar, cs, 1, Nx, sf, .mpoly es [] false 1 [], dOut,
          WithDom (CaFieldFullAt st dstF (.mpoly es [] false 1 [])) dF ⋆ R,
          hst, har, hSfWf.2.1, hesIn, hSfWf.2.2.1, hes24, hSfWf.2.2.2.2.2.2.2, hNxNv,
          hRemapPre, fun rcR stR arR dOutR outP mR hrcR hStepR hConsR => ?_⟩
        dsimp only; refine ⟨fun h1r hNvR _ hEvR hmR => ?_, fun h0r hmR => ?_⟩
        · subst h1r
          have hDfMono := withDom_mono_pred
            (P' := CaFieldFullAt stR dstF (.mpoly es [] false 1 []))
            (fun _ hx => CaFieldFullAt.mono hStepR.2.1 hx)
            (by framecalc using hmR : (WithDom (CaFieldFullAt st dstF _) dF ⋆ _) mR)
          exact (hQ 1#64 stR arR dOutR outP mR (Or.inr rfl) hStepR hConsR).1 rfl hNvR
            (ca_arg_mpoly_remap_eval_id hesIn hgetF hSfWf hSfSc hDxOne hEvR)
            (by framecalc using hDfMono)
        · subst h0r
          have hDfMono := withDom_mono_pred
            (P' := CaFieldFullAt stR dstF (.mpoly es [] false 1 []))
            (fun _ hx => CaFieldFullAt.mono hStepR.2.1 hx)
            (by framecalc using hmR : (WithDom (CaFieldFullAt st dstF _) dF ⋆ _) mR)
          exact hRet0 stR arR dOutR mR hStepR hConsR (by framecalc using hDfMono)

end

end LeanQbe.T.Examples.Flint.Proofs
