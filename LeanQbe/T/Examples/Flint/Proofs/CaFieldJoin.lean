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
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldEval
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldOps
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldJoinBody
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Soundness Proofs for Calcium Field Reduce / Lift / Join
(`Flint/Proofs/CaFieldJoin.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/CaField.lean` (`flintCaField_fns` Fns 21–23):
* `ca_reduce_in_field` (reduction modulo `nf_mod` / monic lex GB + constant demotion to `ℚ`)
* `ca_lift_to_field` (lifting `ℚ → any`, `NF → MPOLY`, `MPOLY → MPOLY`)
* `ca_field_join` (common extension field join).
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

public section


/-! ## 21. `ca_reduce_in_field_wp` (Fn 21) -/

private theorem evalQPolyC_normalise (p : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyNormalise p) z = evalQPolyC p z := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    unfold qPolyNormalise
    cases h : qPolyNormalise cs with
    | nil =>
      rw [h] at ih
      simp only [evalQPolyC] at ih ⊢
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte, evalQPolyC, ← ih, CReal.ofRat_zero]
        have h0 : CComplex.cMul z (0, 0) = (0, 0) := by
          unfold CComplex.cMul; ext <;> simp [CReal.mul_zero, CReal.sub_zero, CReal.add_zero]
        rw [h0]; unfold CComplex.cAdd; ext <;> simp [CReal.add_zero]
      · simp only [hc, ↓reduceIte, evalQPolyC, ← ih]
    | cons d ds =>
      rw [h] at ih; simp only [evalQPolyC] at ih ⊢; rw [ih]

private theorem evalQPolyC_addRaw (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyAddRaw a b) z = CComplex.cAdd (evalQPolyC a z) (evalQPolyC b z) := by
  induction a generalizing b with
  | nil =>
    simp only [qPolyAddRaw, evalQPolyC, CComplex.cAdd]
    ext <;> simp [CReal.zero_add]
  | cons c cs ih =>
    cases b with
    | nil =>
      simp only [qPolyAddRaw, evalQPolyC, CComplex.cAdd]
      ext <;> simp [CReal.add_zero]
    | cons d ds =>
      simp only [qPolyAddRaw, evalQPolyC, ih ds, CReal.ofRat_add]
      have hdist : CComplex.cMul z (CComplex.cAdd (evalQPolyC cs z) (evalQPolyC ds z)) =
          CComplex.cAdd (CComplex.cMul z (evalQPolyC cs z)) (CComplex.cMul z (evalQPolyC ds z)) :=
            by
        unfold CComplex.cMul CComplex.cAdd
        ext <;> simp only [CReal.mul_add, CReal.sub_eq_add_neg, CReal.neg_add] <;>
          simp only [CReal.add_assoc]
        · rw
            [← CReal.add_assoc (z.1 * (evalQPolyC ds z).1),
              CReal.add_comm (z.1 * (evalQPolyC ds z).1),
              CReal.add_assoc]
        · rw
            [← CReal.add_assoc (z.1 * (evalQPolyC ds z).2),
              CReal.add_comm (z.1 * (evalQPolyC ds z).2),
              CReal.add_assoc]
      rw [hdist]
      unfold CComplex.cAdd
      ext <;> simp only [CReal.zero_add, CReal.add_assoc]
      rw [← CReal.add_assoc (CReal.ofRat d), CReal.add_comm (CReal.ofRat d), CReal.add_assoc]

private theorem evalQPolyC_scaleRaw (c : Rat) (b : FmpqPoly) (z : CComplex) :
    evalQPolyC (b.map fun x => c * x) z = CComplex.cMul (CReal.ofRat c, 0) (evalQPolyC b z) := by
  induction b with
  | nil =>
    simp only [List.map_nil, evalQPolyC, CComplex.cMul]
    ext <;> simp [CReal.mul_zero, CReal.sub_zero, CReal.add_zero]
  | cons d ds ih =>
    simp only [List.map_cons, evalQPolyC, ih, CReal.ofRat_mul]
    unfold CComplex.cMul CComplex.cAdd
    ext
    · simp only [CReal.zero_mul, CReal.sub_zero, CReal.add_zero, CReal.mul_add, CReal.mul_sub]
      congr 1; rw [← CReal.mul_assoc z.1, CReal.mul_comm z.1 (CReal.ofRat c), CReal.mul_assoc,
        ← CReal.mul_assoc z.2, CReal.mul_comm z.2 (CReal.ofRat c), CReal.mul_assoc]
    · simp only [CReal.zero_mul, CReal.zero_add, CReal.add_zero, CReal.sub_zero]
      rw [CReal.mul_add, ← CReal.mul_assoc z.1, CReal.mul_comm z.1 (CReal.ofRat c), CReal.mul_assoc,
        ← CReal.mul_assoc z.2, CReal.mul_comm z.2 (CReal.ofRat c), CReal.mul_assoc]

private theorem cMul_assoc_join (a b c : CComplex) :
    CComplex.cMul a (CComplex.cMul b c) = CComplex.cMul (CComplex.cMul a b) c := by
  unfold CComplex.cMul; ext
  · simp only [CReal.mul_add, CReal.add_mul, CReal.sub_eq_add_neg, CReal.neg_add,
      CReal.mul_neg, CReal.neg_mul, CReal.mul_assoc, CReal.add_assoc]
    congr 1
    rw [CReal.add_comm (-(a.1 * (b.2 * c.2))), CReal.add_assoc,
        CReal.add_comm (-(a.2 * (b.1 * c.2))), CReal.add_assoc,
        CReal.add_comm (-(a.2 * (b.2 * c.1))), CReal.add_comm (-(a.1 * (b.2 * c.2)))]
  · simp only [CReal.mul_add, CReal.add_mul, CReal.sub_eq_add_neg,
      CReal.mul_neg, CReal.neg_mul, CReal.mul_assoc, CReal.add_assoc]
    congr 1
    rw [CReal.add_comm (a.1 * (b.2 * c.1)), CReal.add_assoc,
        CReal.add_comm (a.2 * (b.1 * c.1)), CReal.add_assoc, CReal.add_comm (a.1 * (b.2 * c.1))]

private theorem evalQPolyC_mulRaw (a b : FmpqPoly) (z : CComplex) :
    evalQPolyC (qPolyMulRaw a b) z = CComplex.cMul (evalQPolyC a z) (evalQPolyC b z) := by
  induction a with
  | nil =>
    simp only [qPolyMulRaw, evalQPolyC, CComplex.cMul]
    ext <;> simp [CReal.zero_mul, CReal.sub_zero, CReal.add_zero]
  | cons c cs ih =>
    simp only [qPolyMulRaw, evalQPolyC_addRaw, evalQPolyC_scaleRaw, evalQPolyC, ih,
      CReal.ofRat_zero]
    have h0 : CComplex.cAdd (0, 0)
      (CComplex.cMul z (CComplex.cMul (evalQPolyC cs z) (evalQPolyC b z))) =
        CComplex.cMul (CComplex.cMul z (evalQPolyC cs z)) (evalQPolyC b z) := by
      rw [cMul_assoc_join]; unfold CComplex.cAdd; ext <;> simp [CReal.zero_add]
    rw [h0]
    unfold CComplex.cAdd CComplex.cMul
    ext
    · simp only [CReal.zero_mul, CReal.add_mul, CReal.zero_add,
        CReal.sub_eq_add_neg, CReal.neg_zero, CReal.add_assoc]
    · simp only [CReal.zero_mul, CReal.zero_add, CReal.add_zero, CReal.add_mul, CReal.add_assoc]

private theorem qPolyDivremSpec_evalQPolyC {q r a b : FmpqPoly} {z : CComplex}
    (hdiv : qPolyDivremSpec q r a b) (hb : evalQPolyC b z = (0, 0)) :
    evalQPolyC r z = evalQPolyC a z := by
  have heq := hdiv.2.2.2.2
  have h1 : evalQPolyC (qPolyNormalise a) z =
    evalQPolyC (qPolyAdd (qPolyMul q (qPolyNormalise b)) r) z :=
    congrArg (fun p => evalQPolyC p z) heq
  rw [evalQPolyC_normalise, qPolyAdd, evalQPolyC_normalise, evalQPolyC_addRaw,
      qPolyMul, evalQPolyC_normalise, evalQPolyC_mulRaw, evalQPolyC_normalise, hb] at h1
  have hm0 : CComplex.cMul (evalQPolyC q z) (0, 0) = (0, 0) := by
    unfold CComplex.cMul; ext <;> simp [CReal.mul_zero, CReal.sub_zero, CReal.add_zero]
  rw [hm0] at h1
  have ha0 : CComplex.cAdd (0, 0) (evalQPolyC r z) = evalQPolyC r z := by
    unfold CComplex.cAdd; ext <;> simp [CReal.zero_add]
  rw [ha0] at h1; exact h1.symm

private theorem caCtxFullAt_split_poly_field {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hi : fi < cs.fields.length) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : PoolState → Mem 64 → Prop,
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆
       cell64 ctxPtr L.polyPtr ⋆
       CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (cs.fields[fi]'hi) ⋆
       F st ⋆ R) m ∧
      (∀ s1 s2 m0, s1.Extends s2 → F s1 m0 → F s2 m0) ∧
      ∀ (st' : PoolState) (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆
         cell64 ctxPtr L.polyPtr ⋆
         CaFieldFullAt st' (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (cs.fields[fi]'hi) ⋆
         F st' ⋆ R') m' →
        (CaCtxFullAt L ctxPtr st' ar' cs ⋆ R') m' := by
  obtain ⟨hwf, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨h1, h2, h3, hQ⟩ := caQqbarCtxPtrs_unpack
    (by framecalc using hu :
      (CaQqbarCtxPtrs L.qctxPtr L.polyPtr L.arbPtr L.poolPtr L.arenaPtr L.scrPtr L.scrCap st ar ⋆ _)
        m)
  obtain ⟨mFA, mRest, hEqF, hdF, hFArr, hRest⟩ := sep_iff.mp
    (by framecalc using hQ : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  obtain ⟨FF, hSpF, hMonoF, hReF⟩ := caFieldArrayAt_split_idx hi
    (by framecalc using hFArr : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ emp) mFA)
  let F : PoolState → Mem 64 → Prop := fun s =>
    FF s ⋆ cell64 L.qctxPtr L.polyPtr ⋆ cell64 (L.qctxPtr + 8#64) L.arbPtr ⋆
    cell64 L.arbPtr L.poolPtr ⋆ cell64 (L.arbPtr + 8#64) L.scrPtr ⋆
    cell64 (L.arbPtr + 16#64) (BitVec.ofNat 64 L.scrCap) ⋆ region L.scrPtr L.scrCap ⋆
    cell64 (ctxPtr + 8#64) L.arbPtr ⋆
    cell64 (ctxPtr + 16#64) L.qctxPtr ⋆ cell64 (ctxPtr + 24#64) L.extsPtr ⋆
    cell64 (ctxPtr + 32#64) (BitVec.ofNat 64 cs.exts.length) ⋆
    cell64 (ctxPtr + 40#64) (BitVec.ofNat 64 L.extCap) ⋆
    cell64 (ctxPtr + 48#64) L.fieldsPtr ⋆
    cell64 (ctxPtr + 56#64) (BitVec.ofNat 64 cs.fields.length) ⋆
    cell64 (ctxPtr + 64#64) (BitVec.ofNat 64 L.fieldCap) ⋆
    cell64 (ctxPtr + 72#64) L.argsPtr ⋆
    cell64 (ctxPtr + 80#64) (BitVec.ofNat 64 cs.args.length) ⋆
    cell64 (ctxPtr + 88#64) (BitVec.ofNat 64 L.argCap) ⋆
    cell64 (ctxPtr + 96#64) cs.precLim ⋆ cell64 (ctxPtr + 104#64) cs.vietaLim ⋆
    cell64 (ctxPtr + 112#64) cs.trigForm ⋆
    CaExtArrayAt s L.extsPtr cs.exts ⋆
    region (L.extsPtr + BitVec.ofNat 64 (224 * cs.exts.length))
      (224 * (L.extCap - cs.exts.length)) ⋆
    region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length))
      (96 * (L.fieldCap - cs.fields.length)) ⋆
    CaArgArrayAt s L.argsPtr cs.args cs.argSnap ⋆
    region (L.argsPtr + BitVec.ofNat 64 (144 * cs.args.length))
      (144 * (L.argCap - cs.args.length))
  refine ⟨F, ?_, ?_, ?_⟩
  · have hAll := sep_iff.mpr ⟨mFA, mRest, hEqF, hdF, hSpF, hRest⟩
    unfold CaPolyCtxPtrs; dsimp only [F]; framecalc using hAll
  · intro s1 s2 m0 hExt hF
    dsimp only [F] at hF ⊢
    have a0 := sep_mono (P := FF s1) (P' := FF s2) (fun _ h => hMonoF s1 s2 _ hExt h)
      (by framecalc using hF : (FF s1 ⋆ _) m0)
    have a1 := sep_mono (P := CaExtArrayAt s1 L.extsPtr cs.exts)
      (P' := CaExtArrayAt s2 L.extsPtr cs.exts) (fun _ h => CaExtArrayAt.mono hExt h)
      (by framecalc using a0 : (CaExtArrayAt s1 L.extsPtr cs.exts ⋆ _) m0)
    have a2 := sep_mono (P := CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap 0)
      (P' := CaArgArrayAt s2 L.argsPtr cs.args cs.argSnap 0) (fun _ h => CaArgArrayAt.mono hExt h)
      (by framecalc using a1 : (CaArgArrayAt s1 L.argsPtr cs.args cs.argSnap 0 ⋆ _) m0)
    framecalc using a2
  · intro st' ar' R' m' hm'
    unfold CaPolyCtxPtrs at hm'; dsimp only [F] at hm'
    have hFA2 := sep_mono
      (P := CaFieldFullAt st' (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (cs.fields[fi]'hi) ⋆ FF st')
      (P' := CaFieldArrayAt st' L.fieldsPtr (cs.fields.set fi (cs.fields[fi]'hi)) ⋆ emp)
      (fun _ h => hReF st' (cs.fields[fi]'hi) _ h)
      (by framecalc using hm' :
        ((CaFieldFullAt st' (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (cs.fields[fi]'hi) ⋆ FF st') ⋆
          _) m')
    rw [List.set_getElem_self] at hFA2
    have hq := caQqbarCtxPtrs_pack (qctx := L.qctxPtr) (poly := L.polyPtr) (arb := L.arbPtr)
      (pool := L.poolPtr) (arena := L.arenaPtr) (scr := L.scrPtr) (cap := L.scrCap)
      (st := st') (ar := ar') (m := m') h1 h2 h3 (by framecalc using hFA2)
    exact caCtxFullAt_pack (cs := cs) hwf (by framecalc using hq)

private theorem fmpqPolySlot_to_region32_dom {p : BitVec 64} {m : Mem 64} (hm : FmpqPolySlot p m) :
    ∃ D : BitVec 64 → Prop, (region p 32 ⋆ MemDom D) m := by
  obtain ⟨alloc, cPtr, hd, n, ws, _, hlen, halloc, h1⟩ := hm
  obtain ⟨mHdr, mBuf, rfl, hd2, hHdr, hBuf⟩ := sep_iff.mp
    (by framecalc using h1 :
      ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
        cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) m)
  have hReg32 : region p 32 mHdr := by
    have harr : array64 p [cPtr, hd, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc] mHdr := by
      dsimp only [array64, array]; framecalc using hHdr
    exact array64_to_region (by simp) harr
  have hDom : MemDom (inRange cPtr (8 * ws.length)) mBuf := by
    have h := array64_to_region (by omega) hBuf
    rwa [region_eq_memDom (by omega)] at h
  exact ⟨inRange cPtr (8 * ws.length), sep_iff.mpr ⟨mHdr, mBuf, rfl, hd2, hReg32, hDom⟩⟩

private theorem array32_to_dom_join : ∀ (es : List (BitVec 32)) (p : BitVec 64) (m : Mem 64),
    array (t := i32) p es m → ∃ D : BitVec 64 → Prop, MemDom D m
  | [], _, _, hm => ⟨fun _ => False, by rw [memDom_empty]; exact hm⟩
  | w :: rest, p, m, hm => by
    dsimp only [array] at hm
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
    obtain ⟨D2, hD2⟩ := array32_to_dom_join rest (p + 4#64) m2 h2
    have hD1 : MemDom (inRange p 4) m1 := by
      have hr : region p 4 m1 := by
        unfold cell at h1; exact ⟨Int.toBytes 4 w.toInt, by simp, h1.symm⟩
      rwa [region_eq_memDom (by omega)] at hr
    have hMrg := memDom_merge (by
      have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hD1, hD2⟩; framecalc using h0 :
      (MemDom (inRange p 4) ⋆ MemDom D2 ⋆ emp) (m1.union m2))
    exact ⟨fun k => inRange p 4 k ∨ D2 k, (congrFun (sep_emp _) _).mp hMrg⟩

private theorem array32_load_idx_join : ∀ (es : List (BitVec 32)) (p : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64), (array (t := i32) p es ⋆ R) m →
    ∀ (k : Nat) (hk : k < es.length),
      loadVal m i32 (p + BitVec.ofNat 64 k * 4#64) = some (es[k]'hk)
  | [], _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, p, R, m, hm, 0, _ => by
    dsimp only [array] at hm
    have h0 : p + BitVec.ofNat 64 0 * 4#64 = p := by simp
    rw [h0]
    exact loadVal_cell (by decide) (by framecalc using hm : (cell (t := i32) p w ⋆ _) m)
  | w :: rest, p, R, m, hm, k + 1, hk => by
    dsimp only [array] at hm
    have h1 := array32_load_idx_join rest (p + 4#64) (cell (t := i32) p w ⋆ R) m
      (by framecalc using hm) k (by simpa using hk)
    have hAddr : p + 4#64 + BitVec.ofNat 64 k * 4#64 = p + BitVec.ofNat 64 (k + 1) * 4#64 := by
      rw [BitVec.add_assoc]; congr 1
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul,
          ← BitVec.ofNat_mul, ← BitVec.ofNat_add]; congr 1; omega
    rw [← hAddr]; exact h1

private theorem fmpqPolyAt_retire_to_region32 {arenaPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {P : FmpqPoly} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (FlintArenaAt arenaPtr ar ⋆ FmpqPolyAt st p P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (FlintArenaAt arenaPtr ar' ⋆ region p 32 ⋆ R) m := by
  obtain ⟨mA, mPR, rfl, hd, hAr, hPR⟩ := sep_iff.mp
    (by framecalc using hm : (FlintArenaAt arenaPtr ar ⋆ (FmpqPolyAt st p P ⋆ R)) m)
  obtain ⟨mP, mR, rfl, hd2, hP, hR⟩ := sep_iff.mp hPR
  obtain ⟨cs, den, _, _, _, _, _, cPtr, hdH, hs, cTail, _, hLen, hAllocLt, _, _, hCells⟩ := hP
  obtain ⟨mHdr, mBuf, rfl, hd3, hHdr, hBuf⟩ := sep_iff.mp
    (by rw [← hLen] at hCells; framecalc using hCells :
      ((cell64 p cPtr ⋆ cell64 (p + 8#64) hdH ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 hs.length) ⋆
        cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length))) ⋆
       array64 cPtr (hs ++ cTail)) mP)
  have hReg32 : region p 32 mHdr := by
    have harr : array64 p [cPtr, hdH, BitVec.ofNat 64 hs.length,
        BitVec.ofNat 64 (hs.length + cTail.length)] mHdr := by
      dsimp only [array64, array]; framecalc using hHdr
    exact array64_to_region (by simp) harr
  have hRegBuf : region cPtr (8 * (hs.length + cTail.length)) mBuf := by
    have hL : (hs ++ cTail).length = hs.length + cTail.length := List.length_append
    rw [← hL]; exact array64_to_region (by omega) hBuf
  have hAll : (FlintArenaAt arenaPtr ar ⋆ region cPtr (8 * (hs.length + cTail.length)) ⋆
      (region p 32 ⋆ R)) (mA.union ((mHdr.union mBuf).union mR)) := by
    have h0 := sep_iff.mpr ⟨mA, (mHdr.union mBuf).union mR, rfl, hd, hAr,
      sep_iff.mpr ⟨mHdr.union mBuf, mR, rfl, hd2,
        sep_iff.mpr ⟨mHdr, mBuf, rfl, hd3, hReg32, hRegBuf⟩, hR⟩⟩
    framecalc using h0
  have hAbs := arena_absorb_region (by omega) hAll
  refine ⟨ar.retire (inRange cPtr (8 * (hs.length + cTail.length))), har,
    ⟨rfl, rfl, Nat.le_refl _, fun _ h => Or.inl h⟩, by framecalc using hAbs⟩

private theorem fmpzMpolyAt_retire_to_region40 {arenaPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {P : FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (FlintArenaAt arenaPtr ar ⋆ FmpzMpolyAt st p P ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (FlintArenaAt arenaPtr ar' ⋆ region p 40 ⋆ R) m := by
  obtain ⟨mA, mPR, rfl, hd, hAr, hPR⟩ := sep_iff.mp
    (by framecalc using hm : (FlintArenaAt arenaPtr ar ⋆ (FmpzMpolyAt st p P ⋆ R)) m)
  obtain ⟨mP, mR, rfl, hd2, hP, hR⟩ := sep_iff.mp hPR
  obtain ⟨cPtr, ePtr, hs, cTail, eTail, _, _, hHsLen, hAllocLt, hETailLen, _, hCells⟩ := hP
  obtain ⟨mHdr, mBufs, rfl, hd3, hHdr, hBufs⟩ := sep_iff.mp
    (by framecalc using hCells :
      ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
        cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
        cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars)) ⋆
       (array64 cPtr (hs ++ cTail) ⋆
        array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail))) mP)
  have hReg40 : region p 40 mHdr := by
    have harr : array64 p [cPtr, ePtr, BitVec.ofNat 64 P.terms.length,
        BitVec.ofNat 64 (hs.length + cTail.length), BitVec.ofNat 64 P.nvars] mHdr := by
      dsimp only [array64, array]; framecalc using hHdr
    exact array64_to_region (by simp) harr
  obtain ⟨mC, mE, rfl, hd4, hC, hE⟩ := sep_iff.mp hBufs
  have hDomC : MemDom (inRange cPtr (8 * (hs.length + cTail.length))) mC := by
    have hL : (hs ++ cTail).length = hs.length + cTail.length := List.length_append
    have hr := array64_to_region (by omega) hC
    rw [hL, region_eq_memDom (by omega)] at hr; exact hr
  obtain ⟨DE, hDomE⟩ := array32_to_dom_join (mpolyEncodeExps P.terms ++ eTail) ePtr mE hE
  have hAll : (FlintArenaAt arenaPtr ar ⋆ MemDom (inRange cPtr (8 * (hs.length + cTail.length))) ⋆
      MemDom DE ⋆ (region p 40 ⋆ R)) (mA.union ((mHdr.union (mC.union mE)).union mR)) := by
    have h0 := sep_iff.mpr ⟨mA, (mHdr.union (mC.union mE)).union mR, rfl, hd, hAr,
      sep_iff.mpr ⟨mHdr.union (mC.union mE), mR, rfl, hd2,
        sep_iff.mpr ⟨mHdr, mC.union mE, rfl, hd3, hReg40,
          sep_iff.mpr ⟨mC, mE, rfl, hd4, hDomC, hDomE⟩⟩, hR⟩⟩
    framecalc using h0
  have hAbs1 : (FlintArenaAt arenaPtr (ar.retire (inRange cPtr (8 * (hs.length + cTail.length)))) ⋆
      MemDom DE ⋆ (region p 40 ⋆ R)) (mA.union ((mHdr.union (mC.union mE)).union mR)) := by
    unfold FlintArenaAt at hAll ⊢; unfold ArenaState.retire; dsimp only
    have hmD := memDom_merge (by framecalc using hAll :
      (MemDom ar.retired ⋆ MemDom (inRange cPtr (8 * (hs.length + cTail.length))) ⋆ _)
        (mA.union ((mHdr.union (mC.union mE)).union mR)))
    framecalc using hmD
  have hAbs2 :
    (FlintArenaAt arenaPtr ((ar.retire (inRange cPtr (8 * (hs.length + cTail.length)))).retire DE) ⋆
      region p 40 ⋆ R) (mA.union ((mHdr.union (mC.union mE)).union mR)) := by
    unfold FlintArenaAt ArenaState.retire at hAbs1 ⊢; dsimp only at hAbs1 ⊢
    have hmD := memDom_merge (by framecalc using hAbs1 :
      (MemDom (fun k => ar.retired k ∨ inRange cPtr (8 * (hs.length + cTail.length)) k) ⋆
        MemDom DE ⋆ _)
        (mA.union ((mHdr.union (mC.union mE)).union mR)))
    framecalc using hmD
  refine ⟨((ar.retire (inRange cPtr (8 * (hs.length + cTail.length)))).retire DE),
    har, ⟨rfl, rfl, Nat.le_refl _, fun _ h => Or.inl (Or.inl h)⟩, hAbs2⟩

private theorem bigRatAt_mkNorm_to_atRat {st : PoolState} {p : BitVec 64} {zn zd : Int}
    (hzd : zd ≠ 0) {m : Mem 64} (hm : BigRat.At st p (BigRat.mkNorm zn zd hzd) m) :
    BigRat.AtRat st p (Rat.divInt zn zd) m := by
  unfold BigRat.AtRat
  rw [← BigRat.toRat_mkNorm zn zd hzd, BigRat.ofRat_toRat]
  exact hm

private theorem fmpzMpolyAt_one_const_eval {P : FmpzMpoly} {c : Int} {v : Nat → CComplex}
    (h1 : P.terms.length = 1)
    (hc : (P.terms[0]'(by omega)).coeff = c)
    (he : (P.terms[0]'(by omega)).exp.length = P.nvars)
    (hz : ∀ k (hk : k < P.nvars), ((P.terms[0]'(by omega)).exp[k]'(by omega)) = 0) :
    evalMpolyC P v = (CReal.ofRat (c : Rat), 0) := by
  cases P with
  | mk nvars terms =>
    dsimp only at h1 hc he hz ⊢
    rcases terms with _ | ⟨t, _ | _⟩ <;> simp at h1
    simp only [List.getElem_cons_zero] at hc he hz
    have hExps : t.exp = List.replicate nvars 0 := by
      apply List.ext_getElem (by simp [he])
      intro k hk1 hk2; simp [hz k (by omega)]
    cases t with
    | mk coeff exp =>
      dsimp only at hc hExps; subst hc hExps
      exact evalMpolyC_const v nvars coeff

private theorem caFullSlot_of_parts {xPtr : BitVec 64} {w0 w1 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
           region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ R) m) :
    (CaFullSlot xPtr ⋆ R) m := by
  have h1 := sep_mono (P := cell64 xPtr w0) (P' := region xPtr 8)
    (fun _ h => cell64_to_region h) (by framecalc using hm : (cell64 xPtr w0 ⋆ _) m)
  have h2 := sep_mono (P := cell64 (xPtr + 8#64) w1) (P' := region (xPtr + 8#64) 8)
    (fun _ h => cell64_to_region h) (by framecalc using h1 : (cell64 (xPtr + 8#64) w1 ⋆ _) m)
  have h3 := sep_mono (P := BigRat.Slot (xPtr + 16#64)) (P' := region (xPtr + 16#64) 16)
    (fun _ h => bigRatSlot_to_region16 h)
      (by framecalc using h2 : (BigRat.Slot (xPtr + 16#64) ⋆ _) m)
  have m16 := sep_mono (P := region xPtr 8 ⋆ region (xPtr + 8#64) 8) (P' := region xPtr 16)
    (fun _ h => region_merge (a := xPtr) (n1 := 8) (n2 := 8) (by omega) h)
    (by framecalc using h3 : ((region xPtr 8 ⋆ region (xPtr + 8#64) 8) ⋆ _) m)
  have m32 := sep_mono (P := region xPtr 16 ⋆ region (xPtr + 16#64) 16) (P' := region xPtr 32)
    (fun _ h => region_merge (a := xPtr) (n1 := 16) (n2 := 16) (by omega) h)
    (by framecalc using m16 : ((region xPtr 16 ⋆ region (xPtr + 16#64) 16) ⋆ _) m)
  have m64 := sep_mono (P := region xPtr 32 ⋆ region (xPtr + 32#64) 32) (P' := region xPtr 64)
    (fun _ h => region_merge (a := xPtr) (n1 := 32) (n2 := 32) (by omega) h)
    (by framecalc using m32 : ((region xPtr 32 ⋆ region (xPtr + 32#64) 32) ⋆ _) m)
  have m104 := sep_mono (P := region xPtr 64 ⋆ region (xPtr + 64#64) 40) (P' := region xPtr 104)
    (fun _ h => region_merge (a := xPtr) (n1 := 64) (n2 := 40) (by omega) h)
    (by framecalc using m64 : ((region xPtr 64 ⋆ region (xPtr + 64#64) 40) ⋆ _) m)
  have m144 := sep_mono (P := region xPtr 104 ⋆ region (xPtr + 104#64) 40) (P' := region xPtr 144)
    (fun _ h => region_merge (a := xPtr) (n1 := 104) (n2 := 40) (by omega) h)
    (by framecalc using m104 : ((region xPtr 104 ⋆ region (xPtr + 104#64) 40) ⋆ _) m)
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp m144
  refine sep_iff.mpr ⟨ma, mb, rfl, hd, ⟨fun _ => False, ?_⟩, hb⟩
  unfold CaHdrSlot; rw [memDom_empty]; framecalc using ha

private theorem caFullSlot_of_nf_slot {xPtr : BitVec 64} {w0 w1 : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
           FmpqPolySlot (xPtr + 32#64) ⋆ region (xPtr + 64#64) 80 ⋆ R) m) :
    (CaFullSlot xPtr ⋆ R) m := by
  obtain ⟨mP, mRest, rfl, hd, hP, hRest⟩ := sep_iff.mp
    (by framecalc using hm : (FmpqPolySlot (xPtr + 32#64) ⋆ _) m)
  obtain ⟨D, h32D⟩ := fmpqPolySlot_to_region32_dom hP
  have hAll := sep_iff.mpr ⟨mP, mRest, rfl, hd, h32D, hRest⟩
  have hSp := sep_mono (P := region (xPtr + 64#64) 80)
    (P' := region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40)
    (fun _ h => by
      have hs := (region_split (a := xPtr + 64#64) (n1 := 40) (n2 := 40) (by omega)) ▸ h
      rw [show xPtr + 64#64 + BitVec.ofNat 64 40 = xPtr + 104#64 by rw [BitVec.add_assoc]; rfl]
        at hs
      exact hs)
    (by framecalc using hAll : (region (xPtr + 64#64) 80 ⋆ _) (mP.union mRest))
  have hSl := caFullSlot_of_parts (by framecalc using hSp :
    (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
     region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆
     (MemDom D ⋆ R)) (mP.union mRest))
  obtain ⟨mA, mB, hEqA, hd2, ⟨D0, hA⟩, hB⟩ := sep_iff.mp hSl
  have hAll2 := sep_iff.mpr ⟨mA, mB, hEqA, hd2, hA, hB⟩
  have hMrg := memDom_merge (by framecalc using hAll2 : (MemDom D0 ⋆ MemDom D ⋆ _) (mP.union mRest))
  obtain ⟨mF, mR, hEqF, hd3, hF, hR⟩ := sep_iff.mp
    (by framecalc using hMrg : ((CaHdrSlot xPtr ⋆ MemDom (fun k => D0 k ∨ D k)) ⋆ R)
      (mP.union mRest))
  exact sep_iff.mpr ⟨mF, mR, hEqF, hd3, ⟨fun k => D0 k ∨ D k, hF⟩, hR⟩

private theorem fmpzMpolySlot_to_region40_dom {p : BitVec 64} {m : Mem 64}
  (hm : FmpzMpolySlot p m) :
    ∃ D : BitVec 64 → Prop, (region p 40 ⋆ MemDom D) m := by
  obtain ⟨alloc, cPtr, ePtr, nv, n, ws, es, _, hlen, halloc, _, h1⟩ := hm
  obtain ⟨mHdr, mBufs, rfl, hd, hHdr, hBufs⟩ := sep_iff.mp
    (by framecalc using h1 :
      ((cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
        cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ cell64 (p + 32#64) nv) ⋆
       (array64 cPtr ws ⋆ array (t := i32) ePtr es)) m)
  have hReg40 : region p 40 mHdr := by
    have harr : array64 p [cPtr, ePtr, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc, nv] mHdr := by
      dsimp only [array64, array]; framecalc using hHdr
    exact array64_to_region (by simp) harr
  obtain ⟨mC, mE, rfl, hd2, hC, hE⟩ := sep_iff.mp hBufs
  have hDomC : MemDom (inRange cPtr (8 * ws.length)) mC := by
    have h := array64_to_region (by omega) hC; rwa [region_eq_memDom (by omega)] at h
  obtain ⟨DE, hDomE⟩ := array32_to_dom_join es ePtr mE hE
  have hDomCE : MemDom (fun k => inRange cPtr (8 * ws.length) k ∨ DE k) (mC.union mE) := by
    have h := memDom_merge (by
      have h0 := sep_iff.mpr ⟨mC, mE, rfl, hd2, hDomC, hDomE⟩; framecalc using h0 :
      (MemDom (inRange cPtr (8 * ws.length)) ⋆ MemDom DE ⋆ emp) (mC.union mE))
    framecalc using h
  exact ⟨_, sep_iff.mpr ⟨mHdr, mC.union mE, rfl, hd, hReg40, hDomCE⟩⟩

private theorem caFullSlot_of_mpoly_slots {xPtr : BitVec 64} {w0 w1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
           region (xPtr + 32#64) 32 ⋆ FmpzMpolySlot (xPtr + 64#64) ⋆
           FmpzMpolySlot (xPtr + 104#64) ⋆ R) m) :
    (CaFullSlot xPtr ⋆ R) m := by
  obtain ⟨m1, mR1, rfl, hd1, h1, hR1⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzMpolySlot (xPtr + 64#64) ⋆ _) m)
  obtain ⟨D1, h1D⟩ := fmpzMpolySlot_to_region40_dom h1
  have hm1 := sep_iff.mpr ⟨m1, mR1, rfl, hd1, h1D, hR1⟩
  obtain ⟨m2, mR2, hEq2, hd2, h2, hR2⟩ := sep_iff.mp
    (by framecalc using hm1 : (FmpzMpolySlot (xPtr + 104#64) ⋆ _) (m1.union mR1))
  obtain ⟨D2, h2D⟩ := fmpzMpolySlot_to_region40_dom h2
  have hm2 := sep_iff.mpr ⟨m2, mR2, hEq2, hd2, h2D, hR2⟩
  have hSl := caFullSlot_of_parts (by framecalc using hm2 :
    (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
     region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆
     (MemDom D1 ⋆ MemDom D2 ⋆ R)) (m1.union mR1))
  obtain ⟨mA, mB, hEqA, hdA, ⟨D0, hA⟩, hB⟩ := sep_iff.mp hSl
  have hAll := sep_iff.mpr ⟨mA, mB, hEqA, hdA, hA, hB⟩
  have hM1 := memDom_merge (by framecalc using hAll : (MemDom D0 ⋆ MemDom D1 ⋆ _) (m1.union mR1))
  have hM2 := memDom_merge (by framecalc using hM1 : (MemDom _ ⋆ MemDom D2 ⋆ _) (m1.union mR1))
  obtain ⟨mF, mR, hEqF, hdF, hF, hR⟩ := sep_iff.mp
    (by framecalc using hM2 : ((CaHdrSlot xPtr ⋆ MemDom _) ⋆ R) (m1.union mR1))
  exact sep_iff.mpr ⟨mF, mR, hEqF, hdF, ⟨_, hF⟩, hR⟩

private theorem caFullSlot_of_mpoly_slot_reg {xPtr : BitVec 64} {w0 w1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
           region (xPtr + 32#64) 32 ⋆ FmpzMpolySlot (xPtr + 64#64) ⋆
           region (xPtr + 104#64) 40 ⋆ R) m) :
    (CaFullSlot xPtr ⋆ R) m := by
  obtain ⟨m1, mR1, rfl, hd1, h1, hR1⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzMpolySlot (xPtr + 64#64) ⋆ _) m)
  obtain ⟨D1, h1D⟩ := fmpzMpolySlot_to_region40_dom h1
  have hm1 := sep_iff.mpr ⟨m1, mR1, rfl, hd1, h1D, hR1⟩
  have hSl := caFullSlot_of_parts (by framecalc using hm1 :
    (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
     region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆
     (MemDom D1 ⋆ R)) (m1.union mR1))
  obtain ⟨mA, mB, hEqA, hdA, ⟨D0, hA⟩, hB⟩ := sep_iff.mp hSl
  have hAll := sep_iff.mpr ⟨mA, mB, hEqA, hdA, hA, hB⟩
  have hM1 := memDom_merge (by framecalc using hAll : (MemDom D0 ⋆ MemDom D1 ⋆ _) (m1.union mR1))
  obtain ⟨mF, mR, hEqF, hdF, hF, hR⟩ := sep_iff.mp
    (by framecalc using hM1 : ((CaHdrSlot xPtr ⋆ MemDom _) ⋆ R) (m1.union mR1))
  exact sep_iff.mpr ⟨mF, mR, hEqF, hdF, ⟨_, hF⟩, hR⟩

private theorem caFullSlot_of_reg_mpoly_slot {xPtr : BitVec 64} {w0 w1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
           region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆
           FmpzMpolySlot (xPtr + 104#64) ⋆ R) m) :
    (CaFullSlot xPtr ⋆ R) m := by
  obtain ⟨m1, mR1, rfl, hd1, h1, hR1⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzMpolySlot (xPtr + 104#64) ⋆ _) m)
  obtain ⟨D1, h1D⟩ := fmpzMpolySlot_to_region40_dom h1
  have hm1 := sep_iff.mpr ⟨m1, mR1, rfl, hd1, h1D, hR1⟩
  have hSl := caFullSlot_of_parts (by framecalc using hm1 :
    (cell64 xPtr w0 ⋆ cell64 (xPtr + 8#64) w1 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
     region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆
     (MemDom D1 ⋆ R)) (m1.union mR1))
  obtain ⟨mA, mB, hEqA, hdA, ⟨D0, hA⟩, hB⟩ := sep_iff.mp hSl
  have hAll := sep_iff.mpr ⟨mA, mB, hEqA, hdA, hA, hB⟩
  have hM1 := memDom_merge (by framecalc using hAll : (MemDom D0 ⋆ MemDom D1 ⋆ _) (m1.union mR1))
  obtain ⟨mF, mR, hEqF, hdF, hF, hR⟩ := sep_iff.mp
    (by framecalc using hM1 : ((CaHdrSlot xPtr ⋆ MemDom _) ⋆ R) (m1.union mR1))
  exact sep_iff.mpr ⟨mF, mR, hEqF, hdF, ⟨_, hF⟩, hR⟩

private theorem qPolyOfZPoly_length {cs : FmpzPoly} {den : Nat}
    (hPos : 0 < den) (hNorm : zPolyIsNormal cs) :
    (qPolyOfZPoly cs den).length = cs.length := by
  have hden0 : (den : Int) ≠ 0 := by omega
  have hEq : qPolyOfZPoly cs den = cs.map (fun c : Int => (c : Rat) / (den : Rat)) := by
    unfold qPolyOfZPoly
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      cases rest with
      | nil =>
        have hcNe : c ≠ 0 := by
          intro h0; subst h0; simp [zPolyIsNormal, zPolyNormalise] at hNorm
        have hqNe : (c : Rat) / (den : Rat) ≠ 0 := by
          intro hq
          have hdq : (den : Rat) ≠ 0 := fun h =>
            hden0 (by have := congrArg Rat.num h; simpa using this)
          have h2 : (c : Rat) = 0 := by
            have := congrArg (· * (den : Rat)) hq
            simp only [Rat.zero_mul] at this
            rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hdq, Rat.mul_one] at this
            exact this
          exact hcNe (by have := congrArg Rat.num h2; simpa using this)
        simp [qPolyNormalise, hqNe]
      | cons d ds =>
        have hNormTail : zPolyIsNormal (d :: ds) := by
          unfold zPolyIsNormal zPolyNormalise at hNorm ⊢
          cases h : zPolyNormalise (d :: ds) with
          | nil => rw [h] at hNorm; by_cases hc : c = 0 <;> simp [hc] at hNorm
          | cons e es =>
            rw [h] at hNorm
            have hTail : d :: ds = e :: es := (List.cons.inj hNorm).2
            rw [← hTail] at h; exact h.symm
        have ih' := ih hNormTail
        simp only [List.map_cons, qPolyNormalise] at ih' ⊢
        rw [ih']
  rw [hEq, List.length_map]

private theorem ca_reduce_in_field_wp_non_mpoly (Γ : Env)
    (hRem : Γ.Has "fmpq_poly_rem" CaDeps.fmpqPolyRemSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    {L : CaCtxLayout} {ctx xPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {x : CaElemRef} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hxWf : CaElemReduceWf cs x)
    (hxNotMq : ∀ fi num den, x ≠ .mpolyQ fi num den)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullReduceAt st xPtr x ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        (caFieldScale cs (caElemFieldIdx x) = 1 → caFieldScale cs (caElemFieldIdx x') = 1) →
        (∀ z : CComplex, caDen cs.toRef x = some z → caDen cs.toRef x' = some z) →
        (CaIsPole cs x → CaIsPole cs x') →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' xPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot xPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_reduce_in_field.body (ctx, xPtr, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  dsimp only [Func.wp, ca_reduce_in_field, ca_reduce_in_field_body]
  cases x with
  | special tag =>
    dsimp only [CaFullReduceAt, CaElemReduceWf, CaElemWf] at hm hxWf
    obtain ⟨mS, mR, hEqS, hdS, ⟨fIdxW, hSCells⟩, hRS⟩ := sep_iff.mp
      (by framecalc using hm : (CaFullAt st xPtr (.special tag) ⋆ _) m)
    have hTagNe : BitVec.ofNat 64 tag ≠ 0#64 := fun heq => by
      have ⟨h1, h2⟩ : 0 < tag ∧ tag < 2 ^ 64 := hxWf
      have h := congrArg BitVec.toNat heq
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, h0] at h; omega
    have hldSp : loadVal m i64 (xPtr + 8#64) = some (BitVec.ofNat 64 tag) := by
      rw [← hEqS]; exact loadVal_of_memSub (memSub_union_left hdS)
        (loadVal_cell64 (by framecalc using hSCells))
    wp_unfold; refine ⟨BitVec.ofNat 64 tag, hldSp, ?_⟩
    fbranch _h hbad
    · exact (hQ 1#64 st ar (.special tag) m (Or.inr rfl)
        ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩).1 rfl
        hxWf id (fun _ h => h) id hm
    · exact absurd hbad hTagNe
  | rat q =>
    dsimp only [CaFullReduceAt, CaFullAt, CaElemReduceWf, CaElemWf] at hm hxWf
    have hldSp : loadVal m i64 (xPtr + 8#64) = some 0#64 := loadVal_cell64 (by framecalc using hm)
    have hldFi : loadVal m i64 xPtr = some 0#64 := loadVal_cell64 (by framecalc using hm)
    have hldFields := caCtxFullAt_load_fields (m := m) (by framecalc using hm)
    have hldPoly := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
    have hldPool := caCtxFullAt_load_pool (m := m) (by framecalc using hm)
    have hf0Lt : 0 < cs.fields.length := (List.getElem?_eq_some_iff.mp hctxWf.2.2.2.2.1).1
    have hldKind : loadVal m i64 (L.fieldsPtr + 0#64 * 96#64) = some 0#64 := by
      have h := caCtxFullAt_load_field_kind (m := m) hf0Lt (by framecalc using hm)
      have h0 : cs.fields[0]'hf0Lt = .qq :=
        Option.some.inj ((List.getElem?_eq_getElem hf0Lt).symm.trans hctxWf.2.2.2.2.1)
      rw [h0] at h; simpa [caFieldKindBv] using h
    wp_unfold; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h; · exact absurd hbad (by decide)
    refine ⟨L.fieldsPtr, hldFields, 0#64, hldFi, L.polyPtr, hldPoly, L.poolPtr, hldPool,
      0#64, hldKind, ?_⟩
    fbranch _h0 hbad0
    · exact (hQ 1#64 st ar (.rat q) m (Or.inr rfl)
        ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩).1 rfl
        hxWf id (fun _ h => h) id hm
    · exact absurd rfl hbad0
  | nf fi P =>
    dsimp only [CaFullReduceAt, CaFullAt, CaElemReduceWf, CaElemWf] at hm hxWf
    obtain ⟨hfiLt, ⟨eIdx, nfMod, hfiEq⟩, hPNorm⟩ := hxWf
    have hfiLt : fi < cs.fields.length := by
      cases h : decide (fi < cs.fields.length)
      · rw [List.getElem?_eq_none (by simp at h; omega)] at hfiEq; cases hfiEq
      · simpa using h
    have hfiElem : cs.fields[fi]'hfiLt = .nf eIdx nfMod :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfiEq)
    have hfw := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
    rw [hfiElem] at hfw
    obtain ⟨_, Pz, z0, ent, hent, hEntKind, hModMonic, hModLen2, hModRoot⟩ := hfw
    have hModNe : nfMod ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hFiLt24 : fi < 2 ^ 24 := by
      have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
    have hFpAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 =
        L.fieldsPtr + BitVec.ofNat 64 (96 * fi) := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    have hldSp : loadVal m i64 (xPtr + 8#64) = some 0#64 := loadVal_cell64 (by framecalc using hm)
    have hldFi : loadVal m i64 xPtr = some (BitVec.ofNat 64 fi) :=
      loadVal_cell64 (by framecalc using hm)
    have hldFields := caCtxFullAt_load_fields (m := m) (by framecalc using hm)
    have hldPoly := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
    have hldPool := caCtxFullAt_load_pool (m := m) (by framecalc using hm)
    have hldKind : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 1#64 := by
      have h := caCtxFullAt_load_field_kind (m := m) hfiLt (by framecalc using hm)
      rw [hfiElem] at h; simpa [hFpAddr, caFieldKindBv] using h
    wp_unfold; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h; · exact absurd hbad (by decide)
    refine ⟨L.fieldsPtr, hldFields, BitVec.ofNat 64 fi, hldFi, L.polyPtr, hldPoly,
      L.poolPtr, hldPool, 1#64, hldKind, ?_⟩
    fbranch hbad0 _h0; · exact absurd hbad0 (by decide)
    refine ⟨1#64, hldKind, ?_⟩
    fbranch _h1 hbad1; rotate_left; · exact absurd rfl hbad1
    -- Join after `if (x->nf.length >= f->nf_mod.length) fmpq_poly_rem(...)`
    refine wp_join_group
      (fun _ m1 => ∃ (st1 : PoolState) (ar1 : ArenaState) (rem : FmpqPoly),
        CaPolyStep st st1 ar ar1 ∧ qPolyIsNormal rem ∧ rem.length < nfMod.length ∧
        evalQPolyC rem z0 = evalQPolyC P z0 ∧
        (CaCtxFullAt L ctx st1 ar1 cs ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆
          cell64 (xPtr + 8#64) 0#64 ⋆
         BigRat.Slot (xPtr + 16#64) ⋆ FmpqPolyAt st1 (xPtr + 32#64) rem ⋆
         region (xPtr + 64#64) 80 ⋆ R) m1)
      (fun _ _ m1 ⟨st1, ar1, rem, hStep1, hRemNorm, hRemLt, hRemEval, hm1⟩ => by
        -- Load x->nf.length (= rem.length)
        have hRemLenLt : rem.length < 2 ^ 58 := by
          obtain
            ⟨mP, _, _, _, ⟨csR, denR, hDPos, hCN, _, _, hEqR, _, _, hsR, cTR, _, hHL, hAL, _, _, _⟩,
              _⟩ :=
            sep_iff.mp (by framecalc using hm1 : (FmpqPolyAt st1 (xPtr + 32#64) rem ⋆ _) m1)
          have hRL : rem.length = csR.length := by rw [hEqR]; exact qPolyOfZPoly_length hDPos hCN
          omega
        have hldRemLen : loadVal m1 i64 (xPtr + 48#64) = some (BitVec.ofNat 64 rem.length) := by
          obtain
            ⟨mP, _, hEqP, hdP,
              ⟨csR, denR, hDPos, hCN, _, _, hEqR, cP, hdH, hsR, cTR, _, hHL, _, _, _, hC⟩, _⟩ :=
            sep_iff.mp (by framecalc using hm1 : (FmpqPolyAt st1 (xPtr + 32#64) rem ⋆ _) m1)
          have hRL : rem.length = csR.length := by rw [hEqR]; exact qPolyOfZPoly_length hDPos hCN
          rw [hRL, ← hEqP]
          have hAddr48 : xPtr + 48#64 = xPtr + 32#64 + 16#64 := by rw [BitVec.add_assoc]; rfl
          rw [hAddr48]
          exact loadVal_of_memSub (memSub_union_left hdP) (loadVal_cell64 (by framecalc using hC))
        have hDenEq : caDen cs.toRef (.nf fi P) = some (evalQPolyC rem z0) := by
          unfold caDen CaCtxState.toRef
          simp only [List.getElem?_map, hfiEq, Option.map_some, CaFieldEntry.toRef,
            CaFieldRef.env, hent, hEntKind, List.getElem?_cons_zero]
          dsimp only [CaExtKind.denote]; rw [hRemEval]
        wp_unfold; refine ⟨BitVec.ofNat 64 rem.length, hldRemLen, ?_⟩
        fbranch hLen0 hLenNz
        · -- rem.length == 0 -> demote to QQ (0/1)
          have hRemNil : rem = [] := List.eq_nil_of_length_eq_zero (by
            have h1 := congrArg BitVec.toNat hLen0
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1)
          obtain ⟨FA1, hSp1, hRe1⟩ := caCtxFullAt_split_arena
            (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m1)
          obtain ⟨ar2, har2, hExt12, hm1r⟩ := fmpqPolyAt_retire_to_region32 hStep1.2.2.1
            (by framecalc using hSp1 : (FlintArenaAt L.arenaPtr ar1 ⋆
              FmpqPolyAt st1 (xPtr + 32#64) rem ⋆ _) m1)
          have hm1C := hRe1 ar2 (region (xPtr + 32#64) 32 ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆
            cell64 (xPtr + 8#64) 0#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
            region (xPtr + 64#64) 80 ⋆ R) m1 (by framecalc using hm1r)
          obtain ⟨mQ, mRest, hEqQ, hdQ, ⟨wn, wd, hQCells⟩, hRest⟩ := sep_iff.mp
            (by framecalc using hm1C : (BigRat.Slot (xPtr + 16#64) ⋆ _) m1)
          have hm1q := sep_iff.mpr ⟨mQ, mRest, hEqQ, hdQ, hQCells, hRest⟩
          obtain ⟨ok0, hS1⟩ := store_cell64 (m := m1) 0#64
            (by framecalc using hm1q : (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ _) m1)
          obtain ⟨ok1, hS2⟩ := store_cell64 (m := storeMem m1 i64 xPtr 0#64) 1#64
            (by framecalc using hS1 : (cell64 (xPtr + 16#64) wn ⋆ _) _)
          obtain ⟨ok2, hS3⟩ :=
            store_cell64 (m := storeMem (storeMem m1 i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64) 3#64
            (by framecalc using hS2 : (cell64 (xPtr + 24#64) wd ⋆ _) _)
          refine ⟨ok0, ok1, ok2, ?_⟩
          have hRat0 : (BigRat.AtRat st1 (xPtr + 16#64) 0 ⋆
              (CaCtxFullAt L ctx st1 ar2 cs ⋆ cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
               region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80 ⋆ R))
              (storeMem (storeMem (storeMem m1 i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64)
                i64 (xPtr + 24#64) 3#64) := by
            have hsp : ((cell64 (xPtr + 16#64) 1#64 ⋆ cell64 (xPtr + 16#64 + 8#64) 3#64) ⋆
                (CaCtxFullAt L ctx st1 ar2 cs ⋆ cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
                 region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80 ⋆ R))
                (storeMem (storeMem (storeMem m1 i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64)
                  i64 (xPtr + 24#64) 3#64) := by framecalc using hS3
            obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
            refine sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨1#64, 3#64, ha, BigInt.Denotes.zero st1,
              BigInt.Denotes.one st1⟩, hb⟩
          have hReg112 := sep_mono (P := region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80)
            (P' := region (xPtr + 32#64) 112)
            (fun _ h => by
              have h0 := region_merge (a := xPtr + 32#64) (n1 := 32) (n2 := 80) (by omega)
                (by rw
                  [show xPtr + 32#64 + BitVec.ofNat 64 32 = xPtr +
                    64#64 by rw [BitVec.add_assoc]; rfl]; exact h)
              exact h0)
            (by framecalc using hRat0 : ((region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80) ⋆ _)
              (storeMem (storeMem (storeMem m1 i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64)
                i64 (xPtr + 24#64) 3#64))
          exact (hQ 1#64 st1 ar2 (.rat 0) _ (Or.inr rfl)
            ⟨hStep1.1, hStep1.2.1, har2, ArenaState.Extends.trans hStep1.2.2.2 hExt12⟩).1 rfl
            trivial
              (fun _ =>
                by simp [caFieldScale, caElemFieldIdx, hctxWf.2.2.2.2.1, CaFieldEntry.scale])
            (fun z hz => by
              rw [hDenEq, hRemNil] at hz; simp [evalQPolyC] at hz
              subst hz; simp [caDen, CReal.ofRat_zero])
            (fun h => False.elim h) (by dsimp only [CaFullAt]; framecalc using hReg112)
        · -- rem.length != 0: check rem.length == 1
          refine ⟨BitVec.ofNat 64 rem.length, hldRemLen, ?_⟩
          fbranch hLen1 hLenGt1
          -- rem.length == 1 -> demote to QQ via br_normalize(pool, &x->q, x->nf.coeffs[0],
          -- x->nf.den)
          ·
            have hRemL1 : rem.length = 1 := by
              have h1 := congrArg BitVec.toNat hLen1
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
            obtain
              ⟨mP, mRest, hEqP, hdP, ⟨csR, denR, hDenPos, hCsNorm, _, _, hEqR, cP, hdH, hsR, cTR,
              _, hHsLen, _, hListD, hDenD, hCellsP⟩, hRest⟩ := sep_iff.mp
              (by framecalc using hm1 : (FmpqPolyAt st1 (xPtr + 32#64) rem ⋆ _) m1)
            have hCsL1 : csR.length = 1 := by
              have := qPolyOfZPoly_length hDenPos hCsNorm; rw [← hEqR] at this; omega
            rcases csR with _ | ⟨c0, _ | _⟩ <;> simp at hCsL1
            rcases hsR with _ | ⟨h0, _ | _⟩ <;> simp at hHsLen
            have hRemEqC : rem = [Rat.divInt c0 denR] := by
              rw [hEqR, Rat.divInt_eq_div]; unfold qPolyOfZPoly qPolyNormalise
              have hqNe : (c0 : Rat) / (denR : Rat) ≠ 0 := by
                intro hq; rw [hEqR] at hRemL1
                simp [qPolyOfZPoly, qPolyNormalise, hq] at hRemL1
              simp only [List.map_cons, List.map_nil, qPolyNormalise, hqNe, ↓reduceIte]; rfl
            have hC0Den : BigInt.Denotes st1 h0 c0 := hListD.1
            obtain ⟨ok0, hm2⟩ := store_cell64 (m := m1) 0#64
              (by framecalc using hm1 : (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ _) m1)
            have hm2Un : (cell64 (xPtr + 32#64) cP ⋆ cell64 (xPtr + 40#64) hdH ⋆
                cell64 cP h0 ⋆
                (cell64 (xPtr + 48#64) 1#64 ⋆
                  cell64 (xPtr + 56#64) (BitVec.ofNat 64 (1 + cTR.length)) ⋆
                 array64 (cP + 8#64) cTR ⋆ CaCtxFullAt L ctx st1 ar1 cs ⋆ cell64 xPtr 0#64 ⋆
                 cell64 (xPtr + 8#64) 0#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
                 region (xPtr + 64#64) 80 ⋆ R)) (storeMem m1 i64 xPtr 0#64) := by
              have hP0 : (cell64 (xPtr + 32#64) cP ⋆ cell64 (xPtr + 40#64) hdH ⋆
                  cell64 (xPtr + 48#64) 1#64 ⋆
                    cell64 (xPtr + 56#64) (BitVec.ofNat 64 (1 + cTR.length)) ⋆
                  cell64 cP h0 ⋆ array64 (cP + 8#64) cTR) mP := by
                simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
                  array64] at hCellsP
                framecalc using hCellsP
              have hAll0 := sep_iff.mpr ⟨mP, mRest, hEqP, hdP, hP0, hRest⟩
              obtain ⟨_, hS1'⟩ := store_cell64 (m := m1) 0#64
                (by framecalc using hAll0 : (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ _) m1)
              framecalc using hS1'
            have hldCP : loadVal (storeMem m1 i64 xPtr 0#64) i64 (xPtr + 32#64) = some cP :=
              loadVal_cell64 (by framecalc using hm2Un)
            have hldH0 : loadVal (storeMem m1 i64 xPtr 0#64) i64 cP = some h0 :=
              loadVal_cell64 (by framecalc using hm2Un)
            have hldHd : loadVal (storeMem m1 i64 xPtr 0#64) i64 (xPtr + 40#64) = some hdH :=
              loadVal_cell64 (by framecalc using hm2Un)
            refine ⟨ok0, cP, hldCP, h0, by simpa using hldH0, hdH, hldHd, ?_⟩
            -- Retire FmpqPolyAt into ar2, then split BiPool for br_normalize
            obtain ⟨FA1, hSp1, hRe1⟩ := caCtxFullAt_split_arena
              (by framecalc using hm2 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ _)
                (storeMem m1 i64 xPtr 0#64))
            obtain ⟨ar2, har2, hExt12, hm2r⟩ := fmpqPolyAt_retire_to_region32 hStep1.2.2.1
              (by framecalc using hSp1 : (FlintArenaAt L.arenaPtr ar1 ⋆
                FmpqPolyAt st1 (xPtr + 32#64) rem ⋆ _) (storeMem m1 i64 xPtr 0#64))
            have hm2C := hRe1 ar2 (region (xPtr + 32#64) 32 ⋆ cell64 xPtr 0#64 ⋆
              cell64 (xPtr + 8#64) 0#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
              region (xPtr + 64#64) 80 ⋆ R) (storeMem m1 i64 xPtr 0#64) (by framecalc using hm2r)
            obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_pool
              (by framecalc using hm2C : (CaCtxFullAt L ctx st1 ar2 cs ⋆ _)
                (storeMem m1 i64 xPtr 0#64))
            refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, c0, (denR : Int),
              FP st1 ⋆ cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
              region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80 ⋆ R,
              hStep1.1, hC0Den, hDenD, by framecalc using hSpP,
              fun rcN st2 m3 _ hst2 hExt2 => ⟨fun _ hDenNe0 hm3 => ?_, fun _ hm3 => ?_⟩⟩
            · -- br_normalize succeeded (rc = 1)!
              have hF2 := sep_mono (P := FP st1) (P' := FP st2)
                (fun _ h => hMonoP st1 st2 _ hExt2 h) (by framecalc using hm3 : (FP st1 ⋆ _) m3)
              have hm3C :=
                hReP st2 (BigRat.At st2 (xPtr + 16#64) (BigRat.mkNorm c0 (denR : Int) hDenNe0) ⋆
                cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
                region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80 ⋆ R) m3 (by framecalc using hF2)
              have hAtR := sep_mono
                (P := BigRat.At st2 (xPtr + 16#64) (BigRat.mkNorm c0 (denR : Int) hDenNe0))
                (P' := BigRat.AtRat st2 (xPtr + 16#64) (Rat.divInt c0 (denR : Int)))
                (fun _ h => bigRatAt_mkNorm_to_atRat hDenNe0 h)
                (by framecalc using hm3C : (BigRat.At st2 (xPtr + 16#64) _ ⋆ _) m3)
              have hReg112 := sep_mono (P := region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80)
                (P' := region (xPtr + 32#64) 112)
                (fun _ h => region_merge (a := xPtr + 32#64) (n1 := 32) (n2 := 80) (by omega)
                  (by rw
                    [show xPtr + 32#64 + BitVec.ofNat 64 32 = xPtr +
                      64#64 by rw [BitVec.add_assoc]; rfl]; exact h))
                (by framecalc using hAtR :
                  ((region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 80) ⋆ _) m3)
              wp_unfold
              exact (hQ 1#64 st2 ar2 (.rat (Rat.divInt c0 (denR : Int))) m3 (Or.inr rfl)
                ⟨hst2, PoolState.Extends.trans hStep1.2.1 hExt2, har2,
                 ArenaState.Extends.trans hStep1.2.2.2 hExt12⟩).1 rfl
                trivial
                  (fun _ =>
                    by simp [caFieldScale, caElemFieldIdx, hctxWf.2.2.2.2.1, CaFieldEntry.scale])
                (fun z hz => by
                  rw [hDenEq, hRemEqC] at hz
                  simp only [evalQPolyC] at hz
                  have hm0 : CComplex.cMul z0 (0, 0) = (0, 0) := by
                    unfold CComplex.cMul; ext <;> simp
                                            [CReal.mul_zero, CReal.sub_zero, CReal.add_zero]
                  rw [hm0] at hz
                  have ha0 : CComplex.cAdd (CReal.ofRat (Rat.divInt c0 ↑denR), 0) (0, 0) =
                      (CReal.ofRat (Rat.divInt c0 ↑denR), 0) := by
                    unfold CComplex.cAdd; ext <;> simp [CReal.add_zero]
                  rw [ha0] at hz; cases Option.some.inj hz; rfl)
                (fun h => False.elim h) (by dsimp only [CaFullAt]; framecalc using hReg112)
            · -- br_normalize returned 0
              have hF2 := sep_mono (P := FP st1) (P' := FP st2)
                (fun _ h => hMonoP st1 st2 _ hExt2 h) (by framecalc using hm3 : (FP st1 ⋆ _) m3)
              have hm3C := hReP st2 (BigRat.Slot (xPtr + 16#64) ⋆ cell64 xPtr 0#64 ⋆
                cell64 (xPtr + 8#64) 0#64 ⋆ region (xPtr + 32#64) 32 ⋆
                region (xPtr + 64#64) 80 ⋆ R) m3 (by framecalc using hF2)
              have hSp80 := sep_mono (P := region (xPtr + 64#64) 80)
                (P' := region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40)
                (fun _ h => by
                  have hs := (region_split (a := xPtr + 64#64) (n1 := 40) (n2 := 40) (by omega)) ▸ h
                  rw [show xPtr + 64#64 + BitVec.ofNat 64 40 = xPtr +
                    104#64 by rw [BitVec.add_assoc]; rfl] at hs
                  exact hs)
                (by framecalc using hm3C : (region (xPtr + 64#64) 80 ⋆ _) m3)
              have hSl := caFullSlot_of_parts (m := m3) (by framecalc using hSp80)
              wp_unfold
              exact (hQ 0#64 st2 ar2 (.rat 0) m3 (Or.inl rfl)
                ⟨hst2, PoolState.Extends.trans hStep1.2.1 hExt2, har2,
                 ArenaState.Extends.trans hStep1.2.2.2 hExt12⟩).2 rfl (by framecalc using hSl)
          · -- rem.length >= 2: return 1 with (.nf fi rem)
            exact (hQ 1#64 st1 ar1 (.nf fi rem) m1 (Or.inr rfl) hStep1).1 rfl
              ⟨hfiLt, ⟨eIdx, nfMod, hfiEq⟩, hRemNorm⟩ id
              (fun z hz => by
                rw [hDenEq] at hz; unfold caDen CaCtxState.toRef
                simp only [List.getElem?_map, hfiEq, Option.map_some, CaFieldEntry.toRef,
                  CaFieldRef.env, hent, hEntKind, List.getElem?_cons_zero]
                exact hz)
              (fun h => False.elim h) (by dsimp only [CaFullAt]; framecalc using hm1))
      (fun _ hAfterRem => ?_)
    -- Check `if (x->nf.length >= f->nf_mod.length)`
    obtain ⟨FPF, hSpPF, hMonoPF, hRePF⟩ := caCtxFullAt_split_poly_field hfiLt
      (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    rw [hfiElem] at hSpPF
    have hPLenLt : P.length < 2 ^ 58 := by
      obtain
        ⟨mP, _, _, _, ⟨csP, denP, hDP, hCN, _, _, hEqP, _, _, hsP, cTP, _, hHL, hAL, _, _, _⟩, _⟩ :=
        sep_iff.mp (by framecalc using hm : (FmpqPolyAt st (xPtr + 32#64) P ⋆ _) m)
      have hPL : P.length = csP.length := by rw [hEqP]; exact qPolyOfZPoly_length hDP hCN
      omega
    have hModLenLt : nfMod.length < 2 ^ 58 := by
      obtain ⟨mF, _, _, _, ⟨_, hFCells⟩, _⟩ := sep_iff.mp
        (by framecalc using hSpPF : (CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi))
          (.nf eIdx nfMod) ⋆ _) m)
      obtain
        ⟨mM, _, _, _, ⟨csM, denM, hDM, hCN, _, _, hEqM, _, _, hsM, cTM, _, hHL, hAL, _, _, _⟩, _⟩ :=
        sep_iff.mp (by framecalc using hFCells : (FmpqPolyAt st
          (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) nfMod ⋆ _) mF)
      have hML : nfMod.length = csM.length := by rw [hEqM]; exact qPolyOfZPoly_length hDM hCN
      omega
    have hldPLen : loadVal m i64 (xPtr + 48#64) = some (BitVec.ofNat 64 P.length) := by
      obtain
        ⟨mP, _, hEqP, hdP, ⟨csP, denP, hDP, hCN, _, _, hEqR, _, _, hsP, _, _, hHL, _, _, _, hC⟩,
          _⟩ :=
        sep_iff.mp (by framecalc using hm : (FmpqPolyAt st (xPtr + 32#64) P ⋆ _) m)
      have hPL : P.length = csP.length := by rw [hEqR]; exact qPolyOfZPoly_length hDP hCN
      rw [hPL, ← hEqP, show xPtr + 48#64 = xPtr + 32#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
      exact loadVal_of_memSub (memSub_union_left hdP) (loadVal_cell64 (by framecalc using hC))
    have hldModLen : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 40#64) =
        some (BitVec.ofNat 64 nfMod.length) := by
      obtain ⟨mF, _, hEqF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp
        (by framecalc using hSpPF : (CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi))
          (.nf eIdx nfMod) ⋆ _) m)
      obtain
        ⟨mM, _, hEqM, hdM, ⟨csM, denM, hDM, hCN, _, _, hEqR, _, _, hsM, _, _, hHL, _, _, _, hC⟩,
          _⟩ :=
        sep_iff.mp (by framecalc using hFCells : (FmpqPolyAt st
          (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) nfMod ⋆ _) mF)
      have hML : nfMod.length = csM.length := by rw [hEqR]; exact qPolyOfZPoly_length hDM hCN
      rw [hML, hFpAddr, ← hEqF]
      have hOff40 : L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 40#64 =
          L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64 + 16#64 := by
        rw [BitVec.add_assoc (L.fieldsPtr + BitVec.ofNat 64 (96 * fi))]; rfl
      rw [hOff40]
      have hLdM : loadVal mF i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64 + 16#64) =
          some (BitVec.ofNat 64 csM.length) := by
        rw [← hEqM]
        exact loadVal_of_memSub (memSub_union_left hdM) (loadVal_cell64 (by framecalc using hC))
      exact loadVal_of_memSub (memSub_union_left hdF) hLdM
    wp_unfold
    refine ⟨BitVec.ofNat 64 P.length, hldPLen, BitVec.ofNat 64 nfMod.length, hldModLen, ?_⟩
    fbranch hGe hLt
    · -- Call fmpq_poly_rem(ctx->poly, &x->nf, &x->nf, &f->nf_mod)
      refine ⟨L.polyPtr, hldPoly, ?_⟩
      have hPreRem : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆
          FmpqPolyAt st (xPtr + 32#64) P ⋆
          (fun mR => FmpqPolyReads st mR (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 24#64) nfMod ∧
            (CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (.nf eIdx nfMod) ⋆
             cell64 ctx L.polyPtr ⋆ FPF st ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆
             cell64 (xPtr + 8#64) 0#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
             region (xPtr + 64#64) 80 ⋆ R) mR)) m := by
        have hsp : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆
            FmpqPolyAt st (xPtr + 32#64) P) ⋆
            (CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (.nf eIdx nfMod) ⋆
             cell64 ctx L.polyPtr ⋆ FPF st ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆
             cell64 (xPtr + 8#64) 0#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
             region (xPtr + 64#64) 80 ⋆ R)) m := by framecalc using hSpPF
        obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
        have hModR : FmpqPolyReads st mb (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 24#64) nfMod :=
          by
          obtain ⟨mF, _, rfl, hdF, ⟨_, hFC⟩, _⟩ := sep_iff.mp
            (by framecalc using hb : (CaFieldFullAt st
              (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (.nf eIdx nfMod) ⋆ _) mb)
          obtain ⟨mM, _, rfl, hdM, hMAt, _⟩ := sep_iff.mp
            (by framecalc using hFC : (FmpqPolyAt st
              (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) nfMod ⋆ _) mF)
          rw [hFpAddr]
          exact ⟨mM, memSub_trans (memSub_union_left hdM) (memSub_union_left hdF), hMAt⟩
        exact sep_iff.mpr ⟨ma, mb, rfl, hd, ha, ⟨hModR, hb⟩⟩
      refine wp_call_spec hRem ?_; dsimp only [vals, Arg.val]
      refine ⟨L.poolPtr, L.arenaPtr, st, ar, P, nfMod, _, hst, har, hModNe,
        by simpa using hPreRem,
        fun rcR st1 ar1 rem m1 _ hStep1 => ⟨fun _ ⟨q, hDiv⟩ hm1 => ?_, fun _ hm1 => ?_⟩⟩
      · wp_unfold; fbranch hbad _h; · exact absurd hbad (by decide)
        have hF1 := sep_mono (P := FPF st) (P' := FPF st1)
          (fun _ h => hMonoPF st st1 _ hStep1.2.1 h) (by framecalc using hm1 : (FPF st ⋆ _) m1)
        have hFld1 := sep_mono
          (P := CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (.nf eIdx nfMod))
          (P' := CaFieldFullAt st1 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (.nf eIdx nfMod))
          (fun _ h => CaFieldFullAt.mono hStep1.2.1 h)
          (by framecalc using hF1 : (CaFieldFullAt st _ (.nf eIdx nfMod) ⋆ _) m1)
        have hm1C := hRePF st1 ar1 (FmpqPolyAt st1 (xPtr + 32#64) rem ⋆
          cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
          BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 64#64) 80 ⋆ R) m1
          (by rw [hfiElem]; framecalc using hFld1)
        have hRemLtMod : rem.length < nfMod.length := by
          rcases hDiv.2.2.2.1 with rfl | hlt
          · simp; omega
          · have hMn : qPolyNormalise nfMod = nfMod := hModMonic.1.symm
            rw [hMn] at hlt; exact hlt
        exact hAfterRem () m1 ⟨st1, ar1, rem, hStep1, hDiv.2.2.1, hRemLtMod,
          qPolyDivremSpec_evalQPolyC hDiv hModRoot, by framecalc using hm1C⟩
      · wp_unfold; fbranch _h0 hbad0
        · have hF1 := sep_mono (P := FPF st) (P' := FPF st1)
            (fun _ h => hMonoPF st st1 _ hStep1.2.1 h) (by framecalc using hm1 : (FPF st ⋆ _) m1)
          have hFld1 := sep_mono
            (P := CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (.nf eIdx nfMod))
            (P' := CaFieldFullAt st1 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (.nf eIdx nfMod))
            (fun _ h => CaFieldFullAt.mono hStep1.2.1 h)
            (by framecalc using hF1 : (CaFieldFullAt st _ (.nf eIdx nfMod) ⋆ _) m1)
          have hm1C := hRePF st1 ar1 (FmpqPolySlot (xPtr + 32#64) ⋆
            cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
            BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 64#64) 80 ⋆ R) m1
            (by rw [hfiElem]; framecalc using hFld1)
          have hSl := caFullSlot_of_nf_slot (m := m1) (by framecalc using hm1C)
          exact (hQ 0#64 st1 ar1 (.rat 0) m1 (Or.inl rfl) hStep1).2 rfl (by framecalc using hSl)
        · exact absurd rfl hbad0
    · -- x->nf.length < f->nf_mod.length: jump directly to hAfterRem
      have hPLtM : P.length < nfMod.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hLt; exact hLt
      exact hAfterRem () m ⟨st, ar, P,
        ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩,
        hPNorm, hPLtM, rfl, by framecalc using hm⟩
  | mpolyQ fi num den => exact absurd rfl (hxNotMq fi num den)

private theorem caComplexDiv_ofRat_int (a b : Int) (hb : b ≠ 0) :
    caComplexDiv (CReal.ofRat (a : Rat), 0) (CReal.ofRat (b : Rat), 0) =
      (CReal.ofRat (Rat.divInt a b), 0) := by
  unfold caComplexDiv caComplexInv CComplex.cMul
  have hqNe : (b : Rat) ≠ 0 := fun h => hb (by have := congrArg Rat.num h; simpa using this)
  have hq2Ne : (b : Rat) * (b : Rat) ≠ 0 :=
    fun h => hqNe (by rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact h1)
  have hInv2 : ((b : Rat) * (b : Rat))⁻¹ = (b : Rat)⁻¹ * (b : Rat)⁻¹ := by
    have h1 : ((b : Rat) * (b : Rat)) * ((b : Rat) * (b : Rat))⁻¹ =
        ((b : Rat) * (b : Rat)) * ((b : Rat)⁻¹ * (b : Rat)⁻¹) := by
      rw [Rat.mul_inv_cancel _ hq2Ne, Rat.mul_assoc,
          ← Rat.mul_assoc (b : Rat) (b : Rat)⁻¹,
          Rat.mul_inv_cancel _ hqNe, Rat.one_mul, Rat.mul_inv_cancel _ hqNe]
    have h2 := congrArg (((b : Rat) * (b : Rat))⁻¹ * ·) h1
    simpa [← Rat.mul_assoc, Rat.inv_mul_cancel _ hq2Ne, Rat.one_mul] using h2
  dsimp only
  simp only [CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.sub_zero, CReal.neg_zero]
  ext
  · rw [← CReal.ofRat_mul, ← CReal.ofRat_inv, ← CReal.ofRat_mul, ← CReal.ofRat_mul,
        hInv2, ← Rat.mul_assoc (b : Rat), Rat.mul_inv_cancel _ hqNe, Rat.one_mul,
        ← Rat.div_def, ← Rat.divInt_eq_div]
  · rfl

private theorem fmpzMpolyAt_load_exp0 {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : P.terms.length = 1)
    (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    ∃ ePtr : BitVec 64,
      loadVal m i64 (p + 8#64) = some ePtr ∧
      (P.terms[0]'(by omega)).exp.length = P.nvars ∧
      ∀ (vv : BitVec 64) (hv : vv.toNat < P.nvars),
        loadVal m i32 (ePtr + vv * 4#64) =
          some (BitVec.ofNat 32 ((P.terms[0]'(by omega)).exp[vv.toNat]'(by
            have : (P.terms[0]'(by omega)).exp.length = P.nvars := by
              obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hCan, _, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
              exact (hCan.1 (P.terms[0]'(by omega)) (List.getElem_mem (by omega))).2
            omega))) := by
  obtain ⟨mP, mR, rfl, hd, ⟨cPtr, ePtr, hs, cT, eT, hCan, _, _, _, _, _, hC⟩, _⟩ := sep_iff.mp hm
  have hExpLen : (P.terms[0]'(by omega)).exp.length = P.nvars :=
    (hCan.1 (P.terms[0]'(by omega)) (List.getElem_mem (by omega))).2
  have hFlat : mpolyEncodeExps P.terms = (P.terms[0]'(by omega)).exp.map (BitVec.ofNat 32) := by
    cases P with
    | mk nv ts =>
      dsimp only at h1 ⊢
      rcases ts with _ | ⟨t, _ | _⟩ <;> simp at h1
      simp [mpolyEncodeExps]
  refine ⟨ePtr, loadVal_of_memSub (memSub_union_left hd) (loadVal_cell64 (by framecalc using hC)),
    hExpLen, fun vv hv => ?_⟩
  have hC' : (array (t := i32) ePtr (((P.terms[0]'(by omega)).exp.map (BitVec.ofNat 32)) ++ eT) ⋆
      (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cT.length)) ⋆
       cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆ array64 cPtr (hs ++ cT))) mP := by
    rw [← hFlat]; framecalc using hC
  have h := array32_load_idx_join _ ePtr _ mP hC' vv.toNat (by simp [hExpLen]; omega)
  rw [List.getElem_append_left (by simp [hExpLen]; omega)] at h
  simp only [List.getElem_map, bv64_ofNat_toNat_eq] at h
  exact loadVal_of_memSub (memSub_union_left hd) h

private theorem ca_reduce_mpoly_repack_field {st st' : PoolState} {p extP idealP hSc : BitVec 64}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {idealCap : Nat} {FR : Mem 64 → Prop} {m : Mem 64}
    (hExt : PoolState.Extends st st') (hIdLe : ideal.length ≤ idealCap)
    (hIdCapLt : idealCap < 2 ^ 30) (hScD : BigInt.Denotes st hSc sc)
    (hm : (cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 es.length) ⋆
      cell64 (p + 16#64) extP ⋆ array64 extP (es.map (BitVec.ofNat 64)) ⋆
      FmpqPolyEmptySlot (p + 24#64) ⋆ cell64 (p + 56#64) idealP ⋆
      cell64 (p + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
      cell64 (p + 72#64) (BitVec.ofNat 64 idealCap) ⋆
      cell64 (p + 80#64) (if iv then 1#64 else 0#64) ⋆ cell64 (p + 88#64) hSc ⋆
      FmpzMpolyArrayAt st' idealP ideal ⋆
      region (idealP + BitVec.ofNat 64 (40 * ideal.length)) (40 * (idealCap - ideal.length)) ⋆
      FR) m) :
    (CaFieldFullAt st' p (.mpoly es ideal iv sc vp) ⋆ FR) m := by
  have hsp : ((cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 es.length) ⋆
      cell64 (p + 16#64) extP ⋆ array64 extP (es.map (BitVec.ofNat 64)) ⋆
      FmpqPolyEmptySlot (p + 24#64) ⋆ cell64 (p + 56#64) idealP ⋆
      cell64 (p + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
      cell64 (p + 72#64) (BitVec.ofNat 64 idealCap) ⋆
      cell64 (p + 80#64) (if iv then 1#64 else 0#64) ⋆ cell64 (p + 88#64) hSc ⋆
      FmpzMpolyArrayAt st' idealP ideal ⋆
      region (idealP + BitVec.ofNat 64 (40 * ideal.length)) (40 * (idealCap - ideal.length))) ⋆
      FR) m := by framecalc using hm
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, rfl, hd,
    ⟨extP, idealP, hSc, idealCap, hIdLe, hIdCapLt, BigInt.Denotes.mono hExt hScD, ha⟩, hb⟩

private theorem ca_reduce_mpoly_tail_to_region112 {xPtr : BitVec 64} {FR : Mem 64 → Prop}
    {m : Mem 64}
    (hm : (region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆
      region (xPtr + 104#64) 40 ⋆ FR) m) :
    (region (xPtr + 32#64) 112 ⋆ FR) m := by
  have hR72 := sep_mono (P := region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40)
    (P' := region (xPtr + 32#64) 72)
    (fun _ h => region_merge (a := xPtr + 32#64) (n1 := 32) (n2 := 40) (by omega)
      (by rw
        [show xPtr + 32#64 + BitVec.ofNat 64 32 = xPtr + 64#64 by rw [BitVec.add_assoc]; rfl]; exact
          h))
    (by framecalc using hm : ((region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40) ⋆ _) m)
  have hR112 := sep_mono (P := region (xPtr + 32#64) 72 ⋆ region (xPtr + 104#64) 40)
    (P' := region (xPtr + 32#64) 112)
    (fun _ h => region_merge (a := xPtr + 32#64) (n1 := 72) (n2 := 40) (by omega)
      (by rw
        [show xPtr + 32#64 + BitVec.ofNat 64 72 = xPtr +
          104#64 by rw [BitVec.add_assoc]; rfl]; exact h))
    (by framecalc using hR72 : ((region (xPtr + 32#64) 72 ⋆ region (xPtr + 104#64) 40) ⋆ _) m)
  framecalc using hR112

private theorem ca_reduce_mpoly_tail_to_special2 {st : PoolState} {xPtr fiBv : BitVec 64}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 xPtr fiBv ⋆ cell64 (xPtr + 8#64) 2#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
      region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ FR) m) :
    (CaFullAt st xPtr (.special 2) ⋆ FR) m := by
  have h112 := ca_reduce_mpoly_tail_to_region112 (m := m) (by framecalc using hm)
  have h16 := sep_mono (P := BigRat.Slot (xPtr + 16#64)) (P' := region (xPtr + 16#64) 16)
    (fun _ h => bigRatSlot_to_region16 h)
    (by framecalc using h112 : (BigRat.Slot (xPtr + 16#64) ⋆ _) m)
  have h128 := sep_mono (P := region (xPtr + 16#64) 16 ⋆ region (xPtr + 32#64) 112)
    (P' := region (xPtr + 16#64) 128)
    (fun _ h => region_merge (a := xPtr + 16#64) (n1 := 16) (n2 := 112) (by omega)
      (by rw
        [show xPtr + 16#64 + BitVec.ofNat 64 16 = xPtr + 32#64 by rw [BitVec.add_assoc]; rfl]; exact
          h))
    (by framecalc using h16 : ((region (xPtr + 16#64) 16 ⋆ region (xPtr + 32#64) 112) ⋆ _) m)
  have hsp : ((cell64 xPtr fiBv ⋆ cell64 (xPtr + 8#64) 2#64 ⋆ region (xPtr + 16#64) 128) ⋆ FR) m :=
    by
    framecalc using h128
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, hEq, hd, ⟨fiBv, ha⟩, hb⟩

private theorem ca_reduce_mpoly_retire_both {L : CaCtxLayout} {ctx xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {p1 p2 : FmpzMpoly}
    {FR : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FmpzMpolyAt st (xPtr + 64#64) p1 ⋆
      FmpzMpolyAt st (xPtr + 104#64) p2 ⋆ FR) m) :
    ∃ ar', ar'.Wf ∧ ArenaState.Extends ar ar' ∧
      (CaCtxFullAt L ctx st ar' cs ⋆ region (xPtr + 64#64) 40 ⋆
        region (xPtr + 104#64) 40 ⋆ FR) m := by
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
  obtain ⟨ar1, har1, hE1, hm1⟩ := fmpzMpolyAt_retire_to_region40 har
    (by framecalc using hSp : (FlintArenaAt L.arenaPtr ar ⋆ FmpzMpolyAt st (xPtr + 64#64) p1 ⋆ _) m)
  obtain ⟨ar2, har2, hE2, hm2⟩ := fmpzMpolyAt_retire_to_region40 har1
    (by framecalc using hm1 :
      (FlintArenaAt L.arenaPtr ar1 ⋆ FmpzMpolyAt st (xPtr + 104#64) p2 ⋆ _) m)
  exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, by
    have h := hRe ar2 (region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ FR) m
      (by framecalc using hm2)
    framecalc using h⟩

private theorem fmpzMpolyAt_load_coeff0 {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {t0 : MpolyTerm} {FR : Mem 64 → Prop} {m : Mem 64} (hTs : P.terms = [t0])
    (hm : (FmpzMpolyAt st p P ⋆ FR) m) :
    ∃ cP h0, BigInt.Denotes st h0 t0.coeff ∧
      loadVal m i64 p = some cP ∧ loadVal m i64 cP = some h0 := by
  obtain ⟨mN, _, hEqN, hdN, ⟨cP, _, hs, _, _, _, _, hHs, _, _, hDen, hC⟩, _⟩ := sep_iff.mp hm
  rcases hs with _ | ⟨h0, _ | _⟩ <;> simp [hTs] at hHs
  rw [hTs] at hDen
  refine ⟨cP, h0, hDen.1, ?_, ?_⟩
  · rw [← hEqN]
    exact loadVal_of_memSub (memSub_union_left hdN) (loadVal_cell64 (by framecalc using hC))
  · rw [← hEqN]; simp only [List.cons_append, List.nil_append, array64] at hC
    exact loadVal_of_memSub (memSub_union_left hdN) (loadVal_cell64 (by framecalc using hC))

private theorem ca_reduce_mpoly_const_eval_rat {cs : CaCtxState} {fi : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {num den num1 den1 : FmpzMpoly} {Xc : FmpzMpolyQ} {tN tD : MpolyTerm} {env : Nat → CComplex}
    (hfiEq : cs.fields[fi]? = some (.mpoly es ideal iv sc vp))
    (hEnvEq : env = ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs.exts).env)
    (hN1E : evalMpolyC num1 env = evalMpolyC num env)
    (hD1E : evalMpolyC den1 env = evalMpolyC den env)
    (hCDiv : ∀ e, evalMpolyC den1 e ≠ (0, 0) → evalMpolyC Xc.den e ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC Xc.num e) (evalMpolyC Xc.den e) =
      caComplexDiv (evalMpolyC num1 e) (evalMpolyC den1 e))
    (hCPole : ∀ e, evalMpolyC num1 e ≠ (0, 0) → evalMpolyC den1 e = (0, 0) →
      evalMpolyC Xc.num e ≠ (0, 0) ∧ evalMpolyC Xc.den e = (0, 0))
    (hNts : Xc.num.terms = [tN]) (hDts : Xc.den.terms = [tD])
    (hCanN : mpolyIsCanonical Xc.num) (hCanD : mpolyIsCanonical Xc.den)
    (hNvEq : Xc.num.nvars = es.length) (hDvEq : Xc.den.nvars = es.length)
    (hNExp0 : ∀ k (hk : k < es.length), (Xc.num.terms[0]'(by simp [hNts])).exp[k]'(by
      have :=
        (hCanN.1 tN (by rw [hNts]; exact List.mem_cons_self)).2; simp [hNts, this, hNvEq, hk]) = 0)
    (hDExp0 : ∀ k (hk : k < es.length), (Xc.den.terms[0]'(by simp [hDts])).exp[k]'(by
      have :=
        (hCanD.1 tD (by rw [hDts]; exact List.mem_cons_self)).2; simp [hDts, this, hDvEq, hk]) = 0)
    (hTDNe0 : tD.coeff ≠ 0) :
    (∀ z : CComplex, caDen cs.toRef (.mpolyQ fi num den) = some z →
      caDen cs.toRef (.rat (Rat.divInt tN.coeff tD.coeff)) = some z) ∧
    (CaIsPole cs (.mpolyQ fi num den) → CaIsPole cs (.rat (Rat.divInt tN.coeff tD.coeff))) := by
  have hEvN : evalMpolyC Xc.num env = (CReal.ofRat (tN.coeff : Rat), 0) :=
    fmpzMpolyAt_one_const_eval (by simp [hNts]) (by simp [hNts])
      (by have := (hCanN.1 tN (by rw [hNts]; exact List.mem_cons_self)).2; simp [hNts, this])
      (fun k hk => by rw [hNvEq] at hk; exact hNExp0 k hk)
  have hEvD : evalMpolyC Xc.den env = (CReal.ofRat (tD.coeff : Rat), 0) :=
    fmpzMpolyAt_one_const_eval (by simp [hDts]) (by simp [hDts])
      (by have := (hCanD.1 tD (by rw [hDts]; exact List.mem_cons_self)).2; simp [hDts, this])
      (fun k hk => by rw [hDvEq] at hk; exact hDExp0 k hk)
  have hEvDNe : evalMpolyC Xc.den env ≠ (0, 0) := by
    rw [hEvD]; intro heq
    have h1 : CReal.ofRat (tD.coeff : Rat) = CReal.ofRat 0 := by
      rw [CReal.ofRat_zero]; exact congrArg Prod.fst heq
    have h2 : (tD.coeff : Rat) = 0 := CReal.ofRat_inj.mp h1
    exact hTDNe0 (by have := congrArg Rat.num h2; simpa using this)
  refine ⟨fun z hz => ?_, fun ⟨f', hf', hNumNe, hDen0⟩ => ?_⟩
  · unfold caDen CaCtxState.toRef at hz
    simp only [List.getElem?_map, hfiEq, Option.map_some] at hz
    by_cases hd0 : evalMpolyC den env = (0, 0)
    · rw [hEnvEq] at hd0; simp only [hd0, ↓reduceIte] at hz; cases hz
    · rw [← hEnvEq] at hz; simp only [hd0, ↓reduceIte] at hz
      have hd1 : evalMpolyC den1 env ≠ (0, 0) := by rwa [hD1E]
      obtain ⟨_, hEqDiv⟩ := hCDiv env hd1
      rw [hEvN, hEvD, hN1E, hD1E] at hEqDiv
      rw [caComplexDiv_ofRat_int tN.coeff tD.coeff hTDNe0] at hEqDiv
      have hzEq := (Option.some.inj hz).symm.trans hEqDiv.symm
      subst hzEq; rfl
  · have hfeq := Option.some.inj (hf'.symm.trans hfiEq); subst hfeq
    rw [← hEnvEq] at hNumNe hDen0
    exact absurd (hCPole env (by rwa [hN1E]) (by rwa [hD1E])).2 hEvDNe

private theorem fmpzMpolyAt_info {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {FR : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ FR) m) :
    mpolyExpsU32 P.terms ∧ P.terms.length < 2 ^ 56 ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) := by
  obtain ⟨mN, _, hEqN, hdN, ⟨_, _, hs, _, _, _, hU, hHL, hAL, _, _, hC⟩, _⟩ := sep_iff.mp hm
  refine ⟨hU, by omega, ?_⟩
  rw [← hEqN]
  exact loadVal_of_memSub (memSub_union_left hdN) (loadVal_cell64 (by framecalc using hC))

private theorem ca_reduce_mpoly_store_zero_rat {st : PoolState} {xPtr fiBv : BitVec 64}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 xPtr fiBv ⋆ cell64 (xPtr + 8#64) 0#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
      region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ FR) m) :
    storeOk m i64 xPtr ∧
      storeOk (storeMem m i64 xPtr 0#64) i64 (xPtr + 16#64) ∧
      storeOk (storeMem (storeMem m i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64) i64 (xPtr + 24#64) ∧
      (CaFullAt st xPtr (.rat 0) ⋆ FR)
        (storeMem (storeMem (storeMem m i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64) i64
          (xPtr + 24#64) 3#64) := by
  obtain ⟨mQ, mRest, hEqQ, hdQ, ⟨wn, wd, hQCells⟩, hRest⟩ := sep_iff.mp
    (by framecalc using hm : (BigRat.Slot (xPtr + 16#64) ⋆ _) m)
  have hmq := sep_iff.mpr ⟨mQ, mRest, hEqQ, hdQ, hQCells, hRest⟩
  obtain ⟨ok0, hS1⟩ :=
    store_cell64 (m := m) 0#64 (by framecalc using hmq : (cell64 xPtr fiBv ⋆ _) m)
  obtain ⟨ok1, hS2⟩ := store_cell64 (m := storeMem m i64 xPtr 0#64) 1#64
    (by framecalc using hS1 : (cell64 (xPtr + 16#64) wn ⋆ _) _)
  obtain ⟨ok2, hS3⟩ :=
    store_cell64 (m := storeMem (storeMem m i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64) 3#64
    (by framecalc using hS2 : (cell64 (xPtr + 24#64) wd ⋆ _) _)
  refine ⟨ok0, ok1, ok2, ?_⟩
  have hRat0 : (BigRat.AtRat st (xPtr + 16#64) 0 ⋆
      (cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆ region (xPtr + 32#64) 32 ⋆
       region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ FR))
      (storeMem (storeMem (storeMem m i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64) i64
        (xPtr + 24#64) 3#64) := by
    have hsp : ((cell64 (xPtr + 16#64) 1#64 ⋆ cell64 (xPtr + 16#64 + 8#64) 3#64) ⋆
        (cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆ region (xPtr + 32#64) 32 ⋆
         region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ FR))
        (storeMem (storeMem (storeMem m i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64) i64
          (xPtr + 24#64) 3#64) := by
      framecalc using hS3
    obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
    exact sep_iff.mpr
      ⟨ma, mb, hEq, hd, ⟨1#64, 3#64, ha, BigInt.Denotes.zero st, BigInt.Denotes.one st⟩, hb⟩
  have hR112 := ca_reduce_mpoly_tail_to_region112
    (m :=
      storeMem (storeMem (storeMem m i64 xPtr 0#64) i64 (xPtr + 16#64) 1#64) i64
        (xPtr + 24#64) 3#64)
    (by framecalc using hRat0)
  dsimp only [CaFullAt]; framecalc using hR112

private theorem ca_reduce_mpoly_raw_q {st1 : PoolState} {xPtr : BitVec 64}
    {num1 den1 : FmpzMpoly} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hNv : num1.nvars = den1.nvars) (hD1Ne : den1.terms ≠ [])
    (hm1 : (FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ FmpzMpolyAt st1 (xPtr + 104#64) den1 ⋆ F) m1) :
    (FmpzMpolyQRawAt st1 (xPtr + 64#64) ⟨num1, den1⟩ ⋆ F) m1 := by
  have hsp :
    ((FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ FmpzMpolyAt st1 (xPtr + 104#64) den1) ⋆ F) m1 :=
    by framecalc using hm1
  obtain ⟨ma, mb, rfl, hd, ha, hb⟩ := sep_iff.mp hsp
  refine sep_iff.mpr ⟨ma, mb, rfl, hd, ⟨hNv, hD1Ne, ?_⟩, hb⟩
  rw [show xPtr + 64#64 + 40#64 = xPtr + 104#64 by rw [BitVec.add_assoc]; rfl]; exact ha

private theorem ca_reduce_mpoly_zero_den_pole {cs : CaCtxState} {fi : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {num den num1 den1 : FmpzMpoly} {Xc : FmpzMpolyQ} {env : Nat → CComplex}
    (hfiEq : cs.fields[fi]? = some (.mpoly es ideal iv sc vp))
    (hEnvEq : env = (CaFieldEntry.mpoly es ideal iv sc vp |>.toRef cs.exts).env)
    (hN1E : evalMpolyC num1 env = evalMpolyC num env)
    (hD1E : evalMpolyC den1 env = evalMpolyC den env)
    (hN0Eval : evalMpolyC Xc.num env = (0, 0))
    (hCDiv : ∀ e, evalMpolyC den1 e ≠ (0, 0) →
      evalMpolyC Xc.den e ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC Xc.num e) (evalMpolyC Xc.den e) =
        caComplexDiv (evalMpolyC num1 e) (evalMpolyC den1 e))
    (hCPole : ∀ e, evalMpolyC num1 e ≠ (0, 0) → evalMpolyC den1 e = (0, 0) →
      evalMpolyC Xc.num e ≠ (0, 0) ∧ evalMpolyC Xc.den e = (0, 0)) :
    (∀ z, caDen cs.toRef (.mpolyQ fi num den) = some z → caDen cs.toRef (.rat 0) = some z) ∧
    (CaIsPole cs (.mpolyQ fi num den) → CaIsPole cs (.rat 0)) := by
  refine ⟨fun z hz => ?_, fun ⟨f', hf', hNumNe, hDen0⟩ => ?_⟩
  · unfold caDen CaCtxState.toRef at hz
    simp only [List.getElem?_map, hfiEq, Option.map_some] at hz
    by_cases hd0 : evalMpolyC den env = (0, 0)
    · rw [hEnvEq] at hd0; simp only [hd0, ↓reduceIte] at hz; cases hz
    · rw [← hEnvEq] at hz; simp only [hd0, ↓reduceIte] at hz
      have hd1 : evalMpolyC den1 env ≠ (0, 0) := by rwa [hD1E]
      obtain ⟨_, hEqDiv⟩ := hCDiv env hd1
      rw [hN0Eval, hN1E, hD1E] at hEqDiv
      have hz0 : caComplexDiv (0, 0) (evalMpolyC Xc.den env) = (0, 0) := by
        unfold caComplexDiv CComplex.cMul
        ext <;> simp [CReal.zero_mul, CReal.sub_zero, CReal.add_zero]
      rw [hz0] at hEqDiv
      have hzEq : z = (0, 0) := (Option.some.inj hz).symm.trans hEqDiv.symm
      subst hzEq; exact congrArg some (by simp [CReal.ofRat_zero])
  · have hfeq := Option.some.inj (hf'.symm.trans hfiEq); subst hfeq
    rw [← hEnvEq] at hNumNe hDen0
    exact absurd hN0Eval (hCPole env (by rwa [hN1E]) (by rwa [hD1E])).1

private theorem ca_reduce_mpoly_keep_den_pole {cs : CaCtxState} {fi : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {num den num1 den1 : FmpzMpoly} {Xc : FmpzMpolyQ} {env : Nat → CComplex}
    (hfiEq : cs.fields[fi]? = some (.mpoly es ideal iv sc vp))
    (hEnvEq : env = (CaFieldEntry.mpoly es ideal iv sc vp |>.toRef cs.exts).env)
    (hN1E : evalMpolyC num1 env = evalMpolyC num env)
    (hD1E : evalMpolyC den1 env = evalMpolyC den env)
    (hCDiv : ∀ e, evalMpolyC den1 e ≠ (0, 0) →
      evalMpolyC Xc.den e ≠ (0, 0) ∧
      caComplexDiv (evalMpolyC Xc.num e) (evalMpolyC Xc.den e) =
        caComplexDiv (evalMpolyC num1 e) (evalMpolyC den1 e))
    (hCPole : ∀ e, evalMpolyC num1 e ≠ (0, 0) → evalMpolyC den1 e = (0, 0) →
      evalMpolyC Xc.num e ≠ (0, 0) ∧ evalMpolyC Xc.den e = (0, 0)) :
    (∀ z, caDen cs.toRef (.mpolyQ fi num den) = some z →
      caDen cs.toRef (.mpolyQ fi Xc.num Xc.den) = some z) ∧
    (CaIsPole cs (.mpolyQ fi num den) → CaIsPole cs (.mpolyQ fi Xc.num Xc.den)) := by
  refine ⟨fun z hz => ?_, fun ⟨f', hf', hNumNe, hDen0⟩ => ?_⟩
  · unfold caDen CaCtxState.toRef at hz ⊢
    simp only [List.getElem?_map, hfiEq, Option.map_some] at hz ⊢
    by_cases hd0 : evalMpolyC den env = (0, 0)
    · rw [hEnvEq] at hd0; simp only [hd0, ↓reduceIte] at hz; cases hz
    · rw [← hEnvEq] at hz ⊢; simp only [hd0, ↓reduceIte] at hz
      have hd1 : evalMpolyC den1 env ≠ (0, 0) := by rwa [hD1E]
      obtain ⟨hcdNe, hEqDiv⟩ := hCDiv env hd1
      simp only [hcdNe, ↓reduceIte]; rw [hEqDiv, hN1E, hD1E]; exact hz
  · have hfeq := Option.some.inj (hf'.symm.trans hfiEq); subst hfeq
    rw [← hEnvEq] at hNumNe hDen0
    obtain ⟨hc1, hc2⟩ := hCPole env (by rwa [hN1E]) (by rwa [hD1E])
    exact ⟨.mpoly es ideal iv sc vp, hfiEq, by rw [← hEnvEq]; exact hc1,
      by rw [← hEnvEq]; exact hc2⟩

private theorem ca_reduce_mpoly_br_norm_ok {L : CaCtxLayout} {ctx xPtr : BitVec 64}
    {st2 st3 : PoolState} {ar4 : ArenaState} {cs : CaCtxState}
    {a b : Int} (hb : b ≠ 0) {FP2 : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hExt3 : st2.Extends st3)
    (hMonoP2 : ∀ s1 s2 ml, s1.Extends s2 → FP2 s1 ml → FP2 s2 ml)
    (hReP2 : ∀ st' F' ml, (BiPool.At L.poolPtr st' ⋆ FP2 st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' ar4 cs ⋆ F') ml)
    (hm4 : (BiPool.At L.poolPtr st3 ⋆ BigRat.At st3 (xPtr + 16#64) (BigRat.mkNorm a b hb) ⋆
      FP2 st2 ⋆ cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
      region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆
      region (xPtr + 104#64) 40 ⋆ R) m4) :
    (CaCtxFullAt L ctx st3 ar4 cs ⋆ CaFullAt st3 xPtr (.rat (Rat.divInt a b)) ⋆ R) m4 := by
  have hF3 := sep_mono (P := FP2 st2) (P' := FP2 st3)
    (fun _ h => hMonoP2 st2 st3 _ hExt3 h) (by framecalc using hm4 : (FP2 st2 ⋆ _) m4)
  have hm4C := hReP2 st3 (BigRat.At st3 (xPtr + 16#64) (BigRat.mkNorm a b hb) ⋆
    cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆ region (xPtr + 32#64) 32 ⋆
    region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ R) m4 (by framecalc using hF3)
  have hAtR := sep_mono (P := BigRat.At st3 (xPtr + 16#64) (BigRat.mkNorm a b hb))
    (P' := BigRat.AtRat st3 (xPtr + 16#64) (Rat.divInt a b))
    (fun _ h => bigRatAt_mkNorm_to_atRat hb h)
    (by framecalc using hm4C : (BigRat.At st3 (xPtr + 16#64) _ ⋆ _) m4)
  have hR112 := ca_reduce_mpoly_tail_to_region112 (m := m4) (by framecalc using hAtR)
  dsimp only [CaFullAt]; framecalc using hR112

private theorem ca_reduce_mpoly_br_norm_fail {L : CaCtxLayout} {ctx xPtr : BitVec 64}
    {st2 st3 : PoolState} {ar4 : ArenaState} {cs : CaCtxState}
    {FP2 : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hExt3 : st2.Extends st3)
    (hMonoP2 : ∀ s1 s2 ml, s1.Extends s2 → FP2 s1 ml → FP2 s2 ml)
    (hReP2 : ∀ st' F' ml, (BiPool.At L.poolPtr st' ⋆ FP2 st' ⋆ F') ml →
      (CaCtxFullAt L ctx st' ar4 cs ⋆ F') ml)
    (hm4 : (BiPool.At L.poolPtr st3 ⋆ BigRat.Slot (xPtr + 16#64) ⋆
      FP2 st2 ⋆ cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
      region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆
      region (xPtr + 104#64) 40 ⋆ R) m4) :
    (CaCtxFullAt L ctx st3 ar4 cs ⋆ CaFullSlot xPtr ⋆ R) m4 := by
  have hF3 := sep_mono (P := FP2 st2) (P' := FP2 st3)
    (fun _ h => hMonoP2 st2 st3 _ hExt3 h) (by framecalc using hm4 : (FP2 st2 ⋆ _) m4)
  have hm4C := hReP2 st3 (BigRat.Slot (xPtr + 16#64) ⋆ cell64 xPtr 0#64 ⋆
    cell64 (xPtr + 8#64) 0#64 ⋆ region (xPtr + 32#64) 32 ⋆
    region (xPtr + 64#64) 40 ⋆ region (xPtr + 104#64) 40 ⋆ R) m4 (by framecalc using hF3)
  have hSl := caFullSlot_of_parts (m := m4) (by framecalc using hm4C)
  framecalc using hSl

private theorem ca_reduce_mpoly_exp0_of_bv {P : FmpzMpoly} {k : Nat}
    (hU : mpolyExpsU32 P.terms) (hLen : 0 < P.terms.length)
    (hk : k < (P.terms[0]'hLen).exp.length)
    (hEq : BitVec.ofNat 32 ((P.terms[0]'hLen).exp[k]'hk) = 0#32) :
    (P.terms[0]'hLen).exp[k]'hk = 0 := by
  have hb := hU (P.terms[0]'hLen) (List.getElem_mem hLen) ((P.terms[0]'hLen).exp[k]'hk)
    (List.getElem_mem hk)
  have h1 := congrArg BitVec.toNat hEq
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at h1

private theorem ca_reduce_mpoly_divrem_fail_den {L : CaCtxLayout}
    {ctx xPtr extP idealP hSc : BitVec 64} {st st1 st2 : PoolState} {ar2 : ArenaState}
    {cs : CaCtxState} {fi idealCap : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {num1 : FmpzMpoly} {FPF : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hfiLt : fi < cs.fields.length)
    (hfiElem : cs.fields[fi]'hfiLt = .mpoly es ideal iv sc vp)
    (hExt : st.Extends st2) (har2 : ar2.Wf)
    (hIdLe : ideal.length ≤ idealCap) (hIdCapLt : idealCap < 2 ^ 30)
      (hScD : BigInt.Denotes st hSc sc)
    (hMonoPF : ∀ s1 s2 ml, s1.Extends s2 → FPF s1 ml → FPF s2 ml)
    (hRePF : ∀ st' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆
      cell64 ctx L.polyPtr ⋆
      CaFieldFullAt st' (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (cs.fields[fi]'hfiLt) ⋆
      FPF st' ⋆ R') m' → (CaCtxFullAt L ctx st' ar' cs ⋆ R') m')
    (hm2 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st2 ar2 ⋆ cell64 ctx L.polyPtr ⋆
      FmpzMpolySlot (xPtr + 104#64) ⋆ FmpzMpolyArrayAt st2 idealP ideal ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) 2#64 ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) (BitVec.ofNat 64 es.length) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) extP ⋆
      FmpqPolyEmptySlot (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 56#64) idealP ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 72#64) (BitVec.ofNat 64 idealCap) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) (if iv then 1#64 else 0#64) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 88#64) hSc ⋆
      array64 extP (es.map (BitVec.ofNat 64)) ⋆
      region (idealP + BitVec.ofNat 64 (40 * ideal.length)) (40 * (idealCap - ideal.length)) ⋆
      FPF st ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
      BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
      FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ R) m2) :
    ∃ ar3, ar3.Wf ∧ ar2.Extends ar3 ∧ (CaCtxFullAt L ctx st2 ar3 cs ⋆ CaFullSlot xPtr ⋆ R) m2 := by
  have hF2 := sep_mono (P := FPF st) (P' := FPF st2)
    (fun _ h => hMonoPF st st2 _ hExt h) (by framecalc using hm2 : (FPF st ⋆ _) m2)
  have hFld2 := ca_reduce_mpoly_repack_field (vp := vp) (m := m2) hExt hIdLe hIdCapLt hScD
    (by framecalc using hF2)
  have hm2C := hRePF st2 ar2 (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
    BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
    FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ FmpzMpolySlot (xPtr + 104#64) ⋆ R) m2
    (by rw [hfiElem]; framecalc using hFld2)
  obtain ⟨FA2, hSp2, hRe2⟩ := caCtxFullAt_split_arena
    (by framecalc using hm2C : (CaCtxFullAt L ctx st2 ar2 cs ⋆ _) m2)
  obtain ⟨ar3, har3, hE23, hm2r⟩ := fmpzMpolyAt_retire_to_region40 har2
    (by framecalc using hSp2 : (FlintArenaAt L.arenaPtr ar2 ⋆
      FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ _) m2)
  have hm2C' := hRe2 ar3 (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
    BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
    region (xPtr + 64#64) 40 ⋆ FmpzMpolySlot (xPtr + 104#64) ⋆ R) m2 (by framecalc using hm2r)
  have hSl := caFullSlot_of_reg_mpoly_slot (m := m2) (by framecalc using hm2C')
  exact ⟨ar3, har3, hE23, by framecalc using hSl⟩

private theorem ca_reduce_mpoly_divrem_fail_num {L : CaCtxLayout}
    {ctx xPtr extP idealP hSc : BitVec 64} {st st1 : PoolState} {ar1 : ArenaState}
    {cs : CaCtxState} {fi idealCap : Nat}
    {es : List Nat} {ideal : List FmpzMpoly} {iv : Bool} {sc : Int} {vp : FmpzPoly}
    {den : FmpzMpoly} {FPF : PoolState → Mem 64 → Prop} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hfiLt : fi < cs.fields.length)
    (hfiElem : cs.fields[fi]'hfiLt = .mpoly es ideal iv sc vp)
    (hExt : st.Extends st1) (har1 : ar1.Wf)
    (hIdLe : ideal.length ≤ idealCap) (hIdCapLt : idealCap < 2 ^ 30)
      (hScD : BigInt.Denotes st hSc sc)
    (hMonoPF : ∀ s1 s2 ml, s1.Extends s2 → FPF s1 ml → FPF s2 ml)
    (hRePF : ∀ st' ar' R' m', (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st' ar' ⋆
      cell64 ctx L.polyPtr ⋆
      CaFieldFullAt st' (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) (cs.fields[fi]'hfiLt) ⋆
      FPF st' ⋆ R') m' → (CaCtxFullAt L ctx st' ar' cs ⋆ R') m')
    (hm1 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st1 ar1 ⋆ cell64 ctx L.polyPtr ⋆
      FmpzMpolySlot (xPtr + 64#64) ⋆ FmpzMpolyArrayAt st1 idealP ideal ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi)) 2#64 ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) (BitVec.ofNat 64 es.length) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) extP ⋆
      FmpqPolyEmptySlot (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 24#64) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 56#64) idealP ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 64#64) (BitVec.ofNat 64 ideal.length) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 72#64) (BitVec.ofNat 64 idealCap) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 80#64) (if iv then 1#64 else 0#64) ⋆
      cell64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 88#64) hSc ⋆
      array64 extP (es.map (BitVec.ofNat 64)) ⋆
      region (idealP + BitVec.ofNat 64 (40 * ideal.length)) (40 * (idealCap - ideal.length)) ⋆
      FPF st ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
      BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
      FmpzMpolyAt st (xPtr + 104#64) den ⋆ R) m1) :
    ∃ ar2, ar2.Wf ∧ ar1.Extends ar2 ∧ (CaCtxFullAt L ctx st1 ar2 cs ⋆ CaFullSlot xPtr ⋆ R) m1 := by
  have hF1 := sep_mono (P := FPF st) (P' := FPF st1)
    (fun _ h => hMonoPF st st1 _ hExt h) (by framecalc using hm1 : (FPF st ⋆ _) m1)
  have hFld1 := ca_reduce_mpoly_repack_field (vp := vp) (m := m1) hExt hIdLe hIdCapLt hScD
    (by framecalc using hF1)
  have hm1C := hRePF st1 ar1 (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
    BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
    FmpzMpolySlot (xPtr + 64#64) ⋆ FmpzMpolyAt st (xPtr + 104#64) den ⋆ R) m1
    (by rw [hfiElem]; framecalc using hFld1)
  obtain ⟨FA1, hSp1, hRe1⟩ := caCtxFullAt_split_arena
    (by framecalc using hm1C : (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m1)
  obtain ⟨ar2, har2, hE12, hm1r⟩ := fmpzMpolyAt_retire_to_region40 har1
    (by framecalc using hSp1 : (FlintArenaAt L.arenaPtr ar1 ⋆
      FmpzMpolyAt st (xPtr + 104#64) den ⋆ _) m1)
  have hm1C' := hRe1 ar2 (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
    BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
    FmpzMpolySlot (xPtr + 64#64) ⋆ region (xPtr + 104#64) 40 ⋆ R) m1 (by framecalc using hm1r)
  have hSl := caFullSlot_of_mpoly_slot_reg (m := m1) (by framecalc using hm1C')
  exact ⟨ar2, har2, hE12, by framecalc using hSl⟩

private theorem ca_reduce_mpoly_const_setup {st2 : PoolState} {xPtr : BitVec 64}
    {Xc : FmpzMpolyQ} {es : List Nat} {F : Mem 64 → Prop} {m2 : Mem 64}
    (hNLenLt : Xc.num.terms.length < 2 ^ 56) (hDLenLt : Xc.den.terms.length < 2 ^ 56)
    (hEsLt24 : es.length < 2 ^ 24) (hCNv : Xc.num.nvars = es.length)
    (hCDv : Xc.den.nvars = es.length)
    (hN1 : BitVec.ofNat 64 Xc.num.terms.length = 1#64)
    (hD1 : BitVec.ofNat 64 Xc.den.terms.length = 1#64)
    (hm2u :
      (FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆ FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆ F) m2) :
    Xc.num.terms.length = 1 ∧ Xc.den.terms.length = 1 ∧
    (BitVec.ofNat 64 Xc.num.nvars).toNat = es.length ∧
    loadVal m2 i64 (xPtr + 96#64) = some (BitVec.ofNat 64 Xc.num.nvars) ∧
    mpolyIsCanonical Xc.num ∧ mpolyIsCanonical Xc.den ∧
    mpolyExpsU32 Xc.num.terms ∧ mpolyExpsU32 Xc.den.terms ∧
    (∃ h : 0 < Xc.num.terms.length, (Xc.num.terms[0]'h).exp.length = es.length) ∧
    (∃ h : 0 < Xc.den.terms.length, (Xc.den.terms[0]'h).exp.length = es.length) := by
  have hNLen1 : Xc.num.terms.length = 1 := by
    have h1 := congrArg BitVec.toNat hN1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  have hDLen1 : Xc.den.terms.length = 1 := by
    have h1 := congrArg BitVec.toNat hD1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  have hNvNat : (BitVec.ofNat 64 Xc.num.nvars).toNat = es.length := by
    rw [hCNv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨mN, _, hEqN, hdN, ⟨_, _, _, _, _, hCanN, hUN, _, _, _, _, hCN⟩, _⟩ :=
    sep_iff.mp (by framecalc using hm2u : (FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆ _) m2)
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hCanD, hUD, _, _, _, _, _⟩, _⟩ :=
    sep_iff.mp (by framecalc using hm2u : (FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆ _) m2)
  have hldNv : loadVal m2 i64 (xPtr + 96#64) = some (BitVec.ofNat 64 Xc.num.nvars) := by
    rw [← hEqN, show xPtr + 96#64 = xPtr + 64#64 + 32#64 by rw [BitVec.add_assoc]; rfl]
    exact loadVal_of_memSub (memSub_union_left hdN) (loadVal_cell64 (by framecalc using hCN))
  refine ⟨hNLen1, hDLen1, hNvNat, hldNv, hCanN, hCanD, hUN, hUD,
    ⟨by omega, by
      have := (hCanN.1 (Xc.num.terms[0]'(by omega)) (List.getElem_mem (by omega))).2; omega⟩,
    ⟨by omega, by
      have := (hCanD.1 (Xc.den.terms[0]'(by omega)) (List.getElem_mem (by omega))).2; omega⟩⟩

private theorem ca_reduce_in_field_wp_mpoly (Γ : Env)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hDivIdeal : Γ.Has "fmpz_mpoly_divrem_ideal_monic" CaDeps.fmpzMpolyDivremIdealSpec)
    (hMqCanon : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec)
    {L : CaCtxLayout} {ctx xPtr : BitVec 64} {st : PoolState} {ar : ArenaState}
    {cs : CaCtxState} {fi : Nat} {num den : FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hxWf : CaElemReduceWf cs (.mpolyQ fi num den))
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullReduceAt st xPtr (.mpolyQ fi num den) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (x' : CaElemRef) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' → (rc = 1#64 → CaElemWf cs x' →
        (caFieldScale cs (caElemFieldIdx (.mpolyQ fi num den)) = 1 →
          caFieldScale cs (caElemFieldIdx x') = 1) →
        (∀ z : CComplex, caDen cs.toRef (.mpolyQ fi num den) = some z →
          caDen cs.toRef x' = some z) →
        (CaIsPole cs (.mpolyQ fi num den) → CaIsPole cs x') →
        (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullAt st' xPtr x' ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs ⋆ CaFullSlot xPtr ⋆ R) m' → Q (0#64, ()) m')) :
    Func.wp Γ ca_reduce_in_field.body (ctx, xPtr, ()) m Q X := by
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  dsimp only [Func.wp, ca_reduce_in_field, ca_reduce_in_field_body]
  dsimp only [CaFullReduceAt, CaElemReduceWf] at hm hxWf
  · obtain ⟨es, ideal, iv, sc, vp, hfiEq, hNumNv, hDenNv, hNumCan, hDenCan, hDenNe, hNumU, hDenU⟩ :=
      hxWf
    have hfiLt : fi < cs.fields.length := by
      cases h : decide (fi < cs.fields.length)
      · rw [List.getElem?_eq_none (by simp at h; omega)] at hfiEq; cases hfiEq
      · simpa using h
    have hfiElem : cs.fields[fi]'hfiLt = .mpoly es ideal iv sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfiEq)
    have hfw := hctxWf.2.2.2.2.2.2.1 _ (List.getElem_mem hfiLt)
    rw [hfiElem] at hfw
    obtain ⟨hFValid, hEsBnd, hEsLt24, hIdealWf, _, _, _, _⟩ := hfw
    have hFiLt24 : fi < 2 ^ 24 := by
      have := hctxWf.2.2.1; have := hctxWf.1.2.2.2.2.2.2.1; omega
    have hFpAddr : L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 =
        L.fieldsPtr + BitVec.ofNat 64 (96 * fi) := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
    have hldSp : loadVal m i64 (xPtr + 8#64) = some 0#64 := loadVal_cell64 (by framecalc using hm)
    have hldFi : loadVal m i64 xPtr = some (BitVec.ofNat 64 fi) :=
      loadVal_cell64 (by framecalc using hm)
    have hldFields := caCtxFullAt_load_fields (m := m) (by framecalc using hm)
    have hldPoly := caCtxFullAt_load_poly (m := m) (by framecalc using hm)
    have hldPool := caCtxFullAt_load_pool (m := m) (by framecalc using hm)
    have hldKind : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 2#64 := by
      have h := caCtxFullAt_load_field_kind (m := m) hfiLt (by framecalc using hm)
      rw [hfiElem] at h; simpa [hFpAddr, caFieldKindBv] using h
    wp_unfold; refine ⟨0#64, hldSp, ?_⟩
    fbranch hbad _h; · exact absurd hbad (by decide)
    refine ⟨L.fieldsPtr, hldFields, BitVec.ofNat 64 fi, hldFi, L.polyPtr, hldPoly,
      L.poolPtr, hldPool, 2#64, hldKind, ?_⟩
    fbranch hbad0 _h0; · exact absurd hbad0 (by decide)
    refine ⟨2#64, hldKind, ?_⟩
    fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
    -- Now in CA_FIELD_MPOLY! Join after `if (f->ideal_len > 0) { divrem num; divrem den; }`
    obtain ⟨env, hEnvEq⟩ : ∃ env,
      env = ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs.exts).env :=
      ⟨_, rfl⟩
    have hIdealZero : ∀ g ∈ ideal, evalMpolyC g env = (0, 0) := by
      intro g hg
      rw [hEnvEq]
      have hV := hFValid.2
      cases iv <;> (dsimp only [CaFieldEntry.toRef] at hV; exact hV g hg)
    refine wp_join_group
      (fun _ m1 => ∃ (st1 : PoolState) (ar1 : ArenaState) (num1 den1 : FmpzMpoly),
        CaPolyStep st st1 ar ar1 ∧ num1.nvars = es.length ∧ den1.nvars = es.length ∧
        evalMpolyC num1 env = evalMpolyC num env ∧ evalMpolyC den1 env = evalMpolyC den env ∧
        (CaCtxFullAt L ctx st1 ar1 cs ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆
          cell64 (xPtr + 8#64) 0#64 ⋆
         BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
         FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ FmpzMpolyAt st1 (xPtr + 104#64) den1 ⋆ R) m1)
      (fun _ _ m1 ⟨st1, ar1, num1, den1, hStep1, hN1v, hD1v, hN1E, hD1E, hm1⟩ => by
        -- Check `if (x->mq.den.length == 0ULL)`
        have hD1LenLt : den1.terms.length < 2 ^ 56 := by
          obtain ⟨mD, _, _, _, ⟨_, _, hsD, cTD, _, _, _, hHL, hAL, _, _, _⟩, _⟩ :=
            sep_iff.mp (by framecalc using hm1 : (FmpzMpolyAt st1 (xPtr + 104#64) den1 ⋆ _) m1)
          omega
        have hldD1Len : loadVal m1 i64 (xPtr + 120#64) = some (BitVec.ofNat 64 den1.terms.length) :=
          by
          obtain ⟨mD, _, hEqD, hdD, ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩, _⟩ :=
            sep_iff.mp (by framecalc using hm1 : (FmpzMpolyAt st1 (xPtr + 104#64) den1 ⋆ _) m1)
          rw [← hEqD, show xPtr + 120#64 = xPtr + 104#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
          exact loadVal_of_memSub (memSub_union_left hdD) (loadVal_cell64 (by framecalc using hC))
        wp_unfold; refine ⟨BitVec.ofNat 64 den1.terms.length, hldD1Len, ?_⟩
        fbranch hD1Z hD1Nz
        · -- den1.terms = [] -> x->special = CA_SPECIAL_UNDEFINED (3); return 1
          have hD1Nil : den1.terms = [] := List.eq_nil_of_length_eq_zero (by
            have h1 := congrArg BitVec.toNat hD1Z
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1)
          have hDenEval0 : evalMpolyC den env = (0, 0) := by
            rw [← hD1E]; unfold evalMpolyC; rw [hD1Nil]; rfl
          obtain ⟨ar3, har3, hE13, hm1C⟩ := ca_reduce_mpoly_retire_both hStep1.2.2.1
            (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs ⋆
              FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ FmpzMpolyAt st1 (xPtr + 104#64) den1 ⋆ _) m1)
          obtain ⟨okSp, hm2⟩ := store_cell64 (m := m1) 2#64
            (by framecalc using hm1C : (cell64 (xPtr + 8#64) 0#64 ⋆ _) m1)
          refine ⟨okSp, ?_⟩
          have hSpAt :=
            ca_reduce_mpoly_tail_to_special2 (st := st1) (m := storeMem m1 i64 (xPtr + 8#64) 2#64)
            (by framecalc using hm2)
          exact (hQ 1#64 st1 ar3 (.special 2) _ (Or.inr rfl)
            ⟨hStep1.1, hStep1.2.1, har3, ArenaState.Extends.trans hStep1.2.2.2 hE13⟩).1 rfl
            ⟨by omega, by omega⟩
            (fun _ => by simp [caFieldScale, caElemFieldIdx, hctxWf.2.2.2.2.1, CaFieldEntry.scale])
            (fun z hz => by
              unfold caDen CaCtxState.toRef at hz
              simp only [List.getElem?_map, hfiEq, Option.map_some] at hz
              have h0 : evalMpolyC den ((CaFieldEntry.mpoly es ideal iv sc vp).toRef cs.exts).env =
                (0, 0) := by
                rw [← hEnvEq]; exact hDenEval0
              simp only [h0, ↓reduceIte] at hz; cases hz)
            (fun _ => trivial) (by framecalc using hSpAt)
        · -- den1.terms ≠ []: call fmpz_mpoly_q_canonicalise(ctx->poly, &x->mq)
          have hD1Ne : den1.terms ≠ [] := fun h => by
            rw [h] at hD1Nz; exact hD1Nz rfl
          have hldPoly1 := caCtxFullAt_load_poly (m := m1) (by framecalc using hm1)
          obtain ⟨FP1, hSpP1, hMonoP1, hReP1⟩ := caCtxFullAt_split_poly
            (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs ⋆ _) m1)
          refine ⟨L.polyPtr, hldPoly1, ?_⟩
          refine wp_call_spec hMqCanon ?_; dsimp only [vals, Arg.val]
          have hRaw := ca_reduce_mpoly_raw_q (num1 := num1) (m1 := m1) (by omega) hD1Ne
            (by framecalc using hSpP1)
          refine ⟨L.poolPtr, L.arenaPtr, st1, ar1, ⟨num1, den1⟩,
            FP1 st1 ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
            BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆ R,
            hStep1.1, hStep1.2.2.1, by framecalc using hRaw,
            fun rcC st2 ar2 Xc m2 _ hStep2 =>
              ⟨fun _ hCNv hCDv hCDiv hCPole hm2 => ?_, fun _ hm2 => ?_⟩⟩
          · -- fmpz_mpoly_q_canonicalise succeeded!
            have hStep12 : CaPolyStep st st2 ar ar2 :=
              ⟨hStep2.1, PoolState.Extends.trans hStep1.2.1 hStep2.2.1,
               hStep2.2.2.1, ArenaState.Extends.trans hStep1.2.2.2 hStep2.2.2.2⟩
            have hF2 := sep_mono (P := FP1 st1) (P' := FP1 st2)
              (fun _ h => hMonoP1 st1 st2 _ hStep2.2.1 h)
                (by framecalc using hm2 : (FP1 st1 ⋆ _) m2)
            have hm2C := hReP1 st2 ar2 (FmpzMpolyQAt st2 (xPtr + 64#64) Xc ⋆
              cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
              BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆ R) m2 (by framecalc using hF2)
            obtain ⟨mMQ, mR2, hEq2, hd2, ⟨hXcCan, hMQAt⟩, hR2⟩ := sep_iff.mp
              (by framecalc using hm2C : (FmpzMpolyQAt st2 (xPtr + 64#64) Xc ⋆ _) m2)
            have hm2u : (CaCtxFullAt L ctx st2 ar2 cs ⋆ cell64 xPtr (BitVec.ofNat 64 fi) ⋆
                cell64 (xPtr + 8#64) 0#64 ⋆ BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
                FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆ FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆
                  R) m2 := by
              rw [show xPtr + 64#64 + 40#64 = xPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hMQAt
              have h0 := sep_iff.mpr ⟨mMQ, mR2, hEq2, hd2, hMQAt, hR2⟩; framecalc using h0
            obtain ⟨hXcNumU, hNLenLt, hldNLen⟩ := fmpzMpolyAt_info
              (by framecalc using hm2u : (FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆ _) m2)
            obtain ⟨hXcDenU, hDLenLt, hldDLen⟩ := fmpzMpolyAt_info
              (by framecalc using hm2u : (FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆ _) m2)
            rw [show xPtr + 64#64 + 16#64 = xPtr + 80#64 by rw [BitVec.add_assoc]; rfl] at hldNLen
            rw [show xPtr + 104#64 + 16#64 = xPtr + 120#64 by rw [BitVec.add_assoc]; rfl] at hldDLen
            wp_unfold; fbranch hbad _h; · exact absurd hbad (by decide)
            refine ⟨BitVec.ofNat 64 Xc.num.terms.length, hldNLen, ?_⟩
            fbranch hNZero hNNz
            · -- Xc.num.length == 0 -> demote to QQ (0/1)
              have hNNil : Xc.num.terms = [] := List.eq_nil_of_length_eq_zero (by
                have h1 := congrArg BitVec.toNat hNZero
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1)
              have hN0Eval : evalMpolyC Xc.num env = (0, 0) := by unfold evalMpolyC; rw [hNNil]; rfl
              obtain ⟨ar4, har4, hE24, hm2C'⟩ := ca_reduce_mpoly_retire_both hStep2.2.2.1
                (by framecalc using hm2u : (CaCtxFullAt L ctx st2 ar2 cs ⋆
                  FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆ FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆
                    _) m2)
              obtain ⟨ok0, ok1, ok2, hR112⟩ := ca_reduce_mpoly_store_zero_rat (st := st2) (m := m2)
                (by framecalc using hm2C')
              refine ⟨ok0, ok1, ok2, ?_⟩
              obtain ⟨hDenZ, hPoleZ⟩ := ca_reduce_mpoly_zero_den_pole hfiEq hEnvEq hN1E hD1E
                hN0Eval hCDiv hCPole
              exact (hQ 1#64 st2 ar4 (.rat 0) _ (Or.inr rfl)
                ⟨hStep12.1, hStep12.2.1, har4, ArenaState.Extends.trans hStep12.2.2.2 hE24⟩).1 rfl
                trivial
                  (fun _ =>
                    by simp [caFieldScale, caElemFieldIdx, hctxWf.2.2.2.2.1, CaFieldEntry.scale])
                hDenZ hPoleZ (by framecalc using hR112)
            · -- Xc.num.length != 0: check `if (num.length == 1 && den.length == 1)`
              have hRetMpoly : ∀ mR, m2 = mR → Q (1#64, ()) mR := by
                intro mR hEq; subst hEq
                have hXcWf : CaElemWf cs (.mpolyQ fi Xc.num Xc.den) :=
                  ⟨es, ideal, iv, sc, vp, hfiEq, by dsimp only at hCNv; omega,
                   by dsimp only at hCDv; omega, hXcCan, hXcNumU, hXcDenU⟩
                obtain ⟨hDenK, hPoleK⟩ := ca_reduce_mpoly_keep_den_pole hfiEq hEnvEq hN1E hD1E
                  hCDiv hCPole
                exact (hQ 1#64 st2 ar2 (.mpolyQ fi Xc.num Xc.den) m2 (Or.inr rfl) hStep12).1 rfl
                  hXcWf id hDenK hPoleK (by
                    dsimp only [CaFullAt]
                    rw [show ({ num := Xc.num, den := Xc.den } : FmpzMpolyQ) = Xc from rfl]
                    framecalc using hm2C)
              -- Join after `if (num.length == 1 && den.length == 1)`
              refine wp_join_group (fun _ mR => m2 = mR)
                (fun _ _ mR hEq => by subst hEq; wp_unfold; exact hRetMpoly m2 rfl)
                (fun _ hRetJ => ?_)
              wp_unfold; refine ⟨BitVec.ofNat 64 Xc.num.terms.length, hldNLen, ?_⟩
              fbranch hN1 hNNot1
              · refine ⟨BitVec.ofNat 64 Xc.den.terms.length, hldDLen, ?_⟩
                fbranch hD1 hDNot1
                · -- Both num.length == 1 and den.length == 1! Check all exponents are 0
                  have hNvEq : Xc.num.nvars = es.length := by dsimp only at hCNv; omega
                  have hDvEq : Xc.den.nvars = es.length := by dsimp only at hCDv; omega
                  obtain ⟨hNLen1, hDLen1, hNvNat, hldNv, hCanN, hCanD, hUN, hUD,
                    ⟨_, hNExpLen0⟩, ⟨_, hDExpLen0⟩⟩ :=
                    ca_reduce_mpoly_const_setup (m2 := m2) hNLenLt hDLenLt hEsLt24 hNvEq hDvEq hN1
                      hD1 (by framecalc using hm2u)
                  refine ⟨BitVec.ofNat 64 Xc.num.nvars, hldNv, ?_⟩
                  -- Join after `while (v < nv)`
                  refine wp_join_group
                    (fun (icv, _vv, ()) mR => m2 = mR ∧
                      (icv ≠ 0#64 →
                        (∀ k (hk : k < es.length),
                          ((Xc.num.terms[0]'(by omega)).exp[k]'(by omega)) = 0) ∧
                        (∀ k (hk : k < es.length),
                          ((Xc.den.terms[0]'(by omega)).exp[k]'(by omega)) = 0)))
                    (fun _ (icv, _vv, ()) mR ⟨hEqM, hAllZero⟩ => by
                      subst hEqM; wp_unfold; fbranch hIcNz hIcZ
                      · -- Both constant! Demote to QQ via br_normalize
                        obtain ⟨hNExp0, hDExp0⟩ := hAllZero hIcNz
                        rcases hNts : Xc.num.terms with _ | ⟨tN, _ | _⟩ <;> simp [hNts] at hNLen1
                        rcases hDts : Xc.den.terms with _ | ⟨tD, _ | _⟩ <;> simp [hDts] at hDLen1
                        have hTDNe0 : tD.coeff ≠ 0 :=
                          (hCanD.1 tD (by rw [hDts]; exact List.mem_cons_self)).1
                        obtain ⟨ok0, hm3⟩ := store_cell64 (m := m2) 0#64
                          (by framecalc using hm2u : (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ _) m2)
                        obtain ⟨cNP3, hN03, hC0N3, hldCNP, hldHN0⟩ := fmpzMpolyAt_load_coeff0 hNts
                          (by framecalc using hm3 : (FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆ _)
                            (storeMem m2 i64 xPtr 0#64))
                        obtain ⟨cDP3, hD03, hC0D3, hldCDP, hldHD0⟩ := fmpzMpolyAt_load_coeff0 hDts
                          (by framecalc using hm3 : (FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆ _)
                            (storeMem m2 i64 xPtr 0#64))
                        obtain ⟨ar4, har4, hE24, hm3C⟩ := ca_reduce_mpoly_retire_both hStep2.2.2.1
                          (by framecalc using hm3 : (CaCtxFullAt L ctx st2 ar2 cs ⋆
                            FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆
                            FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆ _)
                            (storeMem m2 i64 xPtr 0#64))
                        obtain ⟨FP2, hSpP2, hMonoP2, hReP2⟩ := caCtxFullAt_split_pool
                          (by framecalc using hm3C : (CaCtxFullAt L ctx st2 ar4 cs ⋆ _)
                            (storeMem m2 i64 xPtr 0#64))
                        refine ⟨ok0, cNP3, hldCNP, hN03, by simpa using hldHN0, cDP3, hldCDP, hD03,
                          by simpa using hldHD0, ?_⟩
                        refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
                        refine ⟨st2, tN.coeff, tD.coeff,
                          FP2 st2 ⋆ cell64 xPtr 0#64 ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
                          region (xPtr + 32#64) 32 ⋆ region (xPtr + 64#64) 40 ⋆
                          region (xPtr + 104#64) 40 ⋆ R,
                          hStep2.1, hC0N3, hC0D3, by framecalc using hSpP2,
                          fun rcN st3 m4 _ hst3 hExt3 => ⟨fun _ hTDNe0 hm4 => ?_, fun _ hm4 => ?_⟩⟩
                        · have hmFin := ca_reduce_mpoly_br_norm_ok (m4 := m4) (FP2 := FP2) hTDNe0
                            hExt3 hMonoP2 hReP2 (by framecalc using hm4)
                          have ⟨hDenRat, hPoleRat⟩ :=
                            ca_reduce_mpoly_const_eval_rat hfiEq hEnvEq hN1E hD1E
                            hCDiv hCPole hNts hDts hCanN hCanD hNvEq hDvEq hNExp0 hDExp0 hTDNe0
                          wp_unfold
                          exact
                            (hQ 1#64 st3 ar4 (.rat (Rat.divInt tN.coeff tD.coeff)) m4 (Or.inr rfl)
                            ⟨hst3, PoolState.Extends.trans hStep12.2.1 hExt3, har4,
                             ArenaState.Extends.trans hStep12.2.2.2 hE24⟩).1 rfl
                            trivial
                              (fun _ =>
                                by
                                  simp
                                    [caFieldScale, caElemFieldIdx, hctxWf.2.2.2.2.1,
                                      CaFieldEntry.scale])
                            hDenRat hPoleRat hmFin
                        · have hmFin := ca_reduce_mpoly_br_norm_fail (m4 := m4) (FP2 := FP2) hExt3
                            hMonoP2 hReP2 (by framecalc using hm4)
                          wp_unfold
                          exact (hQ 0#64 st3 ar4 (.rat 0) m4 (Or.inl rfl)
                            ⟨hst3, PoolState.Extends.trans hStep12.2.1 hExt3, har4,
                             ArenaState.Extends.trans hStep12.2.2.2 hE24⟩).2 rfl hmFin
                      · exact hRetJ () m2 rfl)
                    (fun _ hDoneConst => ?_)
                  -- Loop `while (v < nv)` checking `num.exps[v] == 0 && den.exps[v] == 0`
                  refine wp_loop_vars1 (t1 := i64)
                    (μ := fun (vv : BitVec 64) => es.length - vv.toNat)
                    (Inv := fun (vv : BitVec 64) mv => m2 = mv ∧ ∃ (hvLe : vv.toNat ≤ es.length),
                      (∀ k (hk : k < vv.toNat),
                        (Xc.num.terms[0]'(by omega)).exp[k]'(by omega) = 0) ∧
                      (∀ k (hk : k < vv.toNat),
                        (Xc.den.terms[0]'(by omega)).exp[k]'(by omega) = 0))
                    (fun J vv mv hBack ⟨rfl, hvLe, hPrevN, hPrevD⟩ => ?_)
                    (fun J hJ => by
                      wp_unfold; exact hJ 0#64 m2 ⟨rfl, Nat.zero_le _,
                        fun _ h => absurd h (Nat.not_lt_zero _),
                        fun _ h => absurd h (Nat.not_lt_zero _)⟩)
                  wp_unfold; fbranch hvlt hvge
                  · rw [hNvNat] at hvlt
                    have hv1 : (vv + 1#64).toNat = vv.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                    obtain ⟨eNP', hldENP, _, hldNE⟩ := fmpzMpolyAt_load_exp0 hNLen1
                      (by framecalc using hm2u : (FmpzMpolyAt st2 (xPtr + 64#64) Xc.num ⋆ _) m2)
                    obtain ⟨eDP', hldEDP, _, hldDE⟩ := fmpzMpolyAt_load_exp0 hDLen1
                      (by framecalc using hm2u : (FmpzMpolyAt st2 (xPtr + 104#64) Xc.den ⋆ _) m2)
                    rw [show xPtr + 64#64 + 8#64 = xPtr + 72#64 by rw [BitVec.add_assoc]; rfl]
                      at hldENP
                    rw [show xPtr + 104#64 + 8#64 = xPtr + 112#64 by rw [BitVec.add_assoc]; rfl]
                      at hldEDP
                    refine ⟨eNP', hldENP,
                      BitVec.ofNat 32 ((Xc.num.terms[0]'(by omega)).exp[vv.toNat]'(by omega)),
                      hldNE vv (by omega), ?_⟩
                    fbranch hNeN hEqN0
                    · exact hDoneConst (0#64, vv, ()) m2 ⟨rfl, fun h => absurd rfl h⟩
                    · refine ⟨eDP', hldEDP,
                        BitVec.ofNat 32 ((Xc.den.terms[0]'(by omega)).exp[vv.toNat]'(by omega)),
                        hldDE vv (by omega), ?_⟩
                      fbranch hNeD hEqD0
                      · exact hDoneConst (0#64, vv, ()) m2 ⟨rfl, fun h => absurd rfl h⟩
                      · have hN0 := ca_reduce_mpoly_exp0_of_bv hUN (by omega) (by omega) hEqN0
                        have hD0 := ca_reduce_mpoly_exp0_of_bv hUD (by omega) (by omega) hEqD0
                        exact hBack (vv + 1#64) m2
                          (by rw [hv1]; exact Nat.sub_lt_sub_left hvlt (Nat.lt_succ_self _))
                          ⟨rfl, by rw [hv1]; exact hvlt,
                            fun k hk => by
                              by_cases hkv : k = vv.toNat
                              · subst hkv; exact hN0
                              · exact hPrevN k (by
                                  rw [hv1] at hk
                                  exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkv),
                            fun k hk => by
                              by_cases hkv : k = vv.toNat
                              · subst hkv; exact hD0
                              · exact hPrevD k (by
                                  rw [hv1] at hk
                                  exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkv)⟩
                  · rw [hNvNat] at hvge
                    exact hDoneConst (1#64, vv, ()) m2 ⟨rfl, fun _ =>
                      ⟨fun k hk => hPrevN k (Nat.lt_of_lt_of_le hk hvge),
                       fun k hk => hPrevD k (Nat.lt_of_lt_of_le hk hvge)⟩⟩
                · exact hRetJ () m2 rfl
              · exact hRetJ () m2 rfl
          · -- fmpz_mpoly_q_canonicalise returned 0
            wp_unfold; fbranch _h0 hbad0
            · have hF2 := sep_mono (P := FP1 st1) (P' := FP1 st2)
                (fun _ h => hMonoP1 st1 st2 _ hStep2.2.1 h)
                  (by framecalc using hm2 : (FP1 st1 ⋆ _) m2)
              have hm2C := hReP1 st2 ar2 (FmpzMpolyQSlot (xPtr + 64#64) ⋆
                cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
                BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
                  R) m2 (by framecalc using hF2)
              unfold FmpzMpolyQSlot at hm2C
              rw [show xPtr + 64#64 + 40#64 = xPtr + 104#64 by rw [BitVec.add_assoc]; rfl] at hm2C
              have hSl := caFullSlot_of_mpoly_slots (m := m2) (by framecalc using hm2C)
              exact (hQ 0#64 st2 ar2 (.rat 0) m2 (Or.inl rfl)
                ⟨hStep2.1, PoolState.Extends.trans hStep1.2.1 hStep2.2.1,
                 hStep2.2.2.1, ArenaState.Extends.trans hStep1.2.2.2 hStep2.2.2.2⟩).2 rfl
                (by framecalc using hSl)
            · exact absurd rfl hbad0)
      (fun _ hAfterIdeal => ?_)
    -- Check `if (f->ideal_len > 0ULL)`
    obtain ⟨FPF, hSpPF, hMonoPF, hRePF⟩ := caCtxFullAt_split_poly_field hfiLt
      (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)
    rw [hfiElem] at hSpPF
    obtain
      ⟨mF, mRF, hEqF, hdF, ⟨extP, idealP, hSc, idealCap, hIdLe, hIdCapLt, hScD, hFCells⟩, hRF⟩ :=
      sep_iff.mp (by framecalc using hSpPF :
        (CaFieldFullAt st (L.fieldsPtr + BitVec.ofNat 64 (96 * fi))
          (.mpoly es ideal iv sc vp) ⋆ _) m)
    have hldIdealLen : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 64#64) =
        some (BitVec.ofNat 64 ideal.length) := by
      rw [hFpAddr, ← hEqF]
      exact loadVal_of_memSub (memSub_union_left hdF) (loadVal_cell64 (by framecalc using hFCells))
    have hldIdealPtr : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 56#64) =
        some idealP := by
      rw [hFpAddr, ← hEqF]
      exact loadVal_of_memSub (memSub_union_left hdF) (loadVal_cell64 (by framecalc using hFCells))
    have hIdLenNat : (BitVec.ofNat 64 ideal.length).toNat = ideal.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    wp_unfold; refine ⟨BitVec.ofNat 64 ideal.length, hldIdealLen, ?_⟩
    fbranch hIdPos hIdZero
    · -- Call fmpz_mpoly_divrem_ideal_monic on num, then on den!
      have hAllF := sep_iff.mpr ⟨mF, mRF, hEqF, hdF, hFCells, hRF⟩
      refine
        ⟨L.polyPtr, hldPoly, idealP, hldIdealPtr, BitVec.ofNat 64 ideal.length, hldIdealLen, ?_⟩
      refine wp_call_spec hDivIdeal ?_; dsimp only [vals, Arg.val]
      refine ⟨L.poolPtr, L.arenaPtr, st, ar, num, ideal, _, rfl, rfl, hst, har, by omega,
        hIdLenNat.symm, fun g hg => by rw [hNumNv]; exact (hIdealWf g hg).1,
        by framecalc using hAllF,
        fun rc1 st1 ar1 num1 m1 _ hStep1 => ⟨fun _ hN1v hN1Eval hm1 => ?_, fun _ hm1 => ?_⟩⟩
      · -- num divrem succeeded! Now call divrem on den
        wp_unfold; fbranch hbad _h; · exact absurd hbad (by decide)
        have hldPoly1 : loadVal m1 i64 ctx = some L.polyPtr :=
          loadVal_cell64 (by framecalc using hm1)
        have hldIdP1 : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 56#64) =
          some idealP := by
          rw [hFpAddr]; exact loadVal_cell64 (by framecalc using hm1)
        have hldIdL1 : loadVal m1 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 64#64) =
            some (BitVec.ofNat 64 ideal.length) := by
          rw [hFpAddr]; exact loadVal_cell64 (by framecalc using hm1)
        refine ⟨L.polyPtr, hldPoly1, idealP, hldIdP1, BitVec.ofNat 64 ideal.length, hldIdL1, ?_⟩
        have hDenAt1 := sep_mono (P := FmpzMpolyAt st (xPtr + 104#64) den)
          (P' := FmpzMpolyAt st1 (xPtr + 104#64) den) (fun _ h => FmpzMpolyAt.mono hStep1.2.1 h)
          (by framecalc using hm1 : (FmpzMpolyAt st (xPtr + 104#64) den ⋆ _) m1)
        refine wp_call_spec hDivIdeal ?_; dsimp only [vals, Arg.val]
        refine ⟨L.poolPtr, L.arenaPtr, st1, ar1, den, ideal, _, rfl, rfl, hStep1.1, hStep1.2.2.1,
          by omega, hIdLenNat.symm, fun g hg => by rw [hDenNv]; exact (hIdealWf g hg).1,
          by framecalc using hDenAt1,
          fun rc2 st2 ar2 den1 m2 _ hStep2 => ⟨fun _ hD1v hD1Eval hm2 => ?_, fun _ hm2 => ?_⟩⟩
        · -- Both divrems succeeded! Repack CaFieldFullAt & CaCtxFullAt and jump to hAfterIdeal
          have hStep12 : CaPolyStep st st2 ar ar2 :=
            ⟨hStep2.1, PoolState.Extends.trans hStep1.2.1 hStep2.2.1,
             hStep2.2.2.1, ArenaState.Extends.trans hStep1.2.2.2 hStep2.2.2.2⟩
          wp_unfold; fbranch hbad2 _h2; · exact absurd hbad2 (by decide)
          have hF2 := sep_mono (P := FPF st) (P' := FPF st2)
            (fun _ h => hMonoPF st st2 _ hStep12.2.1 h) (by framecalc using hm2 : (FPF st ⋆ _) m2)
          have hN12 := sep_mono (P := FmpzMpolyAt st1 (xPtr + 64#64) num1)
            (P' := FmpzMpolyAt st2 (xPtr + 64#64) num1) (fun _ h => FmpzMpolyAt.mono hStep2.2.1 h)
            (by framecalc using hF2 : (FmpzMpolyAt st1 (xPtr + 64#64) num1 ⋆ _) m2)
          have hFld2 :=
            ca_reduce_mpoly_repack_field (vp := vp) (m := m2) hStep12.2.1 hIdLe hIdCapLt hScD
            (by framecalc using hN12)
          have hm2C := hRePF st2 ar2 (cell64 xPtr (BitVec.ofNat 64 fi) ⋆ cell64 (xPtr + 8#64) 0#64 ⋆
            BigRat.Slot (xPtr + 16#64) ⋆ region (xPtr + 32#64) 32 ⋆
            FmpzMpolyAt st2 (xPtr + 64#64) num1 ⋆ FmpzMpolyAt st2 (xPtr + 104#64) den1 ⋆ R) m2
            (by rw [hfiElem]; framecalc using hFld2)
          exact hAfterIdeal () m2 ⟨st2, ar2, num1, den1, hStep12, by omega, by omega,
            hN1Eval env hIdealZero, hD1Eval env hIdealZero, by framecalc using hm2C⟩
        · -- den divrem returned 0
          have hStep12 : CaPolyStep st st2 ar ar2 :=
            ⟨hStep2.1, PoolState.Extends.trans hStep1.2.1 hStep2.2.1,
             hStep2.2.2.1, ArenaState.Extends.trans hStep1.2.2.2 hStep2.2.2.2⟩
          wp_unfold; fbranch _h0 hbad0
          · obtain ⟨ar3, har3, hE23, hmFin⟩ := ca_reduce_mpoly_divrem_fail_den (m2 := m2)
              (FPF := FPF) (vp := vp) hfiLt hfiElem hStep12.2.1 hStep2.2.2.1 hIdLe hIdCapLt hScD
              hMonoPF hRePF (by framecalc using hm2)
            exact (hQ 0#64 st2 ar3 (.rat 0) m2 (Or.inl rfl)
              ⟨hStep12.1, hStep12.2.1, har3, ArenaState.Extends.trans hStep12.2.2.2 hE23⟩).2 rfl
                hmFin
          · exact absurd rfl hbad0
      · -- num divrem returned 0
        wp_unfold; fbranch _h0 hbad0
        · obtain ⟨ar2, har2, hE12, hmFin⟩ := ca_reduce_mpoly_divrem_fail_num (m1 := m1)
            (FPF := FPF) (vp := vp) hfiLt hfiElem hStep1.2.1 hStep1.2.2.1 hIdLe hIdCapLt hScD
            hMonoPF hRePF (by framecalc using hm1)
          exact (hQ 0#64 st1 ar2 (.rat 0) m1 (Or.inl rfl)
            ⟨hStep1.1, hStep1.2.1, har2, ArenaState.Extends.trans hStep1.2.2.2 hE12⟩).2 rfl hmFin
        · exact absurd rfl hbad0
    · -- f->ideal_len == 0: jump directly to hAfterIdeal
      exact hAfterIdeal () m ⟨st, ar, num, den,
        ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩,
        hNumNv, hDenNv, rfl, rfl, by framecalc using hm⟩

theorem ca_reduce_in_field_wp (Γ : Env)
    (hRem : Γ.Has "fmpq_poly_rem" CaDeps.fmpqPolyRemSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hDivIdeal : Γ.Has "fmpz_mpoly_divrem_ideal_monic" CaDeps.fmpzMpolyDivremIdealSpec)
    (hMqCanon : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec) :
    ∀ xs m Q X, caReduceInFieldFullSpec xs m Q X →
      Func.wp Γ ca_reduce_in_field.body xs m Q X := by
  rintro ⟨ctx, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hxWf, hm, hQ⟩
  cases x with
  | mpolyQ fi num den =>
    exact ca_reduce_in_field_wp_mpoly Γ hBrNorm hDivIdeal hMqCanon hst har hxWf hm hQ
  | special tag =>
    exact ca_reduce_in_field_wp_non_mpoly Γ hRem hBrNorm hst har hxWf
      (fun _ _ _ h => by cases h) hm hQ
  | rat q =>
    exact ca_reduce_in_field_wp_non_mpoly Γ hRem hBrNorm hst har hxWf
      (fun _ _ _ h => by cases h) hm hQ
  | nf fi P =>
    exact ca_reduce_in_field_wp_non_mpoly Γ hRem hBrNorm hst har hxWf
      (fun _ _ _ h => by cases h) hm hQ

#assert_std3 ca_reduce_in_field_wp

end

end LeanQbe.T.Examples.Flint.Proofs
