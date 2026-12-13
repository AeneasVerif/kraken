/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `fmpz_mpoly_spoly` (`Flint/Proofs/GroebnerSPoly.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
* `fmpz_mpoly_spoly_wp`: proves `fmpz_mpoly_spoly` satisfies `fmpzMpolySPolySpec`
  (exact integer S-polynomial `lc(h) * x^{lcm - lm(g)} * g - lc(g) * x^{lcm - lm(h)} * h`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem spoly_mulTerm_eq (p : FmpzMpoly) (c : Int) (e : MpolyExp) :
    mpolyMulTermSpec p c e = gbMulTerm c e p := by
  unfold mpolyMulTermSpec gbMulTerm
  congr 1; congr 1
  apply List.map_congr_left
  intro t _
  simp only [Int.mul_comm t.coeff c, mpolyExpAdd_comm t.exp e]

private theorem spoly_atCap_to_at_sep {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {alloc : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (FmpzMpolyAtCap st p P alloc ⋆ R) m) : (FmpzMpolyAt st p P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzMpolyAtCap_to_at h1, h2⟩

private theorem spoly_at_mono_sep {st st' : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (h : (FmpzMpolyAt st p P ⋆ R) m) : (FmpzMpolyAt st' p P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyAt.mono hExt h1, h2⟩

private theorem spoly_retire_withDom {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ WithDom P D ⋆ R) m) :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.retire D) ⋆ R) m := by
  have h0 := withDom_toMemDom (by framecalc using hm : (WithDom P D ⋆ _) m)
  have h1 := mpolyCtxPtrs_unpack (by framecalc using h0 :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have h2 := arena_absorb_memDom (by framecalc using h1 :
    (FlintArenaAt arenaPtr ar ⋆ MemDom D ⋆ _) m)
  have h3 := mpolyCtxPtrs_pack (by framecalc using h2 :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr (ar.retire D) ⋆ R) m)
  framecalc using h3

private theorem spoly_retire_region {ctxPtr poolPtr arenaPtr p : BitVec 64} {n : Nat}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64} (hn : n ≤ 2 ^ 64)
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ region p n ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.retire D) ⋆ R) m := by
  refine ⟨inRange p n, ?_⟩
  rw [region_eq_memDom (a := p) (n := n) hn] at hm
  have h1 := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have h2 := arena_absorb_memDom (by framecalc using h1 :
    (FlintArenaAt arenaPtr ar ⋆ MemDom (inRange p n) ⋆ _) m)
  have h3 := mpolyCtxPtrs_pack (by framecalc using h2 :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr (ar.retire (inRange p n)) ⋆ R) m)
  framecalc using h3

private theorem spoly_empty_slot {p : BitVec 64} {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnv : nv < 2 ^ 64)
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (WithDom (FmpzMpolySlotCap p 0) D ⋆ R) m := by
  have hcells : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆
      cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 0#64 [] ⋆
      array (t := i32) 0#64 [] ⋆ R) m := by
    simp only [array64, array, sep_emp]; framecalc using hm
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using hcells :
    ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 0#64 [] ⋆ array (t := i32) 0#64 []) ⋆ R) m)
  have hbuf : (FmpzMpolyBufAt p nv 0 [] [] ⋆ R) m :=
    sep_iff.mpr ⟨mA, mB, hu, hd, ⟨0#64, 0#64, Nat.le_refl _, by decide, hnv, by simp, hA⟩, hB⟩
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hbuf
  exact withDom_intro (sep_iff.mpr ⟨m1, m2, hu1, hd1,
    fmpzMpolySlotCapNv_to_slotCap ⟨0, [], [], rfl, h1⟩, h2⟩)

private theorem spoly_init_hdr5 {p w0 w1 w2 w3 w4 : BitVec 64} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hnv : nv < 2 ^ 64)
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m) :
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    ∃ D : BitVec 64 → Prop, (WithDom (FmpzMpolySlotCap p 0) D ⋆ R) m5 := by
  obtain ⟨h0, hm1⟩ := store_cell64 (a := p) (m := m) 0#64 (by framecalc using hm)
  obtain ⟨h1, hm2⟩ := store_cell64 (a := p + 8#64) (m := storeMem m i64 p 0#64) 0#64
    (by framecalc using hm1)
  obtain ⟨h2, hm3⟩ := store_cell64 (a := p + 16#64)
    (m := storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) 0#64
    (by framecalc using hm2)
  obtain ⟨h3, hm4⟩ := store_cell64 (a := p + 24#64)
    (m := storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64)
    0#64 (by framecalc using hm3)
  obtain ⟨h4, hm5⟩ := store_cell64 (a := p + 32#64)
    (m := storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
      i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64)
    (BitVec.ofNat 64 nv) (by framecalc using hm4)
  exact ⟨h0, h1, h2, h3, h4, spoly_empty_slot hnv (by framecalc using hm5)⟩

private theorem spoly_init_hdr5_pair {p1 p2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : BitVec 64} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hnv : nv < 2 ^ 64)
    (hm : (cell64 p1 a0 ⋆ cell64 (p1 + 8#64) a1 ⋆ cell64 (p1 + 16#64) a2 ⋆
      cell64 (p1 + 24#64) a3 ⋆ cell64 (p1 + 32#64) a4 ⋆
      cell64 p2 b0 ⋆ cell64 (p2 + 8#64) b1 ⋆ cell64 (p2 + 16#64) b2 ⋆
      cell64 (p2 + 24#64) b3 ⋆ cell64 (p2 + 32#64) b4 ⋆ R) m) :
    let m1 := storeMem m i64 p1 0#64
    let m2 := storeMem m1 i64 (p1 + 8#64) 0#64
    let m3 := storeMem m2 i64 (p1 + 16#64) 0#64
    let m4 := storeMem m3 i64 (p1 + 24#64) 0#64
    let m5 := storeMem m4 i64 (p1 + 32#64) (BitVec.ofNat 64 nv)
    let m6 := storeMem m5 i64 p2 0#64
    let m7 := storeMem m6 i64 (p2 + 8#64) 0#64
    let m8 := storeMem m7 i64 (p2 + 16#64) 0#64
    let m9 := storeMem m8 i64 (p2 + 24#64) 0#64
    let m10 := storeMem m9 i64 (p2 + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p1 ∧ storeOk m1 i64 (p1 + 8#64) ∧ storeOk m2 i64 (p1 + 16#64) ∧
    storeOk m3 i64 (p1 + 24#64) ∧ storeOk m4 i64 (p1 + 32#64) ∧
    storeOk m5 i64 p2 ∧ storeOk m6 i64 (p2 + 8#64) ∧ storeOk m7 i64 (p2 + 16#64) ∧
    storeOk m8 i64 (p2 + 24#64) ∧ storeOk m9 i64 (p2 + 32#64) ∧
    ∃ D1 D2 : BitVec 64 → Prop,
      (WithDom (FmpzMpolySlotCap p1 0) D1 ⋆ WithDom (FmpzMpolySlotCap p2 0) D2 ⋆ R) m10 := by
  obtain ⟨h0, h1, h2, h3, h4, D1, hm5⟩ :=
    spoly_init_hdr5 (p := p1) (m := m) hnv (by framecalc using hm)
  obtain ⟨h5, h6, h7, h8, h9, D2, hm10⟩ :=
    spoly_init_hdr5 (p := p2)
      (m := storeMem (storeMem (storeMem (storeMem (storeMem m i64 p1 0#64)
        i64 (p1 + 8#64) 0#64) i64 (p1 + 16#64) 0#64) i64 (p1 + 24#64) 0#64)
        i64 (p1 + 32#64) (BitVec.ofNat 64 nv))
      hnv (by framecalc using hm5)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, D1, D2, by framecalc using hm10⟩

private theorem spoly_region_to_optExp {p : BitVec 64} {nv : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hpos : 0 < nv) (hnv56 : nv < 2 ^ 56)
    (hm : (region p ((4 * nv + 7) / 8 * 8) ⋆ R) m) :
    ∃ (es : List (BitVec 32)) (Dpad : BitVec 64 → Prop),
      es.length = nv ∧
      (optExpArrayAt p nv es ⋆ MemDom Dpad ⋆ R) m ∧
      (∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
        es'.length = nv → (optExpArrayAt p nv es' ⋆ MemDom Dpad ⋆ R') m' →
        ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m') := by
  have hnvNe : nv ≠ 0 := Nat.ne_of_gt hpos
  let pad := (4 * nv + 7) / 8 * 8 - 4 * nv
  have hsplit : (4 * nv + 7) / 8 * 8 = 4 * nv + pad := by omega
  rw [hsplit] at hm
  obtain ⟨mReg, mRest, hu, hd, hReg, hRest⟩ := sep_iff.mp hm
  rw [region_split (a := p) (n1 := 4 * nv) (n2 := pad) (by omega)] at hReg
  have hmSp := sep_iff.mpr ⟨mReg, mRest, hu, hd, hReg, hRest⟩
  obtain ⟨es, hlen, hmArr⟩ := region_to_array32_sep (a := p) (n := nv) (by omega)
    (by framecalc using hmSp :
      (region p (4 * nv) ⋆ (region (p + BitVec.ofNat 64 (4 * nv)) pad ⋆ R)) m)
  rw [region_eq_memDom (a := p + BitVec.ofNat 64 (4 * nv)) (n := pad) (by omega)] at hmArr
  refine ⟨es, inRange (p + BitVec.ofNat 64 (4 * nv)) pad, hlen, ?_,
    fun es' R' m' hlen' hm' => ?_⟩
  · simp only [optExpArrayAt, hnvNe, ↓reduceIte]
    framecalc using hmArr
  · simp only [optExpArrayAt, hnvNe, ↓reduceIte] at hm'
    obtain ⟨m1, m2, hu1, hd1, hArr', h2⟩ := sep_iff.mp (by framecalc using hm' :
      (array (t := i32) p es' ⋆
        (MemDom (inRange (p + BitVec.ofNat 64 (4 * nv)) pad) ⋆ R')) m')
    have hReg' : region p (4 * nv) m1 := by
      have h0 := array_to_region (by rw [show i32.bytes = 4 from rfl, hlen']; omega) hArr'
      rw [show i32.bytes = 4 from rfl, hlen'] at h0
      exact h0
    rw [region_eq_memDom (a := p) (n := 4 * nv) (by omega)] at hReg'
    have hDomPair := sep_iff.mpr ⟨m1, m2, hu1, hd1, hReg', h2⟩
    have hMerged := memDom_merge (by framecalc using hDomPair :
      (MemDom (inRange p (4 * nv)) ⋆
        MemDom (inRange (p + BitVec.ofNat 64 (4 * nv)) pad) ⋆ R') m')
    exact ⟨_, hMerged⟩

private theorem spoly_at_load_nvars_len {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    loadVal m i64 (p + 32#64) = some (BitVec.ofNat 64 P.nvars) ∧
    loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 P.terms.length) := by
  obtain ⟨mA, mB, hu, hd, ⟨cPtr, ePtr, hs, cTail, eTail, _, _, hhsLen, _, _, _, hcells⟩, hB⟩ :=
    sep_iff.mp hm
  constructor
  · have h0 : (cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
        (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
         array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)))
        mA := by
      framecalc using hcells
    exact loadVal_cell64 (by have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0, hB⟩; framecalc using h1)
  · have h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
        (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + cTail.length)) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr (hs ++ cTail) ⋆ array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)))
        mA := by
      framecalc using hcells
    exact loadVal_cell64 (by have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0, hB⟩; framecalc using h1)

private theorem spoly_lead_info {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {lt : MpolyTerm} {rest : List MpolyTerm} {R : Mem 64 → Prop} {m : Mem 64}
    (hTerms : P.terms = lt :: rest) (hm : (FmpzMpolyAt st p P ⋆ R) m) :
    ∃ (cPtr ePtr h0 : BitVec 64) (Fexp : Mem 64 → Prop),
      lt.exp.length = P.nvars ∧
      (∀ e ∈ lt.exp, e < 2 ^ 32) ∧
      BigInt.Denotes st h0 lt.coeff ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 8#64) = some ePtr ∧
      loadVal m i64 cPtr = some h0 ∧
      (optExpArrayAt ePtr P.nvars (lt.exp.map (BitVec.ofNat 32)) ⋆ Fexp ⋆ R) m ∧
      (∀ (R' : Mem 64 → Prop) (m' : Mem 64),
        (optExpArrayAt ePtr P.nvars (lt.exp.map (BitVec.ofNat 32)) ⋆ Fexp ⋆ R') m' →
        (FmpzMpolyAt st p P ⋆ R') m' ∧ (P.nvars ≠ 0 → loadVal m' i64 (p + 8#64) = some ePtr)) := by
  obtain ⟨mA, mB, hu, hd,
    ⟨cPtr, ePtr, hs, cTail, eTail, hCan, hU32, hhsLen, halLt, heTailLen, hBi, hcs⟩, hB⟩ :=
    sep_iff.mp hm
  have hltLen : lt.exp.length = P.nvars := (hCan.1 lt (by rw [hTerms]; exact List.Mem.head _)).2
  have hltU32 : ∀ e ∈ lt.exp, e < 2 ^ 32 := hU32 lt (by rw [hTerms]; exact List.Mem.head _)
  cases hs with
  | nil => simp [hTerms] at hhsLen
  | cons h0 hs' =>
    have hBi0 : BigInt.Denotes st h0 lt.coeff := by
      simp only [hTerms, List.map_cons, BigIntListDenotes] at hBi
      exact hBi.1
    have hldC : loadVal m i64 p = some cPtr := by
      have h0' : (cell64 p cPtr ⋆
          (cell64 (p + 8#64) ePtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array64 cPtr ((h0 :: hs') ++ cTail) ⋆
           array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail))) mA := by
        framecalc using hcs
      exact loadVal_cell64 (by have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0', hB⟩; framecalc using h1)
    have hldE : loadVal m i64 (p + 8#64) = some ePtr := by
      have h0' : (cell64 (p + 8#64) ePtr ⋆
          (cell64 p cPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array64 cPtr ((h0 :: hs') ++ cTail) ⋆
           array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail))) mA := by
        framecalc using hcs
      exact loadVal_cell64 (by have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0', hB⟩; framecalc using h1)
    have hldH0 : loadVal m i64 cPtr = some h0 := by
      have h0' : (cell64 cPtr h0 ⋆
          (array64 (cPtr + 8#64) (hs' ++ cTail) ⋆ cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail))) mA := by
        simp only [List.cons_append, array64] at hcs
        framecalc using hcs
      exact loadVal_cell64 (by have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, h0', hB⟩; framecalc using h1)
    have henc : mpolyEncodeExps P.terms =
        lt.exp.map (BitVec.ofNat 32) ++ mpolyEncodeExps rest := by
      rw [hTerms]; rfl
    by_cases hnv0 : P.nvars = 0
    · refine ⟨cPtr, ePtr, h0, FmpzMpolyAt st p P, hltLen, hltU32, hBi0, hldC, hldE, hldH0,
        ?_, fun R' m' hm' => ?_⟩
      · simp only [optExpArrayAt, hnv0, ↓reduceIte, emp_sep]; exact hm
      · simp only [optExpArrayAt, hnv0, ↓reduceIte, emp_sep] at hm'
        exact ⟨hm', fun h => absurd hnv0 h⟩
    · have hSplitArr : (array (t := i32) ePtr (lt.exp.map (BitVec.ofNat 32)) ⋆
          (array (t := i32) (ePtr + BitVec.ofNat 64 (4 * P.nvars)) (mpolyEncodeExps rest ++ eTail) ⋆
           cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
           array64 cPtr ((h0 :: hs') ++ cTail))) mA := by
        rw [henc, List.append_assoc] at hcs
        have hApp := array_append (t := i32) (a := ePtr) (xs := lt.exp.map (BitVec.ofNat 32))
          (ys := mpolyEncodeExps rest ++ eTail)
        rw [show i32.bytes = 4 from rfl, List.length_map, hltLen] at hApp
        rw [hApp] at hcs
        framecalc using hcs
      refine ⟨cPtr, ePtr, h0,
        array (t := i32) (ePtr + BitVec.ofNat 64 (4 * P.nvars)) (mpolyEncodeExps rest ++ eTail) ⋆
         cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
         cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
         cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
         cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
         array64 cPtr ((h0 :: hs') ++ cTail),
        hltLen, hltU32, hBi0, hldC, hldE, hldH0, ?_, fun R' m' hm' => ?_⟩
      · simp only [optExpArrayAt, hnv0, ↓reduceIte]
        have h1 := sep_iff.mpr ⟨mA, mB, hu, hd, hSplitArr, hB⟩
        framecalc using h1
      · simp only [optExpArrayAt, hnv0, ↓reduceIte] at hm'
        obtain ⟨mA', mB', hu', hd', hA', hB'⟩ := sep_iff.mp (by framecalc using hm' :
          ((array (t := i32) ePtr (lt.exp.map (BitVec.ofNat 32)) ⋆
            array (t := i32) (ePtr + BitVec.ofNat 64 (4 * P.nvars))
              (mpolyEncodeExps rest ++ eTail) ⋆
            cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
            cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
            cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
            array64 cPtr ((h0 :: hs') ++ cTail)) ⋆ R') m')
        have hcs' : (cell64 p cPtr ⋆ cell64 (p + 8#64) ePtr ⋆
            cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
            cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
            cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
            array64 cPtr ((h0 :: hs') ++ cTail) ⋆
            array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail)) mA' := by
          rw [henc, List.append_assoc]
          have hApp := array_append (t := i32) (a := ePtr) (xs := lt.exp.map (BitVec.ofNat 32))
            (ys := mpolyEncodeExps rest ++ eTail)
          rw [show i32.bytes = 4 from rfl, List.length_map, hltLen] at hApp
          rw [hApp]
          framecalc using hA'
        refine ⟨sep_iff.mpr ⟨mA', mB', hu', hd',
          ⟨cPtr, ePtr, h0 :: hs', cTail, eTail, hCan, hU32, hhsLen, halLt, heTailLen, hBi, hcs'⟩,
          hB'⟩, fun _ => ?_⟩
        have h0' : (cell64 (p + 8#64) ePtr ⋆
            (cell64 p cPtr ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 P.terms.length) ⋆
             cell64 (p + 24#64) (BitVec.ofNat 64 ((h0 :: hs').length + cTail.length)) ⋆
             cell64 (p + 32#64) (BitVec.ofNat 64 P.nvars) ⋆
             array64 cPtr ((h0 :: hs') ++ cTail) ⋆
             array (t := i32) ePtr (mpolyEncodeExps P.terms ++ eTail))) mA' := by
          framecalc using hcs'
        exact loadVal_cell64 (by
          have h1 := sep_iff.mpr ⟨mA', mB', hu', hd', h0', hB'⟩; framecalc using h1)

private theorem map_toNat_ofNat32 (es : MpolyExp) (hu : ∀ e ∈ es, e < 2 ^ 32) :
    (es.map (BitVec.ofNat 32)).map BitVec.toNat = es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hu x (List.Mem.head _)), ih (fun e he => hu e (List.Mem.tail _ he))]

private theorem spoly_slotCap_to_slotCapNv {p : BitVec 64} {al : Nat} {m : Mem 64}
    (h : FmpzMpolySlotCap p al m) : ∃ nv : Nat, FmpzMpolySlotCapNv p nv al m := by
  obtain ⟨nv, hnv64, cPtr, ePtr, n, cs, es, hnLe, hcsLen, halLt, hesLen, hcells⟩ :=
    fmpzMpolySlotCap_to_slotCapNv h
  exact ⟨nv, n, cs, es, hcsLen, cPtr, ePtr, by omega, by omega, hnv64, by rw [hcsLen]; exact hesLen,
    by rw [hcsLen]; exact hcells⟩

private theorem spoly_zero_set
    {ctxPtr poolPtr arenaPtr resPtr pPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P : FmpzMpoly}
    {dRes : BitVec 64 → Prop} {R1 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hst : st.Wf) (har : ar.Wf) (hnvP64 : P.nvars < 2 ^ 64)
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st pPtr P ⋆ R1) m)
    (hQ1 : ∀ (ar' : ArenaState) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (FlintPolyCtxAt ctxPtr st ar' ⋆
       WithDom (FmpzMpolyAt st resPtr P) dRes' ⋆ FmpzMpolyAt st pPtr P ⋆ R1) m' →
      Q (1#64, ()) m')
    (hQ0 : ∀ (ar' : ArenaState) (dRes' : BitVec 64 → Prop) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar' ⋆
       WithDom (FmpzMpolySlot resPtr) dRes' ⋆ FmpzMpolyAt st pPtr P ⋆ R1) m' →
      Q (0#64, ()) m') :
    fmpzMpolySetSpec (arenaPtr, resPtr, pPtr, ()) m (fun r m' => Q (r.1, ()) m') X := by
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  obtain ⟨mR0, mRRest, huR, hdR, ⟨⟨alRes, hRslot⟩, hRdom⟩, hRRest⟩ :=
    sep_iff.mp (by framecalc using hmUnp : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m)
  obtain ⟨nvRes, hRslotNv⟩ := spoly_slotCap_to_slotCapNv hRslot
  have hmResCap : (WithDom (FmpzMpolySlotCapNv resPtr nvRes alRes) dRes ⋆ _) m :=
    sep_iff.mpr ⟨mR0, mRRest, huR, hdR, ⟨hRslotNv, hRdom⟩, hRRest⟩
  obtain ⟨mP0, mPRest, huP, hdP, hP0, hPRest⟩ :=
    sep_iff.mp (by framecalc using hmResCap : (FmpzMpolyAt st pPtr P ⋆ _) m)
  obtain ⟨alP, hPCap⟩ := fmpzMpolyAt_to_atCap hnvP64 hP0
  obtain ⟨dP, hmPDom⟩ := withDom_intro (sep_iff.mpr ⟨mP0, mPRest, huP, hdP, hPCap, hPRest⟩)
  have hResNeP : resPtr ≠ pPtr :=
    fmpzMpolySlot_at_ne (m := m) (by
      have h1 := withDom_elim (by framecalc using hm : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m)
      framecalc using h1)
  refine ⟨st, ar, P, nvRes, alRes, alP, dRes, dP,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆ R1,
    hst, har, ?_, ?_⟩
  · simp only [FmpzMpolyUnaryCapPre, hResNeP, ↓reduceIte]
    framecalc using hmPDom
  · intro rcS arS alRes' dRes' mS hrcS harS hExtArS _ _
    refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S
      simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, hResNeP, ↓reduceIte] at hmS
      have hmPAt := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmS :
        (WithDom (FmpzMpolyAtCap st pPtr P alP) dP ⋆ _) mS))
      have hmResAt := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_at h)
        (by framecalc using hmPAt : (WithDom (FmpzMpolyAtCap st resPtr P alRes') dRes' ⋆ _) mS)
      have hmP := mpolyCtxPtrs_to_at (mpolyCtxPtrs_pack (by framecalc using hmResAt :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FlintArenaAt arenaPtr arS ⋆ _) mS))
      exact hQ1 arS dRes' mS harS hExtArS (by framecalc using hmP)
    · subst h0S
      simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, hResNeP, ↓reduceIte] at hmS
      have hmPAt := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmS :
        (WithDom (FmpzMpolyAtCap st pPtr P alP) dP ⋆ _) mS))
      have hmResSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr) (fun _ h => ⟨alRes', h⟩)
        (by framecalc using hmPAt : (WithDom (FmpzMpolySlotCap resPtr alRes') dRes' ⋆ _) mS)
      have hmP := mpolyCtxPtrs_pack (by framecalc using hmResSl :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FlintArenaAt arenaPtr arS ⋆ _) mS)
      exact hQ0 arS dRes' mS harS hExtArS (by framecalc using hmP)

private theorem spoly_nv0_branch
    {ctxPtr poolPtr arenaPtr resPtr gPtr hPtr t1Ptr t2Ptr h0H : BitVec 64}
    {st : PoolState} {ar ar2 : ArenaState} {G H : FmpzMpoly}
    {ltg lth : MpolyTerm} {restG : List MpolyTerm} {alG : Nat}
    {dRes dT1 dT2 dG : BitVec 64 → Prop} {R : Mem 64 → Prop} {mInit : Mem 64}
    {Q post1 post2 : Post [i64]} {X : XPost}
    (hst : st.Wf) (har2 : ar2.Wf) (hExtAr02 : ar.Extends ar2)
    (hnvEq : G.nvars = H.nvars) (hnv64 : G.nvars < 2 ^ 64) (hnv0 : G.nvars = 0)
    (hGt : G.terms = ltg :: restG) (hltgNil : ltg.exp = []) (hlthNil : lth.exp = [])
    (hSpolyDef : mpolySPoly G H =
      mpolySub (gbMulTerm lth.coeff (mpolyExpSub (mpolyExpLcm ltg.exp lth.exp) ltg.exp) G)
        (gbMulTerm ltg.coeff (mpolyExpSub (mpolyExpLcm ltg.exp lth.exp) lth.exp) H))
    (hBiH : BigInt.Denotes st h0H lth.coeff)
    (hmGDom : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar2 ⋆
      WithDom (FmpzMpolySlotCap t1Ptr 0) dT1 ⋆ WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆
      WithDom (FmpzMpolySlot resPtr) dRes ⋆
      WithDom (FmpzMpolyAtCap st gPtr G alG) dG ⋆ FmpzMpolyAt st hPtr H ⋆ R) mInit)
    (hRet0 : ∀ st' ar' dRes' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpzMpolySlot resPtr) dRes' ⋆
       FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintPolyCtxAt ctxPtr st' ar' ⋆
        WithDom (FmpzMpolyAt st' resPtr (mpolySPoly G H)) dRes' ⋆
        FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxAt ctxPtr st' ar' ⋆
        WithDom (FmpzMpolySlot resPtr) dRes' ⋆
        FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' → Q (0#64, ()) m'))
    (hPost1_0 : ∀ m3, Q (0#64, ()) m3 → post1 (0#64, ()) m3)
    (hPost1_1 : ∀ (cPtrG h0G : BitVec 64) (m3 : Mem 64),
      loadVal m3 i64 gPtr = some cPtrG → loadVal m3 i64 cPtrG = some h0G →
      fmpzMpolyMulTermSpec (ctxPtr, t2Ptr, hPtr, h0G, 0#64, ()) m3 post2 X →
      post1 (1#64, ()) m3)
    (hPost2_0 : ∀ m4, Q (0#64, ()) m4 → post2 (0#64, ()) m4)
    (hPost2_1 : ∀ m4,
      fmpzMpolySubCapSpec (ctxPtr, resPtr, t1Ptr, t2Ptr, ()) m4
        (fun r m5 => Q (r.1, ()) m5) X →
      post2 (1#64, ()) m4) :
    fmpzMpolyMulTermSpec (ctxPtr, t1Ptr, gPtr, h0H, 0#64, ()) mInit post1 X := by
  refine ⟨poolPtr, arenaPtr, st, ar2, G, lth.coeff, 0, alG, [], dT1, dG,
    WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
    FmpzMpolyAt st hPtr H ⋆ R,
    hst, har2, hBiH, by simp [hnv0], ?_, ?_⟩
  · simp only [optExpArrayAt, hnv0, ↓reduceIte, sep_emp]; framecalc using hmGDom
  · dsimp only
    intro rc1 st3 ar3 alT1 dT1' m3 hrc1 hst3 hExtSt3 har3 hExtAr3 _
    have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr3
    refine ⟨fun h1m hm3 => ?_, fun h0m hm3 => ?_⟩
    · subst h1m
      simp only [List.map_nil, optExpArrayAt, hnv0, ↓reduceIte, sep_emp] at hm3
      have hmH3 := spoly_at_mono_sep hExtSt3 (by framecalc using hm3 :
        (FmpzMpolyAt st hPtr H ⋆ _) m3)
      have hmGAt3 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmH3 :
        (WithDom (FmpzMpolyAtCap st3 gPtr G alG) dG ⋆ _) m3))
      obtain ⟨cPtrG, _, h0G, _, _, _, hBiG, hldCG, _, hldG0, _, _⟩ :=
        spoly_lead_info hGt (by framecalc using hmGAt3 : (FmpzMpolyAt st3 gPtr G ⋆ _) m3)
      obtain ⟨mH0, mHRest, huH, hdH, hH0, hHRest⟩ := sep_iff.mp (by framecalc using hmGAt3 :
        (FmpzMpolyAt st3 hPtr H ⋆ _) m3)
      obtain ⟨alH, hHCap⟩ := fmpzMpolyAt_to_atCap (hnvEq ▸ hnv64) hH0
      obtain ⟨dH, hmHDom⟩ := withDom_intro
        (sep_iff.mpr ⟨mH0, mHRest, huH, hdH, hHCap, hHRest⟩)
      apply hPost1_1 cPtrG h0G m3 hldCG hldG0
      refine ⟨poolPtr, arenaPtr, st3, ar3, H, ltg.coeff, 0, alH, [], dT2, dH,
        WithDom (FmpzMpolyAtCap st3 t1Ptr (mpolyMulTermSpec G lth.coeff []) alT1) dT1' ⋆
        WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st3 gPtr G ⋆ R,
        hst3, har3, hBiG, by simp [← hnvEq, hnv0], ?_, ?_⟩
      · simp only [optExpArrayAt, ← hnvEq, hnv0, ↓reduceIte, sep_emp]
        framecalc using hmHDom
      · dsimp only
        intro rc2 st4 ar4 alT2 dT2' m4 hrc2 hst4 hExtSt4 har4 hExtAr4 _
        have hExtSt04 := PoolState.Extends.trans hExtSt3 hExtSt4
        have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr4
        refine ⟨fun h2m hm4 => ?_, fun h2z hm4 => ?_⟩
        · subst h2m
          apply hPost2_1
          simp only [List.map_nil, optExpArrayAt, ← hnvEq, hnv0, ↓reduceIte, sep_emp] at hm4
          have hmT14 := withDom_mono_pred (fun _ h => FmpzMpolyAtCap.mono hExtSt4 h)
            (by framecalc using hm4 :
              (WithDom (FmpzMpolyAtCap st3 t1Ptr (mpolyMulTermSpec G lth.coeff []) alT1)
                dT1' ⋆ _) m4)
          have hmG4 := spoly_at_mono_sep hExtSt4 (by framecalc using hmT14 :
            (FmpzMpolyAt st3 gPtr G ⋆ _) m4)
          have hmHAt4 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmG4 :
            (WithDom (FmpzMpolyAtCap st4 hPtr H alH) dH ⋆ _) m4))
          obtain ⟨mR0, mRRest, huR, hdR, ⟨⟨alRes, hRslot⟩, hRdom⟩, hRRest⟩ :=
            sep_iff.mp (by framecalc using hmHAt4 :
              (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m4)
          have hmResCap : (WithDom (FmpzMpolySlotCap resPtr alRes) dRes ⋆ _) m4 :=
            sep_iff.mpr ⟨mR0, mRRest, huR, hdR, ⟨hRslot, hRdom⟩, hRRest⟩
          have hResNe1 : resPtr ≠ t1Ptr :=
            fmpzMpolySlot_at_ne (m := m4) (by
              have h1 := withDom_elim (by framecalc using hmHAt4 :
                (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m4)
              have h2 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
                (WithDom (FmpzMpolyAtCap st4 t1Ptr _ alT1) dT1' ⋆ _) m4))
              framecalc using h2)
          have hResNe2 : resPtr ≠ t2Ptr :=
            fmpzMpolySlot_at_ne (m := m4) (by
              have h1 := withDom_elim (by framecalc using hmHAt4 :
                (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m4)
              have h2 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
                (WithDom (FmpzMpolyAtCap st4 t2Ptr _ alT2) dT2' ⋆ _) m4))
              framecalc using h2)
          have hT1Ne2 : t1Ptr ≠ t2Ptr :=
            fmpzMpolyAt_at_ne (m := m4) (by
              have h1 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmHAt4 :
                (WithDom (FmpzMpolyAtCap st4 t1Ptr _ alT1) dT1' ⋆ _) m4))
              have h2 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
                (WithDom (FmpzMpolyAtCap st4 t2Ptr _ alT2) dT2' ⋆ _) m4))
              framecalc using h2)
          refine ⟨poolPtr, arenaPtr, st4, ar4,
            mpolyMulTermSpec G lth.coeff [], mpolyMulTermSpec H ltg.coeff [],
            alRes, alT1, alT2, dRes, dT1', dT2',
            FmpzMpolyAt st4 gPtr G ⋆ FmpzMpolyAt st4 hPtr H ⋆ R,
            hst4, har4, hnvEq, ?_, ?_⟩
          · simp only [FmpzMpolyBinCapPre, hResNe1, hResNe2, hT1Ne2, ↓reduceIte]
            framecalc using hmResCap
          · intro rcS st5 ar5 alRes5 dRes5 m5 hrcS hst5 hExtSt5 har5 hExtAr5 _
            have hExtSt05 := PoolState.Extends.trans hExtSt04 hExtSt5
            have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr5
            have hSubEq : mpolySub (mpolyMulTermSpec G lth.coeff [])
                (mpolyMulTermSpec H ltg.coeff []) = mpolySPoly G H := by
              rw [hSpolyDef, hltgNil, hlthNil, spoly_mulTerm_eq, spoly_mulTerm_eq]; rfl
            refine ⟨fun h1S hm5 => ?_, fun h0S hm5 => ?_⟩
            · subst h1S
              simp only [FmpzMpolyBinCapPost, FmpzMpolyBinCapRest, hResNe1, hResNe2, hT1Ne2,
                ↓reduceIte, hSubEq] at hm5
              have hmG5 := spoly_at_mono_sep hExtSt5 (by framecalc using hm5 :
                (FmpzMpolyAt st4 gPtr G ⋆ _) m5)
              have hmH5 := spoly_at_mono_sep hExtSt5 (by framecalc using hmG5 :
                (FmpzMpolyAt st4 hPtr H ⋆ _) m5)
              have hmR1 := spoly_retire_withDom (by framecalc using hmH5 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 ar5 ⋆
                  WithDom (FmpzMpolyAtCap st5 t1Ptr _ alT1) dT1' ⋆ _) m5)
              have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 (ar5.retire dT1') ⋆
                  WithDom (FmpzMpolyAtCap st5 t2Ptr _ alT2) dT2' ⋆ _) m5)
              have hmResAt := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_at h)
                (by framecalc using hmR2 :
                  (WithDom (FmpzMpolyAtCap st5 resPtr (mpolySPoly G H) alRes5) dRes5 ⋆ _) m5)
              have hmFin := mpolyCtxPtrs_to_at (by framecalc using hmResAt :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 ((ar5.retire dT1').retire dT2') ⋆ _) m5)
              exact (hQ 1#64 st5 ((ar5.retire dT1').retire dT2') dRes5 m5 (Or.inr rfl)
                hst5 hExtSt05 (ArenaState.Wf.retire (ArenaState.Wf.retire har5))
                (ArenaState.Extends.trans hExtAr05
                  (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                    (ArenaState.Extends.retire _ _)))).1 rfl (by framecalc using hmFin)
            · subst h0S
              simp only [FmpzMpolyBinCapFail, FmpzMpolyBinCapRest, hResNe1, hResNe2, hT1Ne2,
                ↓reduceIte] at hm5
              have hmG5 := spoly_at_mono_sep hExtSt5 (by framecalc using hm5 :
                (FmpzMpolyAt st4 gPtr G ⋆ _) m5)
              have hmH5 := spoly_at_mono_sep hExtSt5 (by framecalc using hmG5 :
                (FmpzMpolyAt st4 hPtr H ⋆ _) m5)
              have hmR1 := spoly_retire_withDom (by framecalc using hmH5 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 ar5 ⋆
                  WithDom (FmpzMpolyAtCap st5 t1Ptr _ alT1) dT1' ⋆ _) m5)
              have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 (ar5.retire dT1') ⋆
                  WithDom (FmpzMpolyAtCap st5 t2Ptr _ alT2) dT2' ⋆ _) m5)
              have hmResSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
                (fun _ h => ⟨alRes5, h⟩) (by framecalc using hmR2 :
                  (WithDom (FmpzMpolySlotCap resPtr alRes5) dRes5 ⋆ _) m5)
              exact hRet0 st5 ((ar5.retire dT1').retire dT2') dRes5 m5 hst5 hExtSt05
                (ArenaState.Wf.retire (ArenaState.Wf.retire har5))
                (ArenaState.Extends.trans hExtAr05
                  (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                    (ArenaState.Extends.retire _ _)))
                (by framecalc using hmResSl)
        · subst h2z
          apply hPost2_0
          simp only [optExpArrayAt, ← hnvEq, hnv0, ↓reduceIte, sep_emp] at hm4
          have hmG4 := spoly_at_mono_sep hExtSt4 (by framecalc using hm4 :
            (FmpzMpolyAt st3 gPtr G ⋆ _) m4)
          have hmHAt4 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmG4 :
            (WithDom (FmpzMpolyAtCap st4 hPtr H alH) dH ⋆ _) m4))
          have hmR1 := spoly_retire_withDom (by framecalc using hmHAt4 :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4 ar4 ⋆
              WithDom (FmpzMpolyAtCap st3 t1Ptr _ alT1) dT1' ⋆ _) m4)
          have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4 (ar4.retire dT1') ⋆
              WithDom (FmpzMpolySlotCap t2Ptr alT2) dT2' ⋆ _) m4)
          exact hRet0 st4 ((ar4.retire dT1').retire dT2') dRes m4 hst4 hExtSt04
            (ArenaState.Wf.retire (ArenaState.Wf.retire har4))
            (ArenaState.Extends.trans hExtAr04
              (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                (ArenaState.Extends.retire _ _)))
            (by framecalc using hmR2)
    · subst h0m
      apply hPost1_0
      simp only [optExpArrayAt, hnv0, ↓reduceIte, sep_emp] at hm3
      have hmH3 := spoly_at_mono_sep hExtSt3 (by framecalc using hm3 :
        (FmpzMpolyAt st hPtr H ⋆ _) m3)
      have hmGAt3 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmH3 :
        (WithDom (FmpzMpolyAtCap st3 gPtr G alG) dG ⋆ _) m3))
      have hmR1 := spoly_retire_withDom (by framecalc using hmGAt3 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
          WithDom (FmpzMpolySlotCap t1Ptr alT1) dT1' ⋆ _) m3)
      have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st3 (ar3.retire dT1') ⋆
          WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆ _) m3)
      exact hRet0 st3 ((ar3.retire dT1').retire dT2) dRes m3 hst3 hExtSt3
        (ArenaState.Wf.retire (ArenaState.Wf.retire har3))
        (ArenaState.Extends.trans hExtAr03
          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
            (ArenaState.Extends.retire _ _)))
        (by framecalc using hmR2)

private theorem spoly_nvpos_mul_sub
    {ctxPtr poolPtr arenaPtr resPtr gPtr hPtr t1Ptr t2Ptr lcmPtr diffPtr h0H1 : BitVec 64}
    {st : PoolState} {ar arD : ArenaState} {G H : FmpzMpoly}
    {ltg lth : MpolyTerm} {restG restH : List MpolyTerm} {alG1 : Nat}
    {diff1Ws : List (BitVec 32)}
    {dRes dT1 dT2 dG1 DpadL DpadD : BitVec 64 → Prop} {R : Mem 64 → Prop} {mSub1 : Mem 64}
    {Q post1 post2 : Post [i64]} {postSub2 : Post []} {X : XPost}
    (hst : st.Wf) (harD : arD.Wf) (hExtAr0D : ar.Extends arD)
    (hnvEq : G.nvars = H.nvars) (hnv64 : G.nvars < 2 ^ 64) (hnvNe0 : G.nvars ≠ 0)
    (hGt : G.terms = ltg :: restG) (hHt : H.terms = lth :: restH)
    (hltgLen : ltg.exp.length = G.nvars) (hlthLen : lth.exp.length = G.nvars)
    (hγLen : (mpolyExpLcm ltg.exp lth.exp).length = G.nvars)
    (hγToNat : ((mpolyExpLcm ltg.exp lth.exp).map (BitVec.ofNat 32)).map BitVec.toNat =
      mpolyExpLcm ltg.exp lth.exp)
    (hlthToNat : (lth.exp.map (BitVec.ofNat 32)).map BitVec.toNat = lth.exp)
    (hD1Len : diff1Ws.length = G.nvars)
    (hD1Eq : diff1Ws.map BitVec.toNat = mpolyExpSub (mpolyExpLcm ltg.exp lth.exp) ltg.exp)
    (hSpolyDef : mpolySPoly G H =
      mpolySub (gbMulTerm lth.coeff (mpolyExpSub (mpolyExpLcm ltg.exp lth.exp) ltg.exp) G)
        (gbMulTerm ltg.coeff (mpolyExpSub (mpolyExpLcm ltg.exp lth.exp) lth.exp) H))
    (hBiH1 : BigInt.Denotes st h0H1 lth.coeff)
    (hRetL : ∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
      es'.length = G.nvars →
      (optExpArrayAt lcmPtr G.nvars es' ⋆ MemDom DpadL ⋆ R') m' →
      ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m')
    (hRetD : ∀ (es' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
      es'.length = G.nvars →
      (optExpArrayAt diffPtr G.nvars es' ⋆ MemDom DpadD ⋆ R') m' →
      ∃ Dfull : BitVec 64 → Prop, (MemDom Dfull ⋆ R') m')
    (hmGDom1 : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st arD ⋆
      optExpArrayAt lcmPtr G.nvars ((mpolyExpLcm ltg.exp lth.exp).map (BitVec.ofNat 32)) ⋆
      MemDom DpadL ⋆ optExpArrayAt diffPtr G.nvars diff1Ws ⋆ MemDom DpadD ⋆
      WithDom (FmpzMpolySlotCap t1Ptr 0) dT1 ⋆ WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆
      WithDom (FmpzMpolySlot resPtr) dRes ⋆
      WithDom (FmpzMpolyAtCap st gPtr G alG1) dG1 ⋆ FmpzMpolyAt st hPtr H ⋆ R) mSub1)
    (hRet0 : ∀ st' ar' dRes' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpzMpolySlot resPtr) dRes' ⋆
       FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRes' : BitVec 64 → Prop)
      (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (FlintPolyCtxAt ctxPtr st' ar' ⋆
        WithDom (FmpzMpolyAt st' resPtr (mpolySPoly G H)) dRes' ⋆
        FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (FlintPolyCtxAt ctxPtr st' ar' ⋆
        WithDom (FmpzMpolySlot resPtr) dRes' ⋆
        FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' → Q (0#64, ()) m'))
    (hPost1_0 : ∀ m3, Q (0#64, ()) m3 → post1 (0#64, ()) m3)
    (hPost1_1 : ∀ (ePtrH3 : BitVec 64) (m3 : Mem 64),
      loadVal m3 i64 (hPtr + 8#64) = some ePtrH3 →
      mpolyExpSubSpec (diffPtr, lcmPtr, ePtrH3, BitVec.ofNat 64 G.nvars, ()) m3 postSub2 X →
      post1 (1#64, ()) m3)
    (hPostSub2 : ∀ (cPtrG3 h0G3 : BitVec 64) (mSub2 : Mem 64),
      loadVal mSub2 i64 gPtr = some cPtrG3 → loadVal mSub2 i64 cPtrG3 = some h0G3 →
      fmpzMpolyMulTermSpec (ctxPtr, t2Ptr, hPtr, h0G3, diffPtr, ()) mSub2 post2 X →
      postSub2 () mSub2)
    (hPost2_0 : ∀ m4, Q (0#64, ()) m4 → post2 (0#64, ()) m4)
    (hPost2_1 : ∀ m4,
      fmpzMpolySubCapSpec (ctxPtr, resPtr, t1Ptr, t2Ptr, ()) m4
        (fun r m5 => Q (r.1, ()) m5) X →
      post2 (1#64, ()) m4) :
    fmpzMpolyMulTermSpec (ctxPtr, t1Ptr, gPtr, h0H1, diffPtr, ()) mSub1 post1 X := by
  let γ := mpolyExpLcm ltg.exp lth.exp
  refine ⟨poolPtr, arenaPtr, st, arD, G, lth.coeff, 0, alG1, diff1Ws, dT1, dG1,
    optExpArrayAt lcmPtr G.nvars (γ.map (BitVec.ofNat 32)) ⋆ MemDom DpadL ⋆ MemDom DpadD ⋆
    WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆
    FmpzMpolyAt st hPtr H ⋆ R,
    hst, harD, hBiH1, hD1Len, by framecalc using hmGDom1, ?_⟩
  dsimp only
  intro rc1 st3 ar3 alT1 dT1' m3 hrc1 hst3 hExtSt3 har3 hExtAr3 _
  have hExtAr03 := ArenaState.Extends.trans hExtAr0D hExtAr3
  have hT1Val : mpolyMulTermSpec G lth.coeff (diff1Ws.map BitVec.toNat) =
      gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) G := by
    rw [hD1Eq, spoly_mulTerm_eq]
  rw [hT1Val]
  have hRetFail4 : ∀ (stF : PoolState) (arF : ArenaState) (P1 P2 : Mem 64 → Prop)
      (D1 D2 : BitVec 64 → Prop) (esD : List (BitVec 32)) (dResF : BitVec 64 → Prop)
      (mF : Mem 64),
      stF.Wf → st.Extends stF → arF.Wf → ar.Extends arF → esD.length = G.nvars →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆
       optExpArrayAt lcmPtr G.nvars (γ.map (BitVec.ofNat 32)) ⋆ MemDom DpadL ⋆
       optExpArrayAt diffPtr G.nvars esD ⋆ MemDom DpadD ⋆
       WithDom P1 D1 ⋆ WithDom P2 D2 ⋆
       WithDom (FmpzMpolySlot resPtr) dResF ⋆
       FmpzMpolyAt stF gPtr G ⋆ FmpzMpolyAt stF hPtr H ⋆ R) mF →
      Q (0#64, ()) mF :=
    fun stF arF P1 P2 D1 D2 esD dResF mF hstF hExtF harF hArF hDL hmF => by
    obtain ⟨DL, hmRL⟩ := hRetL (γ.map (BitVec.ofNat 32)) _ mF (by simp [γ, hγLen])
      (by framecalc using hmF)
    obtain ⟨DD, hmRD⟩ := hRetD esD _ mF hDL (by framecalc using hmRL)
    have hmU := mpolyCtxPtrs_unpack (by framecalc using hmRD :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF arF ⋆ _) mF)
    have hmA1 := arena_absorb_memDom (by framecalc using hmU :
      (FlintArenaAt arenaPtr arF ⋆ MemDom DL ⋆ _) mF)
    have hmA2 := arena_absorb_memDom (by framecalc using hmA1 :
      (FlintArenaAt arenaPtr (arF.retire DL) ⋆ MemDom DD ⋆ _) mF)
    have hmP := mpolyCtxPtrs_pack (by framecalc using hmA2 :
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr stF ⋆
        FlintArenaAt arenaPtr ((arF.retire DL).retire DD) ⋆ _) mF)
    have hmR1 := spoly_retire_withDom (by framecalc using hmP :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF _ ⋆ WithDom P1 D1 ⋆ _) mF)
    have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr stF _ ⋆ WithDom P2 D2 ⋆ _) mF)
    exact hRet0 stF _ dResF mF hstF hExtF
      (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire
        (ArenaState.Wf.retire harF))))
      (ArenaState.Extends.trans hArF
        (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
          (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
            (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
              (ArenaState.Extends.retire _ _)))))
      (by framecalc using hmR2)
  refine ⟨fun h1m hm3 => ?_, fun h0m hm3 => ?_⟩
  · subst h1m
    have hmH3 := spoly_at_mono_sep hExtSt3 (by framecalc using hm3 :
      (FmpzMpolyAt st hPtr H ⋆ _) m3)
    have hmGAt3 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmH3 :
      (WithDom (FmpzMpolyAtCap st3 gPtr G alG1) dG1 ⋆ _) m3))
    obtain ⟨cPtrH3, ePtrH3, h0H3, FexpH3, hlthLen3, hlthU323, hBiH3, _, hldEH3, _,
      hmExpH3, hBackH3⟩ := spoly_lead_info hHt (by framecalc using hmGAt3 :
        (FmpzMpolyAt st3 hPtr H ⋆ _) m3)
    rw [← hnvEq] at hlthLen3 hmExpH3 hBackH3
    apply hPost1_1 ePtrH3 m3 hldEH3
    simp only [optExpArrayAt, hnvNe0, ↓reduceIte] at hmExpH3
    refine ⟨diff1Ws, γ.map (BitVec.ofNat 32), lth.exp.map (BitVec.ofNat 32),
      FexpH3 ⋆ MpolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
      MemDom DpadL ⋆ MemDom DpadD ⋆
      WithDom (FmpzMpolyAtCap st3 t1Ptr (gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) G) alT1)
        dT1' ⋆ WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆
      WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st3 gPtr G ⋆ R,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hD1Len,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64, List.length_map]; exact hγLen,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64, List.length_map]; exact hlthLen3,
      by rw [hγToNat, hlthToNat]
         exact mpolyExpLcm_divides_right ltg.exp lth.exp (hltgLen.trans hlthLen.symm),
      by framecalc using hmExpH3, ?_⟩
    intro diff2Ws mSub2 hD2Len hD2Eq hmSub2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hD2Len
    rw [hγToNat, hlthToNat] at hD2Eq
    have hmHRe2 := (hBackH3 _ mSub2 (by
      simp only [optExpArrayAt, hnvNe0, ↓reduceIte]; framecalc using hmSub2)).1
    obtain ⟨cPtrG3, _, h0G3, _, _, _, hBiG3, hldCG3, _, hldG03, _, _⟩ :=
      spoly_lead_info hGt (by framecalc using hmHRe2 : (FmpzMpolyAt st3 gPtr G ⋆ _) mSub2)
    obtain ⟨mH2, mHRest2, huH2, hdH2, hH2, hHRest2⟩ := sep_iff.mp (by framecalc using hmHRe2 :
      (FmpzMpolyAt st3 hPtr H ⋆ _) mSub2)
    obtain ⟨alH2, hHCap2⟩ := fmpzMpolyAt_to_atCap (hnvEq ▸ hnv64) hH2
    obtain ⟨dH2, hmHDom2⟩ := withDom_intro
      (sep_iff.mpr ⟨mH2, mHRest2, huH2, hdH2, hHCap2, hHRest2⟩)
    apply hPostSub2 cPtrG3 h0G3 mSub2 hldCG3 hldG03
    refine ⟨poolPtr, arenaPtr, st3, ar3, H, ltg.coeff, 0, alH2, diff2Ws, dT2, dH2,
      optExpArrayAt lcmPtr G.nvars (γ.map (BitVec.ofNat 32)) ⋆ MemDom DpadL ⋆ MemDom DpadD ⋆
      WithDom (FmpzMpolyAtCap st3 t1Ptr (gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) G) alT1)
        dT1' ⋆ WithDom (FmpzMpolySlot resPtr) dRes ⋆ FmpzMpolyAt st3 gPtr G ⋆ R,
      hst3, har3, hBiG3, hnvEq ▸ hD2Len,
      by rw [← hnvEq]; simp only [optExpArrayAt, hnvNe0, ↓reduceIte]
         framecalc using hmHDom2, ?_⟩
    dsimp only
    intro rc2 st4 ar4 alT2 dT2' m4 hrc2 hst4 hExtSt4 har4 hExtAr4 _
    have hExtSt04 := PoolState.Extends.trans hExtSt3 hExtSt4
    have hExtAr04 := ArenaState.Extends.trans hExtAr03 hExtAr4
    have hT2Val : mpolyMulTermSpec H ltg.coeff (diff2Ws.map BitVec.toNat) =
        gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) H := by
      rw [hD2Eq, spoly_mulTerm_eq]
    rw [hT2Val]
    refine ⟨fun h2m hm4 => ?_, fun h2z hm4 => ?_⟩
    · subst h2m
      apply hPost2_1
      rw [← hnvEq] at hm4
      have hmT14 := withDom_mono_pred (fun _ h => FmpzMpolyAtCap.mono hExtSt4 h)
        (by framecalc using hm4 :
          (WithDom (FmpzMpolyAtCap st3 t1Ptr _ alT1) dT1' ⋆ _) m4)
      have hmG4 := spoly_at_mono_sep hExtSt4 (by framecalc using hmT14 :
        (FmpzMpolyAt st3 gPtr G ⋆ _) m4)
      have hmHAt4 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmG4 :
        (WithDom (FmpzMpolyAtCap st4 hPtr H alH2) dH2 ⋆ _) m4))
      obtain ⟨mR0, mRRest, huR, hdR, ⟨⟨alRes, hRslot⟩, hRdom⟩, hRRest⟩ :=
        sep_iff.mp (by framecalc using hmHAt4 : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m4)
      have hmResCap : (WithDom (FmpzMpolySlotCap resPtr alRes) dRes ⋆ _) m4 :=
        sep_iff.mpr ⟨mR0, mRRest, huR, hdR, ⟨hRslot, hRdom⟩, hRRest⟩
      have hResNe1 : resPtr ≠ t1Ptr :=
        fmpzMpolySlot_at_ne (m := m4) (by
          have h1 := withDom_elim (by framecalc using hmHAt4 :
            (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m4)
          have h2 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
            (WithDom (FmpzMpolyAtCap st4 t1Ptr _ alT1) dT1' ⋆ _) m4))
          framecalc using h2)
      have hResNe2 : resPtr ≠ t2Ptr :=
        fmpzMpolySlot_at_ne (m := m4) (by
          have h1 := withDom_elim (by framecalc using hmHAt4 :
            (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m4)
          have h2 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
            (WithDom (FmpzMpolyAtCap st4 t2Ptr _ alT2) dT2' ⋆ _) m4))
          framecalc using h2)
      have hT1Ne2 : t1Ptr ≠ t2Ptr :=
        fmpzMpolyAt_at_ne (m := m4) (by
          have h1 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmHAt4 :
            (WithDom (FmpzMpolyAtCap st4 t1Ptr _ alT1) dT1' ⋆ _) m4))
          have h2 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using h1 :
            (WithDom (FmpzMpolyAtCap st4 t2Ptr _ alT2) dT2' ⋆ _) m4))
          framecalc using h2)
      refine ⟨poolPtr, arenaPtr, st4, ar4,
        gbMulTerm lth.coeff (mpolyExpSub γ ltg.exp) G,
        gbMulTerm ltg.coeff (mpolyExpSub γ lth.exp) H,
        alRes, alT1, alT2, dRes, dT1', dT2',
        optExpArrayAt lcmPtr G.nvars (γ.map (BitVec.ofNat 32)) ⋆ MemDom DpadL ⋆
        optExpArrayAt diffPtr G.nvars diff2Ws ⋆ MemDom DpadD ⋆
        FmpzMpolyAt st4 gPtr G ⋆ FmpzMpolyAt st4 hPtr H ⋆ R,
        hst4, har4, hnvEq, ?_, ?_⟩
      · simp only [FmpzMpolyBinCapPre, hResNe1, hResNe2, hT1Ne2, ↓reduceIte]
        framecalc using hmResCap
      · intro rcS st5 ar5 alRes5 dRes5 m5 hrcS hst5 hExtSt5 har5 hExtAr5 _
        have hExtSt05 := PoolState.Extends.trans hExtSt04 hExtSt5
        have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr5
        refine ⟨fun h1S hm5 => ?_, fun h0S hm5 => ?_⟩
        · subst h1S
          simp only [FmpzMpolyBinCapPost, FmpzMpolyBinCapRest, hResNe1, hResNe2, hT1Ne2,
            ↓reduceIte] at hm5
          rw [← hSpolyDef] at hm5
          have hmG5 := spoly_at_mono_sep hExtSt5 (by framecalc using hm5 :
            (FmpzMpolyAt st4 gPtr G ⋆ _) m5)
          have hmH5 := spoly_at_mono_sep hExtSt5 (by framecalc using hmG5 :
            (FmpzMpolyAt st4 hPtr H ⋆ _) m5)
          obtain ⟨DL, hmRL⟩ := hRetL (γ.map (BitVec.ofNat 32)) _ m5 (by simp [γ, hγLen])
            (by framecalc using hmH5)
          obtain ⟨DD, hmRD⟩ := hRetD diff2Ws _ m5 hD2Len (by framecalc using hmRL)
          have hmU := mpolyCtxPtrs_unpack (by framecalc using hmRD :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 ar5 ⋆ _) m5)
          have hmA1 := arena_absorb_memDom (by framecalc using hmU :
            (FlintArenaAt arenaPtr ar5 ⋆ MemDom DL ⋆ _) m5)
          have hmA2 := arena_absorb_memDom (by framecalc using hmA1 :
            (FlintArenaAt arenaPtr (ar5.retire DL) ⋆ MemDom DD ⋆ _) m5)
          have hmP := mpolyCtxPtrs_pack (by framecalc using hmA2 :
            (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
              BiPool.At poolPtr st5 ⋆
              FlintArenaAt arenaPtr ((ar5.retire DL).retire DD) ⋆ _) m5)
          have hmR1 := spoly_retire_withDom (by framecalc using hmP :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 _ ⋆
              WithDom (FmpzMpolyAtCap st5 t1Ptr _ alT1) dT1' ⋆ _) m5)
          have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 _ ⋆
              WithDom (FmpzMpolyAtCap st5 t2Ptr _ alT2) dT2' ⋆ _) m5)
          have hmResAt := withDom_mono_pred (fun _ h => fmpzMpolyAtCap_to_at h)
            (by framecalc using hmR2 :
              (WithDom (FmpzMpolyAtCap st5 resPtr (mpolySPoly G H) alRes5) dRes5 ⋆ _) m5)
          have hmFin := mpolyCtxPtrs_to_at (by framecalc using hmResAt :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st5 _ ⋆ _) m5)
          exact (hQ 1#64 st5 _ dRes5 m5 (Or.inr rfl) hst5 hExtSt05
            (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire
              (ArenaState.Wf.retire har5))))
            (ArenaState.Extends.trans hExtAr05
              (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                  (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                    (ArenaState.Extends.retire _ _)))))).1 rfl (by framecalc using hmFin)
        · subst h0S
          simp only [FmpzMpolyBinCapFail, FmpzMpolyBinCapRest, hResNe1, hResNe2, hT1Ne2,
            ↓reduceIte] at hm5
          have hmG5 := spoly_at_mono_sep hExtSt5 (by framecalc using hm5 :
            (FmpzMpolyAt st4 gPtr G ⋆ _) m5)
          have hmH5 := spoly_at_mono_sep hExtSt5 (by framecalc using hmG5 :
            (FmpzMpolyAt st4 hPtr H ⋆ _) m5)
          have hmResSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
            (fun _ h => ⟨alRes5, h⟩) (by framecalc using hmH5 :
              (WithDom (FmpzMpolySlotCap resPtr alRes5) dRes5 ⋆ _) m5)
          exact hRetFail4 st5 ar5 _ _ dT1' dT2' diff2Ws dRes5 m5 hst5 hExtSt05 har5 hExtAr05
            hD2Len (by framecalc using hmResSl)
    · subst h2z
      apply hPost2_0
      rw [← hnvEq] at hm4
      have hmG4 := spoly_at_mono_sep hExtSt4 (by framecalc using hm4 :
        (FmpzMpolyAt st3 gPtr G ⋆ _) m4)
      have hmHAt4 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmG4 :
        (WithDom (FmpzMpolyAtCap st4 hPtr H alH2) dH2 ⋆ _) m4))
      exact hRetFail4 st4 ar4 _ _ dT1' dT2' diff2Ws dRes m4 hst4 hExtSt04 har4 hExtAr04
        hD2Len (by framecalc using hmHAt4)
  · subst h0m
    apply hPost1_0
    have hmH3 := spoly_at_mono_sep hExtSt3 (by framecalc using hm3 :
      (FmpzMpolyAt st hPtr H ⋆ _) m3)
    have hmGAt3 := spoly_atCap_to_at_sep (withDom_elim (by framecalc using hmH3 :
      (WithDom (FmpzMpolyAtCap st3 gPtr G alG1) dG1 ⋆ _) m3))
    exact hRetFail4 st3 ar3 _ _ dT1' dT2 diff1Ws dRes m3 hst3 hExtSt3 har3 hExtAr03
      hD1Len (by framecalc using hmGAt3)

/-- **WP Soundness of `fmpz_mpoly_spoly` (`<= std3`):**
`fmpz_mpoly_spoly(ctx, res, g, h)` computes the exact integer S-polynomial `mpolySPoly G H`. -/
theorem fmpz_mpoly_spoly_wp (Γ : Env)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hLcm : Γ.Has "mpoly_exp_lcm" mpolyExpLcmSpec)
    (hSubE : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSub : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec) :
    ∀ xs m Q X, fmpzMpolySPolySpec xs m Q X → Func.wp Γ fmpz_mpoly_spoly.body xs m Q X := by
  rintro ⟨ctxPtr, resPtr, gPtr, hPtr, ⟨⟩⟩ m Q X
    ⟨st, ar, G, H, dRes, R, hst, har, hnvEq, hnv56, hm, hQ⟩
  have hnv64 : G.nvars < 2 ^ 64 := by omega
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := mpolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  obtain ⟨hldGnv, hldGlen⟩ := spoly_at_load_nvars_len
    (by framecalc using hmCtx : (FmpzMpolyAt st gPtr G ⋆ _) m)
  obtain ⟨hldHnv, hldHlen⟩ := spoly_at_load_nvars_len
    (by framecalc using hmCtx : (FmpzMpolyAt st hPtr H ⋆ _) m)
  rw [← hnvEq] at hldHnv
  have hRet0 : ∀ st' ar' dRes' m', st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
       WithDom (FmpzMpolySlot resPtr) dRes' ⋆
       FmpzMpolyAt st' gPtr G ⋆ FmpzMpolyAt st' hPtr H ⋆ R) m' →
      Q (0#64, ()) m' := fun st' ar' dRes' m' hst' hExt' har' hAr' hm' => by
    have hAt := mpolyCtxPtrs_to_at (by framecalc using hm' :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆ _) m')
    exact (hQ 0#64 st' ar' dRes' m' (Or.inl rfl) hst' hExt' har' hAr').2 rfl
      (by framecalc using hAt)
  dsimp only [Func.wp, fmpz_mpoly_spoly, fmpz_mpoly_spoly_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 G.nvars, hldGnv, BitVec.ofNat 64 G.nvars, hldHnv, ?_⟩
  fbranch hNvNe hNvEq
  · exact absurd rfl hNvNe
  -- Load `nv = g->nvars` and `g->length`
  refine ⟨BitVec.ofNat 64 G.nvars, hldGnv, BitVec.ofNat 64 G.terms.length, hldGlen, ?_⟩
  fbranch hgZero hgPos
  · -- `g->length == 0` → `fmpz_mpoly_set(ctx->arena, res, g)`
    have hgNil : G.terms = [] := by
      have hlt : G.terms.length < 2 ^ 56 := by
        obtain ⟨_, _, _, _, ⟨_, _, hs, ct, _, _, _, hhsLen, hal, _, _, _⟩, _⟩ :=
          sep_iff.mp (by framecalc using hmCtx : (FmpzMpolyAt st gPtr G ⋆ _) m)
        omega
      have := congrArg BitVec.toNat hgZero
      simp only [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
      exact List.eq_nil_of_length_eq_zero (by rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    have hSpolyZ : mpolySPoly G H = G := by
      cases G with
      | mk gn gts =>
        simp only at hgNil; subst hgNil; rfl
    have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hmCtx :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
    have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      loadVal_cell64 (by framecalc using hmUnp)
    refine ⟨arenaPtr, hldAr, ?_⟩
    refine wp_call_spec hSet ?_; dsimp only [wp, vals, Arg.val]
    exact spoly_zero_set (R1 := FmpzMpolyAt st hPtr H ⋆ R) hst har hnv64
      (by framecalc using hmCtx)
      (fun arS dRes' mS harS hExtArS hmS =>
        (hQ 1#64 st arS dRes' mS (Or.inr rfl) hst (PoolState.Extends.refl st) harS hExtArS).1
          rfl (by rw [hSpolyZ]; framecalc using hmS))
      (fun arS dRes' mS harS hExtArS hmS =>
        hRet0 st arS dRes' mS hst (PoolState.Extends.refl st) harS hExtArS
          (by framecalc using hmS))
  · -- `g->length != 0`: check `h->length == 0`
    refine ⟨BitVec.ofNat 64 H.terms.length, hldHlen, ?_⟩
    fbranch hhZero hhPos
    · -- `h->length == 0` → `fmpz_mpoly_set(ctx->arena, res, h)`
      have hhNil : H.terms = [] := by
        have hlt : H.terms.length < 2 ^ 56 := by
          obtain ⟨_, _, _, _, ⟨_, _, hs, ct, _, _, _, hhsLen, hal, _, _, _⟩, _⟩ :=
            sep_iff.mp (by framecalc using hmCtx : (FmpzMpolyAt st hPtr H ⋆ _) m)
          omega
        have := congrArg BitVec.toNat hhZero
        simp only [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
        exact List.eq_nil_of_length_eq_zero (by rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
      have hSpolyZ : mpolySPoly G H = H := by
        cases H with
        | mk hn hts =>
          simp only at hnvEq hhNil; subst hhNil
          cases G with
          | mk gn gts =>
            simp only at hnvEq; subst hnvEq
            cases gts <;> rfl
      have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hmCtx :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
      have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
        loadVal_cell64 (by framecalc using hmUnp)
      refine ⟨arenaPtr, hldAr, ?_⟩
      refine wp_call_spec hSet ?_; dsimp only [wp, vals, Arg.val]
      exact spoly_zero_set (R1 := FmpzMpolyAt st gPtr G ⋆ R) hst har (hnvEq ▸ hnv64)
        (by framecalc using hmCtx)
        (fun arS dRes' mS harS hExtArS hmS =>
          (hQ 1#64 st arS dRes' mS (Or.inr rfl) hst
            (PoolState.Extends.refl st) harS hExtArS).1
            rfl (by rw [hSpolyZ]; framecalc using hmS))
        (fun arS dRes' mS harS hExtArS hmS =>
          hRet0 st arS dRes' mS hst (PoolState.Extends.refl st) harS hExtArS
            (by framecalc using hmS))
    · -- Both `G` and `H` nonzero: extract leading terms `ltg :: restG` and `lth :: restH`
      cases hGt : G.terms with
      | nil => simp [hGt] at hgPos
      | cons ltg restG =>
      cases hHt : H.terms with
      | nil => simp [hHt] at hhPos
      | cons lth restH =>
      have hSpolyDef : mpolySPoly G H =
          mpolySub (gbMulTerm lth.coeff (mpolyExpSub (mpolyExpLcm ltg.exp lth.exp) ltg.exp) G)
            (gbMulTerm ltg.coeff (mpolyExpSub (mpolyExpLcm ltg.exp lth.exp) lth.exp) H) := by
        unfold mpolySPoly; rw [hGt, hHt]
      have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hmCtx :
        (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
      have hldAr : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
        loadVal_cell64 (by framecalc using hmUnp)
      have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
          else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
      refine ⟨arenaPtr, hldAr, ?_⟩
      -- Alloc `t1` (40B)
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar,
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
        WithDom (FmpzMpolySlot resPtr) dRes ⋆
        FmpzMpolyAt st gPtr G ⋆ FmpzMpolyAt st hPtr H ⋆ R,
        har, by framecalc using hmUnp, ?_⟩
      dsimp only; intro t1Ptr m1 hAlloc1
      rcases hAlloc1 with ⟨rfl, hm1⟩ | ⟨_, ht1Ne, h40t1, har1, hExtAr1, hm1⟩
      · fbranch h1 h2
        · have hmP := mpolyCtxPtrs_pack (by framecalc using hm1 :
            (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
              FlintArenaAt arenaPtr ar ⋆ _) m1)
          exact hRet0 st ar dRes m1 hst (PoolState.Extends.refl st) har
            (ArenaState.Extends.refl ar) (by framecalc using hmP)
        · exact absurd rfl h2
      rw [hal40] at h40t1 har1 hExtAr1 hm1
      fbranch h1 h2
      · exact absurd h1 ht1Ne
      -- Alloc `t2` (40B)
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.bump 40,
        region t1Ptr 40 ⋆
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
        WithDom (FmpzMpolySlot resPtr) dRes ⋆
        FmpzMpolyAt st gPtr G ⋆ FmpzMpolyAt st hPtr H ⋆ R,
        har1, by framecalc using hm1, ?_⟩
      dsimp only; intro t2Ptr m2 hAlloc2
      rcases hAlloc2 with ⟨rfl, hm2⟩ | ⟨_, ht2Ne, h40t2, har2, hExtAr2, hm2⟩
      · fbranch h3 h4
        · have hmP := mpolyCtxPtrs_pack (by framecalc using hm2 :
            (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
              FlintArenaAt arenaPtr (ar.bump 40) ⋆ _) m2)
          obtain ⟨Dt1, hmR⟩ := spoly_retire_region (n := 40) (by decide) (by framecalc using hmP :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.bump 40) ⋆ region t1Ptr 40 ⋆ _) m2)
          exact hRet0 st ((ar.bump 40).retire Dt1) dRes m2 hst (PoolState.Extends.refl st)
            (ArenaState.Wf.retire har1)
            (ArenaState.Extends.trans hExtAr1 (ArenaState.Extends.retire _ _))
            (by framecalc using hmR)
        · exact absurd rfl h4
      rw [hal40] at h40t2 har2 hExtAr2 hm2
      have hExtAr02 := ArenaState.Extends.trans hExtAr1 hExtAr2
      fbranch h3 h4
      · exact absurd h3 ht2Ne
      -- Initialize `t1` and `t2` headers
      obtain ⟨a0, a1, a2, a3, a4, hmT1⟩ := region_to_fmpzMpolyHdr_sep
        (by framecalc using hm2 : (region t1Ptr 40 ⋆ _) m2)
      obtain ⟨b0, b1, b2, b3, b4, hmT12⟩ := region_to_fmpzMpolyHdr_sep
        (by framecalc using hmT1 : (region t2Ptr 40 ⋆ _) m2)
      have hmT12P := mpolyCtxPtrs_pack (m := m2) (by framecalc using hmT12 :
        (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          FlintArenaAt arenaPtr ((ar.bump 40).bump 40) ⋆ _) m2)
      wp_unfold
      obtain ⟨hsA0, hsA1, hsA2, hsA3, hsA4, hsB0, hsB1, hsB2, hsB3, hsB4, dT1, dT2, hmInit⟩ :=
        spoly_init_hdr5_pair (p1 := t1Ptr) (p2 := t2Ptr) (m := m2) hnv64
          (by framecalc using hmT12P)
      refine ⟨hsA0, hsA1, hsA2, hsA3, hsA4, hsB0, hsB1, hsB2, hsB3, hsB4, ?_⟩
      generalize hmInitEq :
        storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
          (storeMem m2 i64 t1Ptr 0#64) i64 (t1Ptr + 8#64) 0#64) i64 (t1Ptr + 16#64) 0#64)
          i64 (t1Ptr + 24#64) 0#64) i64 (t1Ptr + 32#64) (BitVec.ofNat 64 G.nvars))
          i64 t2Ptr 0#64) i64 (t2Ptr + 8#64) 0#64) i64 (t2Ptr + 16#64) 0#64)
          i64 (t2Ptr + 24#64) 0#64) i64 (t2Ptr + 32#64) (BitVec.ofNat 64 G.nvars) = mInit
        at hmInit ⊢
      -- Branch on `nv == 0` vs `nv > 0`
      fbranch hNvZ hNvPos
      · -- `nv == 0`
        have hnv0 : G.nvars = 0 := by
          have := congrArg BitVec.toNat hNvZ
          simp only [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
          rw [Nat.mod_eq_of_lt hnv64] at this; exact this
        have hltgNil : ltg.exp = [] := by
          obtain ⟨_, _, _, _, hlen, _, _, _, _, _, _, _⟩ :=
            spoly_lead_info hGt (by framecalc using hmInit : (FmpzMpolyAt st gPtr G ⋆ _) mInit)
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hlthNil : lth.exp = [] := by
          obtain ⟨_, _, _, _, hlen, _, _, _, _, _, _, _⟩ :=
            spoly_lead_info hHt (by framecalc using hmInit : (FmpzMpolyAt st hPtr H ⋆ _) mInit)
          exact List.eq_nil_of_length_eq_zero (by omega)
        obtain ⟨cPtrH, _, h0H, _, _, _, hBiH, hldCH, _, hldH0, _, _⟩ :=
          spoly_lead_info hHt (by framecalc using hmInit : (FmpzMpolyAt st hPtr H ⋆ _) mInit)
        obtain ⟨mG0, mGRest, huG, hdG, hG0, hGRest⟩ := sep_iff.mp (by framecalc using hmInit :
          (FmpzMpolyAt st gPtr G ⋆ _) mInit)
        obtain ⟨alG, hGCap⟩ := fmpzMpolyAt_to_atCap hnv64 hG0
        obtain ⟨dG, hmGDom⟩ := withDom_intro (sep_iff.mpr ⟨mG0, mGRest, huG, hdG, hGCap, hGRest⟩)
        refine ⟨cPtrH, hldCH, h0H, by simpa using hldH0, ?_⟩
        refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]
        exact spoly_nv0_branch hst har2 hExtAr02 hnvEq hnv64 hnv0 hGt hltgNil hlthNil
          hSpolyDef hBiH (by framecalc using hmGDom) hRet0 hQ
          (fun m3 h0 => by
            fbranch h1z h1nz
            · exact h0
            · exact absurd rfl h1nz)
          (fun cPtrG h0G m3 hldCG hldG0 hMul2 => by
            fbranch h1z h1nz
            · exact absurd h1z (by decide)
            · refine ⟨cPtrG, hldCG, h0G, by dsimp only [lift2]; simpa using hldG0, ?_⟩
              refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]; exact hMul2)
          (fun m4 h0 => by
            fbranch hz2 hnz2
            · exact h0
            · exact absurd rfl hnz2)
          (fun m4 hSubPre => by
            fbranch hz2 hnz2
            · exact absurd hz2 (by decide)
            · refine wp_call_spec hSub ?_; dsimp only [wp, vals, Arg.val]; exact hSubPre)
      · -- `nv > 0`: alloc `lcm_e` and `diff_e`, call `mpoly_exp_lcm`, `mpoly_exp_sub`,
        -- `fmpz_mpoly_mul_term` (t1), `mpoly_exp_sub`, `fmpz_mpoly_mul_term` (t2), `fmpz_mpoly_sub`
        have hnvPos : 0 < G.nvars := by
          have h0 : G.nvars ≠ 0 := fun hz => hNvPos (by rw [hz]; rfl)
          omega
        have hnvNe0 : G.nvars ≠ 0 := Nat.ne_of_gt hnvPos
        have h4nv : (BitVec.ofNat 64 G.nvars * 4).toNat = 4 * G.nvars := by
          simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hBumpEq : ((if (BitVec.ofNat 64 G.nvars * 4).toNat = 0 then 8
            else (BitVec.ofNat 64 G.nvars * 4).toNat) + 7) / 8 * 8 =
            (4 * G.nvars + 7) / 8 * 8 := by
          simp only [h4nv, show 4 * G.nvars ≠ 0 by omega, ↓reduceIte]
        have hBumpEqL : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2)
            (fun x1 x2 => x1 && x2) i64 (BitVec.ofNat 64 G.nvars) 4) = 0 then 8
            else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2)
            i64 (BitVec.ofNat 64 G.nvars) 4)) + 7) / 8 * 8 =
            (4 * G.nvars + 7) / 8 * 8 := by
          dsimp only [lift2]; exact hBumpEq
        -- Unpack `MpolyCtxPtrs` to call `fmpz_mpoly_arena_alloc(arena, nv * 4)` for `lcm_e`
        have hmUnp2 := mpolyCtxPtrs_unpack (by framecalc using hmInit :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ((ar.bump 40).bump 40) ⋆ _) mInit)
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨(ar.bump 40).bump 40,
          cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          WithDom (FmpzMpolySlotCap t1Ptr 0) dT1 ⋆ WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆
          WithDom (FmpzMpolySlot resPtr) dRes ⋆
          FmpzMpolyAt st gPtr G ⋆ FmpzMpolyAt st hPtr H ⋆ R,
          har2, by framecalc using hmUnp2, ?_⟩
        dsimp only; intro lcmPtr mL hAllocL
        rcases hAllocL with ⟨rfl, hmL⟩ | ⟨_, hLcmNe, _, harL, hExtArL, hmL⟩
        · fbranch h1 h2
          · have hmP := mpolyCtxPtrs_pack (by framecalc using hmL :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                FlintArenaAt arenaPtr ((ar.bump 40).bump 40) ⋆ _) mL)
            have hmR1 := spoly_retire_withDom (by framecalc using hmP :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ((ar.bump 40).bump 40) ⋆
                WithDom (FmpzMpolySlotCap t1Ptr 0) dT1 ⋆ _) mL)
            have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (((ar.bump 40).bump 40).retire dT1) ⋆
                WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆ _) mL)
            exact hRet0 st ((((ar.bump 40).bump 40).retire dT1).retire dT2) dRes mL hst
              (PoolState.Extends.refl st) (ArenaState.Wf.retire (ArenaState.Wf.retire har2))
              (ArenaState.Extends.trans hExtAr02
                (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                  (ArenaState.Extends.retire _ _)))
              (by framecalc using hmR2)
          · exact absurd rfl h2
        rw [hBumpEq] at harL hExtArL hmL
        have hExtAr0L := ArenaState.Extends.trans hExtAr02 hExtArL
        fbranch h1 h2
        · exact absurd h1 hLcmNe
        -- Alloc `diff_e` (`nv * 4` bytes)
        refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
        refine ⟨((ar.bump 40).bump 40).bump ((4 * G.nvars + 7) / 8 * 8),
          region lcmPtr ((4 * G.nvars + 7) / 8 * 8) ⋆
          cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
          WithDom (FmpzMpolySlotCap t1Ptr 0) dT1 ⋆ WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆
          WithDom (FmpzMpolySlot resPtr) dRes ⋆
          FmpzMpolyAt st gPtr G ⋆ FmpzMpolyAt st hPtr H ⋆ R,
          harL, by framecalc using hmL, ?_⟩
        dsimp only; intro diffPtr mD hAllocD
        rcases hAllocD with ⟨rfl, hmD⟩ | ⟨_, hDiffNe, _, harD, hExtArD, hmD⟩
        · fbranch h3 h4
          · have hmP := mpolyCtxPtrs_pack (by framecalc using hmD :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                FlintArenaAt arenaPtr (((ar.bump 40).bump 40).bump ((4 * G.nvars + 7) / 8 * 8)) ⋆
                _) mD)
            obtain ⟨Dl, hmRL⟩ := spoly_retire_region (n := (4 * G.nvars + 7) / 8 * 8) (by omega)
              (by framecalc using hmP :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆
                  region lcmPtr ((4 * G.nvars + 7) / 8 * 8) ⋆ _) mD)
            have hmR1 := spoly_retire_withDom (by framecalc using hmRL :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆
                WithDom (FmpzMpolySlotCap t1Ptr 0) dT1 ⋆ _) mD)
            have hmR2 := spoly_retire_withDom (by framecalc using hmR1 :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st _ ⋆
                WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆ _) mD)
            exact hRet0 st _ dRes mD hst (PoolState.Extends.refl st)
              (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire harL)))
              (ArenaState.Extends.trans hExtAr0L
                (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                  (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                    (ArenaState.Extends.retire _ _))))
              (by framecalc using hmR2)
          · exact absurd rfl h4
        rw [hBumpEqL] at harD hExtArD hmD
        have hExtAr0D := ArenaState.Extends.trans hExtAr0L hExtArD
        fbranch h3 h4
        · exact absurd h3 hDiffNe
        -- Split `lcm_e` and `diff_e` regions into `optExpArrayAt` + `MemDom` pad
        obtain ⟨esL0, DpadL, hL0Len, hmL0, hRetL⟩ :=
          spoly_region_to_optExp hnvPos hnv56 (by framecalc using hmD :
            (region lcmPtr ((4 * G.nvars + 7) / 8 * 8) ⋆ _) mD)
        obtain ⟨esD0, DpadD, hD0Len, hmD0, hRetD⟩ :=
          spoly_region_to_optExp hnvPos hnv56 (by framecalc using hmL0 :
            (region diffPtr ((4 * G.nvars + 7) / 8 * 8) ⋆ _) mD)
        have hmDP := mpolyCtxPtrs_pack (by framecalc using hmD0 :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr _ ⋆ _) mD)
        -- Extract leading exponents/coeffs of `G` and `H`
        obtain ⟨cPtrG, ePtrG, h0G, FexpG, hltgLen, hltgU32, hBiG, hldCG, hldEG, hldG0,
          hmExpG, hBackG⟩ := spoly_lead_info hGt (by framecalc using hmDP :
            (FmpzMpolyAt st gPtr G ⋆ _) mD)
        obtain ⟨cPtrH, ePtrH, h0H, FexpH, hlthLen, hlthU32, hBiH, hldCH, hldEH, hldH0,
          hmExpGH, hBackH⟩ := spoly_lead_info hHt (by framecalc using hmExpG :
            (FmpzMpolyAt st hPtr H ⋆ _) mD)
        rw [← hnvEq] at hlthLen hmExpGH hBackH
        -- Step A: `mpoly_exp_lcm(lcm_e, g->exps, h->exps, nv)`
        wp_unfold; refine ⟨ePtrG, hldEG, ePtrH, hldEH, ?_⟩
        refine wp_call_spec hLcm ?_; dsimp only [vals, Arg.val]
        refine ⟨esL0, ltg.exp, lth.exp, _,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hL0Len,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hltgLen,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hlthLen,
          hltgU32, hlthU32,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; framecalc using hmExpGH, ?_⟩
        dsimp only; intro mLcm hmLcm
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hmLcm
        let γ := mpolyExpLcm ltg.exp lth.exp
        have hγLen : γ.length = G.nvars := by
          rw [mpolyExpLcm_length ltg.exp lth.exp (hltgLen.trans hlthLen.symm), hltgLen]
        have hγU32 : ∀ e ∈ γ, e < 2 ^ 32 := by
          have hall : ∀ a b : MpolyExp, (∀ x ∈ a, x < 2 ^ 32) → (∀ y ∈ b, y < 2 ^ 32) →
              ∀ z ∈ mpolyExpLcm a b, z < 2 ^ 32 := by
            intro a b ha hb
            induction a generalizing b with
            | nil => intro z hz; cases b <;> cases hz
            | cons x xs ih =>
              cases b with
              | nil => intro z hz; cases hz
              | cons y ys =>
                intro z hz
                rcases List.mem_cons.mp hz with rfl | htl
                · have hx := ha x (List.Mem.head _)
                  have hy := hb y (List.Mem.head _)
                  exact Nat.max_lt.mpr ⟨hx, hy⟩
                · exact ih ys (fun u hu => ha u (List.Mem.tail _ hu))
                    (fun u hu => hb u (List.Mem.tail _ hu)) z htl
          exact hall ltg.exp lth.exp hltgU32 hlthU32
        have hγToNat : (γ.map (BitVec.ofNat 32)).map BitVec.toNat = γ :=
          map_toNat_ofNat32 γ hγU32
        have hltgToNat : (ltg.exp.map (BitVec.ofNat 32)).map BitVec.toNat = ltg.exp :=
          map_toNat_ofNat32 ltg.exp hltgU32
        have hlthToNat : (lth.exp.map (BitVec.ofNat 32)).map BitVec.toNat = lth.exp :=
          map_toNat_ofNat32 lth.exp hlthU32
        -- Step B: `mpoly_exp_sub(diff_e, lcm_e, g->exps, nv)`
        have hldEG2 : loadVal mLcm i64 (gPtr + 8#64) = some ePtrG :=
          (hBackG _ mLcm (by framecalc using hmLcm)).2 hnvNe0
        wp_unfold; refine ⟨ePtrG, hldEG2, ?_⟩
        simp only [optExpArrayAt, hnvNe0, ↓reduceIte] at hmLcm
        refine wp_call_spec hSubE ?_; dsimp only [vals, Arg.val]
        refine ⟨esD0, γ.map (BitVec.ofNat 32), ltg.exp.map (BitVec.ofNat 32),
          array (t := i32) ePtrH (lth.exp.map (BitVec.ofNat 32)) ⋆ FexpH ⋆ FexpG ⋆
          MpolyCtxPtrs ctxPtr poolPtr arenaPtr st
            ((((ar.bump 40).bump 40).bump ((4 * G.nvars + 7) / 8 * 8)).bump
              ((4 * G.nvars + 7) / 8 * 8)) ⋆
          MemDom DpadD ⋆ MemDom DpadL ⋆
          WithDom (FmpzMpolySlotCap t1Ptr 0) dT1 ⋆ WithDom (FmpzMpolySlotCap t2Ptr 0) dT2 ⋆
          WithDom (FmpzMpolySlot resPtr) dRes ⋆ R,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hD0Len,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64, List.length_map]; exact hγLen,
          by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64, List.length_map]; exact hltgLen,
          by rw [hγToNat, hltgToNat]
             exact mpolyExpLcm_divides_left ltg.exp lth.exp (hltgLen.trans hlthLen.symm),
          by framecalc using hmLcm, ?_⟩
        dsimp only; intro diff1Ws mSub1 hD1Len hD1Eq hmSub1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hD1Len
        rw [hγToNat, hltgToNat] at hD1Eq
        -- Reassemble `G` and `H` from `hmSub1` before calling `fmpz_mpoly_mul_term` for `t1`
        have hmGRe1 := (hBackG _ mSub1 (by
          simp only [optExpArrayAt, hnvNe0, ↓reduceIte]; framecalc using hmSub1)).1
        have hmHRe1 := (hBackH _ mSub1 (by
          simp only [optExpArrayAt, hnvNe0, ↓reduceIte]; framecalc using hmGRe1)).1
        obtain ⟨cPtrH1, _, h0H1, _, _, _, hBiH1, hldCH1, _, hldH01, _, _⟩ :=
          spoly_lead_info hHt (by framecalc using hmHRe1 : (FmpzMpolyAt st hPtr H ⋆ _) mSub1)
        obtain ⟨mG1, mGRest1, huG1, hdG1, hG1, hGRest1⟩ := sep_iff.mp (by framecalc using hmHRe1 :
          (FmpzMpolyAt st gPtr G ⋆ _) mSub1)
        obtain ⟨alG1, hGCap1⟩ := fmpzMpolyAt_to_atCap hnv64 hG1
        obtain ⟨dG1, hmGDom1⟩ := withDom_intro
          (sep_iff.mpr ⟨mG1, mGRest1, huG1, hdG1, hGCap1, hGRest1⟩)
        -- Steps C–F: `mul_term(t1)`, `exp_sub(h)`, `mul_term(t2)`, `sub(res, t1, t2)`
        wp_unfold; refine ⟨cPtrH1, hldCH1, h0H1, by simpa using hldH01, ?_⟩
        refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]
        exact spoly_nvpos_mul_sub hst harD hExtAr0D hnvEq hnv64 hnvNe0 hGt hHt
          hltgLen hlthLen hγLen hγToNat hlthToNat hD1Len hD1Eq hSpolyDef hBiH1
          hRetL hRetD (by simp only [optExpArrayAt, hnvNe0, ↓reduceIte]; framecalc using hmGDom1)
          hRet0 hQ
          (fun m3 h0 => by
            fbranch h1z h1nz
            · exact h0
            · exact absurd rfl h1nz)
          (fun ePtrH3 m3 hldEH3 hSubEPre => by
            fbranch h1z h1nz
            · exact absurd h1z (by decide)
            · wp_unfold; refine ⟨ePtrH3, hldEH3, ?_⟩
              refine wp_call_spec hSubE ?_; dsimp only [vals, Arg.val]; exact hSubEPre)
          (fun cPtrG3 h0G3 mSub2 hldCG3 hldG03 hMul2 => by
            wp_unfold; refine ⟨cPtrG3, hldCG3, h0G3, by simpa using hldG03, ?_⟩
            refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]; exact hMul2)
          (fun m4 h0 => by
            fbranch hz2 hnz2
            · exact h0
            · exact absurd rfl hnz2)
          (fun m4 hSubPre => by
            fbranch hz2 hnz2
            · exact absurd hz2 (by decide)
            · refine wp_call_spec hSub ?_; dsimp only [wp, vals, Arg.val]; exact hSubPre)

#assert_std3 fmpz_mpoly_spoly_wp

end

end LeanQbe.T.Examples.Flint.Proofs
