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
# FrameCalc WP Proof for `fmpz_mpoly_lift_var` (`Flint/Proofs/GroebnerLift.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for:
* `fmpz_mpoly_lift_var_wp`: proves `fmpz_mpoly_lift_var(arena, res, a)` satisfies
  `fmpzMpolyLiftVarSpec` (embeds `A ∈ ℤ[x_0,…,x_{n-1}]` into `ℤ[x_0,…,x_n]` by appending `0`).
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

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs}
    (h : storeOk m t p) (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs}
    (h : storeOk m t p) (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (t := t) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

public section

private theorem liftVar_isCanonical_local (p : FmpzMpoly) (hp : mpolyIsCanonical p) :
    mpolyIsCanonical (mpolyLiftVar p) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
    have h0 := hp.1 t0 ht0
    exact ⟨h0.1, by simp [mpolyLiftVar, mpolyLiftExp, h0.2]⟩
  · have hcmp : ∀ a b : MpolyExp, a.length = b.length →
        mpolyExpCmp (mpolyLiftExp a) (mpolyLiftExp b) = mpolyExpCmp a b := by
      intro a b hlen
      induction a generalizing b with
      | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
      | cons x xs ih =>
        cases b with
        | nil => simp at hlen
        | cons y ys =>
          simp only [mpolyLiftExp, List.cons_append, mpolyExpCmp]
          by_cases h1 : x < y
          · simp [h1]
          · by_cases h2 : y < x
            · simp [h1, h2]
            · simp only [h1, h2, ↓reduceIte]; exact ih ys (Nat.succ.inj hlen)
    have hsort : ∀ ts : List MpolyTerm,
        (∀ t ∈ ts, t.exp.length = p.nvars) → mpolyTermsSorted ts →
        mpolyTermsSorted (ts.map fun t => ⟨t.coeff, mpolyLiftExp t.exp⟩) := by
      intro ts hlen hs
      induction ts with
      | nil => trivial
      | cons a rest ih =>
        cases rest with
        | nil => trivial
        | cons b rest' =>
          simp only [List.map_cons, mpolyTermsSorted] at hs ⊢
          have ha := hlen a (List.Mem.head _)
          have hb := hlen b (List.Mem.tail _ (List.Mem.head _))
          exact ⟨by rw [hcmp a.exp b.exp (ha.trans hb.symm)]; exact hs.1,
            ih (fun t ht => hlen t (List.Mem.tail _ ht)) hs.2⟩
    exact hsort p.terms (fun t ht => (hp.1 t ht).2) hp.2

private theorem liftVar_expsU32 (ts : List MpolyTerm) (h : mpolyExpsU32 ts) :
    mpolyExpsU32 (ts.map fun t => ⟨t.coeff, mpolyLiftExp t.exp⟩) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨t0, ht0, rfl⟩
  intro e he
  simp only [mpolyLiftExp, List.mem_append, List.mem_singleton] at he
  rcases he with he0 | rfl
  · exact h t0 ht0 e he0
  · decide

private theorem encodeExps_length (nv : Nat) (ts : List MpolyTerm)
    (hlen : ∀ t ∈ ts, t.exp.length = nv) :
    (mpolyEncodeExps ts).length = ts.length * nv := by
  induction ts with
  | nil => simp [mpolyEncodeExps]
  | cons t ts ih =>
    simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, hlen t (List.Mem.head _)]
    have hrest := ih (fun t' ht' => hlen t' (List.Mem.tail _ ht'))
    simp only [mpolyEncodeExps] at hrest
    rw [hrest, Nat.succ_mul, Nat.add_comm]

private theorem encodeExps_take_slice (nv : Nat) (ts : List MpolyTerm)
    (hlen : ∀ t ∈ ts, t.exp.length = nv) {i : Nat} (hi : i < ts.length) :
    ((mpolyEncodeExps ts).drop (i * nv)).take nv =
    (ts[i]'hi).exp.map (BitVec.ofNat 32) := by
  induction ts generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons t rest ih =>
    have htLen : t.exp.length = nv := hlen t (List.Mem.head _)
    have h1 : (t.exp.map (BitVec.ofNat 32)).length = nv := by simp [htLen]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, mpolyEncodeExps, List.flatMap_cons,
        List.getElem_cons_zero]
      rw [← h1, List.take_left]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      simp only [mpolyEncodeExps, List.flatMap_cons, List.getElem_cons_succ]
      have hmul : (i' + 1) * nv = nv + i' * nv := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hmul, ← List.drop_drop, ← h1, List.drop_left, h1]
      exact ih (fun t' ht' => hlen t' (List.Mem.tail _ ht')) hi'

private theorem encodeExps_lift_append (ts : List MpolyTerm) (t : MpolyTerm) :
    mpolyEncodeExps ((ts ++ [t]).map fun x => ⟨x.coeff, mpolyLiftExp x.exp⟩) =
    mpolyEncodeExps (ts.map fun x => ⟨x.coeff, mpolyLiftExp x.exp⟩) ++
      (t.exp.map (BitVec.ofNat 32) ++ [0#32]) := by
  induction ts with
  | nil => simp [mpolyEncodeExps, mpolyLiftExp]
  | cons hd tl ih =>
    simp only [List.cons_append, List.map_cons, mpolyEncodeExps, List.flatMap_cons] at ih ⊢
    rw [ih, List.append_assoc]

private theorem array32_slice_split {p : BitVec 64} {es : List (BitVec 32)} {off len : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : off + len ≤ es.length)
    (hm : (array (t := i32) p es ⋆ R) m) :
    (array (t := i32) (p + BitVec.ofNat 64 (4 * off)) ((es.drop off).take len) ⋆
      (array (t := i32) p (es.take off) ⋆
       array (t := i32) (p + BitVec.ofNat 64 (4 * (off + len))) (es.drop (off + len)) ⋆ R)) m ∧
    ∀ (sub' : List (BitVec 32)) (R' : Mem 64 → Prop) (m' : Mem 64),
      sub'.length = len →
      (array (t := i32) (p + BitVec.ofNat 64 (4 * off)) sub' ⋆
       array (t := i32) p (es.take off) ⋆
       array (t := i32) (p + BitVec.ofNat 64 (4 * (off + len))) (es.drop (off + len)) ⋆ R') m' →
      (array (t := i32) p (es.take off ++ sub' ++ es.drop (off + len)) ⋆ R') m' := by
  have heq : es = es.take off ++ (es.drop off).take len ++ es.drop (off + len) := by
    have h1 := (List.take_append_drop off es).symm
    have h2 := (List.take_append_drop len (es.drop off)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc, ← h2]; exact h1
  have htakeLen : (es.take off).length = off := by simp [List.length_take]; omega
  have hextLen : ((es.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  constructor
  · rw [heq] at hm
    have hA1 := array_append (t := i32) (a := p) (xs := es.take off ++ (es.drop off).take len)
      (ys := es.drop (off + len))
    have hA2 := array_append (t := i32) (a := p) (xs := es.take off)
      (ys := (es.drop off).take len)
    rw [show i32.bytes = 4 from rfl, List.length_append, htakeLen, hextLen] at hA1
    rw [show i32.bytes = 4 from rfl, htakeLen] at hA2
    rw [hA1, hA2] at hm
    fperm hm
  · intro sub' R' m' hsubLen hm'
    have hA1 := array_append (t := i32) (a := p) (xs := es.take off ++ sub')
      (ys := es.drop (off + len))
    have hA2 := array_append (t := i32) (a := p) (xs := es.take off) (ys := sub')
    rw [show i32.bytes = 4 from rfl, List.length_append, htakeLen, hsubLen] at hA1
    rw [show i32.bytes = 4 from rfl, htakeLen] at hA2
    rw [hA1, hA2]
    fperm hm'

private theorem take_set_append {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    (xs.set i v).take (i + 1) = xs.take i ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set]; omega
  · intro k h1 h2
    simp only [List.getElem_take]
    by_cases hki : k < i
    · rw [List.getElem_set_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have hkEq : k = i := by simp [List.length_take, List.length_set] at h1; omega
      subst hkEq
      rw [List.getElem_set_self (by rw [List.length_set]; omega),
        List.getElem_append_right (by simp [List.length_take]; omega)]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

/-- **WP Soundness of `fmpz_mpoly_lift_var` (`<= std3`):**
`fmpz_mpoly_lift_var(arena, res, a)` embeds `A ∈ ℤ[x_0,…,x_{n-1}]` into `ℤ[x_0,…,x_n]`. -/
theorem fmpz_mpoly_lift_var_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec) :
    ∀ xs m Q X, fmpzMpolyLiftVarSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_lift_var.body xs m Q X := by
  rintro ⟨arPtr, resPtr, aPtr, ⟨⟩⟩ m Q X ⟨st, ar, A, dRes, R, hst, har, hnv1_64, hm, hQ⟩
  have hnv64 : A.nvars < 2 ^ 64 := by omega
  have hnv1Bv : BitVec.ofNat 64 A.nvars + 1 = BitVec.ofNat 64 (A.nvars + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64, Nat.mod_eq_of_lt hnv1_64]
  -- Unpack `A` and `res` slot
  obtain ⟨mA, mRestA, huA, hdA,
    ⟨cA, eA, hsA, cTailA, eTailA, hCanA, hU32A, hhsLenA, halLtA, heTailLenA, hBiA, hcellsA⟩,
    hRestA⟩ := sep_iff.mp (fperm% hm : (FmpzMpolyAt st aPtr A ⋆ _) m)
  have hlenA_lt : A.terms.length < 2 ^ 56 := by omega
  have hldNv : loadVal m i64 (aPtr + 32#64) = some (BitVec.ofNat 64 A.nvars) := by
    have h0 : (cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
        (cell64 aPtr cA ⋆ cell64 (aPtr + 8#64) eA ⋆
         cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA.length + cTailA.length)) ⋆
         array64 cA (hsA ++ cTailA) ⋆
         array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA))) mA := fperm% hcellsA
    exact loadVal_cell64 (by
      have h1 := sep_iff.mpr ⟨mA, mRestA, huA, hdA, h0, hRestA⟩; fperm h1)
  have hldLen : loadVal m i64 (aPtr + 16#64) = some (BitVec.ofNat 64 A.terms.length) := by
    have h0 : (cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
        (cell64 aPtr cA ⋆ cell64 (aPtr + 8#64) eA ⋆
         cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA.length + cTailA.length)) ⋆
         cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
         array64 cA (hsA ++ cTailA) ⋆
         array (t := i32) eA (mpolyEncodeExps A.terms ++ eTailA))) mA := fperm% hcellsA
    exact loadVal_cell64 (by
      have h1 := sep_iff.mpr ⟨mA, mRestA, huA, hdA, h0, hRestA⟩; fperm h1)
  -- Unpack `WithDom (FmpzMpolySlot resPtr) dRes` and retire its old backing buffers into `ar`
  have hmUnR := withDom_elim (fperm% hm : (WithDom (FmpzMpolySlot resPtr) dRes ⋆ _) m)
  obtain ⟨mR0, mRRest, huR, hdR,
    ⟨alR, cR0, eR0, nvR0, nR0, csR0, esR0, _, _, _, _, hcellsR0⟩, hRRest⟩ :=
    sep_iff.mp (fperm% hmUnR : (FmpzMpolySlot resPtr ⋆ _) m)
  have hmFlat : (cell64 resPtr cR0 ⋆ cell64 (resPtr + 8#64) eR0 ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR0) ⋆
      cell64 (resPtr + 24#64) (BitVec.ofNat 64 alR) ⋆
      cell64 (resPtr + 32#64) nvR0 ⋆
      (array64 cR0 csR0 ⋆ array (t := i32) eR0 esR0) ⋆
      (FlintArenaAt arPtr ar ⋆ FmpzMpolyAt st aPtr A ⋆ R)) m := by
    have h0 := sep_iff.mpr ⟨mR0, mRRest, huR, hdR, hcellsR0, hRRest⟩
    fperm h0
  obtain ⟨dOldBuf, hmBufDom⟩ := withDom_intro (fperm% hmFlat :
    ((array64 cR0 csR0 ⋆ array (t := i32) eR0 esR0) ⋆ _) m)
  have hmRetOld := arena_absorb_memDom (m := m) (by
    have h1 := withDom_toMemDom hmBufDom
    fperm h1)
  let ar0 := ar.retire dOldBuf
  have har0 : ar0.Wf := ArenaState.Wf.retire har
  have hExtAr0 : ar.Extends ar0 := ArenaState.Extends.retire ar dOldBuf
  -- Execute stores: `res->nvars = nv1; res->alloc = 0; res->length = 0;`
  dsimp only [Func.wp, fmpz_mpoly_lift_var, fmpz_mpoly_lift_var_body]
  fsteps_straight; refine wp_ld hldNv ?_; fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
  rw [hnv1Bv]
  obtain ⟨hsNv, hm1⟩ := store_cell64 (a := resPtr + 32#64) (m := m) (BitVec.ofNat 64 (A.nvars + 1))
    (fperm% hmRetOld)
  obtain ⟨hsAl, hm2⟩ := store_cell64 (a := resPtr + 24#64)
    (m := storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1))) 0#64
    (fperm% hm1)
  obtain ⟨hsLn, hm3⟩ := store_cell64 (a := resPtr + 16#64)
    (m := storeMem (storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)))
      i64 (resPtr + 24#64) 0#64) 0#64 (fperm% hm2)
  refine wp_st hsNv ?_; fsteps_straight; refine wp_st_imm hsAl ?_; fsteps_straight
  refine wp_st_imm hsLn ?_; fsteps_straight
  generalize hm3Eq :
    storeMem (storeMem (storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)))
      i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64 = m3 at hm3 ⊢
  fbranch hLenZ hLenNz
  · -- `len == 0` → `A.terms = []`, return `1`
    have hNilA : A.terms = [] := by
      have := congrArg BitVec.toNat hLenZ
      simp only [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at this
      exact List.eq_nil_of_length_eq_zero (by rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    have hLiftZero : mpolyLiftVar A = mpolyZero (A.nvars + 1) := by
      simp [mpolyLiftVar, hNilA, mpolyZero]
    have hAt0 : (FmpzMpolyAt st resPtr (mpolyLiftVar A) ⋆
        (FlintArenaAt arPtr ar0 ⋆ FmpzMpolyAt st aPtr A ⋆ R)) m3 := by
      rw [hLiftZero]
      have h0 : ((cell64 resPtr cR0 ⋆ cell64 (resPtr + 8#64) eR0 ⋆
          cell64 (resPtr + 16#64) (BitVec.ofNat 64 0) ⋆
          cell64 (resPtr + 24#64) (BitVec.ofNat 64 0) ⋆
          cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
          array64 cR0 [] ⋆ array (t := i32) eR0 []) ⋆
          (FlintArenaAt arPtr ar0 ⋆ FmpzMpolyAt st aPtr A ⋆ R)) m3 := by
        simp only [array64, array, sep_emp]; fperm hm3
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
      exact sep_iff.mpr ⟨m1, m2, hu, hd,
        ⟨cR0, eR0, [], [], [], mpolyZero_isCanonical _, by simp [mpolyExpsU32, mpolyZero], rfl,
          by decide, by simp, trivial, by simpa [mpolyZero, mpolyEncodeExps] using h1⟩, h2⟩
    obtain ⟨dNew, hmDomNew⟩ := withDom_intro hAt0
    exact (hQ 1#64 ar0 dNew m3 (Or.inr rfl) har0 hExtAr0).1 rfl (fperm% hmDomNew)
  · -- `len > 0`: pack `FmpzMpolyBufAt` and call `fmpz_mpoly_fit_length(arena, res, len)`
    have hBuf0 : (FmpzMpolyBufAt resPtr (A.nvars + 1) 0 [] [] ⋆
        (FlintArenaAt arPtr ar0 ⋆ FmpzMpolyAt st aPtr A ⋆ R)) m3 := by
      have h0 : ((cell64 resPtr cR0 ⋆ cell64 (resPtr + 8#64) eR0 ⋆
          cell64 (resPtr + 16#64) (BitVec.ofNat 64 0) ⋆
          cell64 (resPtr + 24#64) (BitVec.ofNat 64 0) ⋆
          cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
          array64 cR0 [] ⋆ array (t := i32) eR0 []) ⋆
          (FlintArenaAt arPtr ar0 ⋆ FmpzMpolyAt st aPtr A ⋆ R)) m3 := by
        simp only [array64, array, sep_emp]; fperm hm3
      obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
      exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨cR0, eR0, Nat.le_refl _, by decide, hnv1_64, by simp, h1⟩,
        h2⟩
    obtain ⟨dBuf0, hmBuf0⟩ := withDom_intro hBuf0
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar0, A.nvars + 1, 0, [], [], dBuf0, FmpzMpolyAt st aPtr A ⋆ R,
      har0, fperm% hmBuf0, ?_⟩
    dsimp only; intro rcF ar1 cs1 es1 dFit m4 hrcF har1 hExtAr1 _ _
    have hExtAr01 := ArenaState.Extends.trans hExtAr0 hExtAr1
    refine ⟨fun h1F _ hlenLe _ _ hm4 => ?_, fun h0F _ hm4 => ?_⟩
    · subst h1F
      fbranch hzF hnzF
      · exact absurd hzF (by decide)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlenLe
      -- Unpack `WithDom (FmpzMpolyBufAt resPtr (A.nvars + 1) 0 cs1 es1) dFit` and `A`
      obtain ⟨mR4, mRRest4, huR4, hdR4,
        ⟨⟨cR, eR, _, hcs1Lt, _, hes1Len, hcellsR⟩, hDomR4⟩, hRRest4⟩ :=
        sep_iff.mp (fperm% hm4 :
          (WithDom (FmpzMpolyBufAt resPtr (A.nvars + 1) 0 cs1 es1) dFit ⋆ _) m4)
      have hm4Unp : ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
          cell64 (resPtr + 16#64) (BitVec.ofNat 64 0) ⋆
          cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
          cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
          array64 cR cs1 ⋆ array (t := i32) eR es1) ⋆
          (FlintArenaAt arPtr ar1 ⋆ FmpzMpolyAt st aPtr A ⋆ R)) m4 := by
        have h0 := sep_iff.mpr ⟨mR4, mRRest4, huR4, hdR4, hcellsR, hRRest4⟩
        fperm h0
      -- Unpack `A` once before the loop so `cA4, eA4, hsA4, cTailA4, eTailA4` stay pinned
      obtain ⟨mA4, mARest4, huA4, hdA4,
        ⟨cA4, eA4, hsA4, cTailA4, eTailA4, hCanA4, hU32A4, hhsLenA4, halLtA4, heTailLenA4, hBiA4,
          hcellsA4⟩, hARest4⟩ := sep_iff.mp (fperm% hm4Unp :
            (FmpzMpolyAt st aPtr A ⋆ _) m4)
      have hm4Flat : (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
          cell64 (resPtr + 16#64) (BitVec.ofNat 64 0) ⋆
          cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
          cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
          array64 cR cs1 ⋆ array (t := i32) eR es1 ⋆
          cell64 aPtr cA4 ⋆ cell64 (aPtr + 8#64) eA4 ⋆
          cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
          cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA4.length + cTailA4.length)) ⋆
          cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
          array64 cA4 (hsA4 ++ cTailA4) ⋆
          array (t := i32) eA4 (mpolyEncodeExps A.terms ++ eTailA4) ⋆
          FlintArenaAt arPtr ar1 ⋆ R) m4 := by
        have h0 := sep_iff.mpr ⟨mA4, mARest4, huA4, hdA4, hcellsA4, hARest4⟩
        fperm h0
      have hEncLenA : (mpolyEncodeExps A.terms).length = A.terms.length * A.nvars :=
        encodeExps_length A.nvars A.terms (fun t ht => (hCanA4.1 t ht).2)
      -- Main copy loop over `i < A.terms.length`
      fwhile_vars (μ := fun i => A.terms.length - i.toNat)
        (inv := fun i ml =>
          ∃ (csL : List (BitVec 64)) (esL : List (BitVec 32)),
            i.toNat ≤ A.terms.length ∧
            csL.length = cs1.length ∧ esL.length = cs1.length * (A.nvars + 1) ∧
            csL.take i.toNat = hsA4.take i.toNat ∧
            esL.take (i.toNat * (A.nvars + 1)) =
              mpolyEncodeExps ((A.terms.take i.toNat).map fun t => ⟨t.coeff, mpolyLiftExp t.exp⟩) ∧
            (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
             cell64 (resPtr + 16#64) (BitVec.ofNat 64 0) ⋆
             cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
             cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
             array64 cR csL ⋆ array (t := i32) eR esL ⋆
             cell64 aPtr cA4 ⋆ cell64 (aPtr + 8#64) eA4 ⋆
             cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
             cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA4.length + cTailA4.length)) ⋆
             cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
             array64 cA4 (hsA4 ++ cTailA4) ⋆
             array (t := i32) eA4 (mpolyEncodeExps A.terms ++ eTailA4) ⋆
             FlintArenaAt arPtr ar1 ⋆ R) ml)
      · rintro ⟨csL, esL, hiLe, hcsLlen, hesLlen, hcsPref, hesPref, hml⟩
        fbranch hiLt hiGe
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hiLt
          have hiA : i.toNat < A.terms.length := hiLt
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hldCR : loadVal ml i64 resPtr = some cR := loadVal_cell64 (fperm% hml)
          have hldCA : loadVal ml i64 aPtr = some cA4 := loadVal_cell64 (fperm% hml)
          have hldAi : loadVal ml i64 (cA4 + i * 8#64) = some (hsA4[i.toNat]'(by omega)) := by
            have h0 := array64_load_idx_mp (i := i) (by simp [List.length_append]; omega)
              (fperm% hml : (array64 cA4 (hsA4 ++ cTailA4) ⋆ _) ml)
            rwa [List.getElem_append_left (by omega)] at h0
          obtain ⟨hstCi, hml1⟩ := array64_store_idx_mp (i := i) (v := hsA4[i.toNat]'(by omega))
            (by omega) (fperm% hml : (array64 cR csL ⋆ _) ml)
          let csL1 := csL.set i.toNat (hsA4[i.toNat]'(by omega))
          have hcsL1Len : csL1.length = cs1.length := by simp [csL1, hcsLlen]
          have hcsL1Pref : csL1.take (i.toNat + 1) = hsA4.take (i.toNat + 1) := by
            rw [take_set_append csL i.toNat _ (by omega), hcsPref,
              List.take_succ_eq_append_getElem (by omega)]
          fsteps_straight; refine wp_ld hldCR ?_; fsteps_straight; refine wp_ld hldCA ?_
          fsteps_straight; refine wp_ld hldAi ?_; fsteps_straight; refine wp_st hstCi ?_
          fsteps_straight
          generalize hml1Eq :
            storeMem ml i64 (cR + i * 8#64) (hsA4[i.toNat]'(by omega)) = ml1 at hml1 ⊢
          intro Js hJs
          have hAfterCopy : ∀ (esL1 : List (BitVec 32)) (ml2 : Mem 64),
              esL1.length = cs1.length * (A.nvars + 1) →
              esL1.take (i.toNat * (A.nvars + 1) + A.nvars) =
                mpolyEncodeExps ((A.terms.take i.toNat).map fun t => ⟨t.coeff, mpolyLiftExp t.exp⟩)
                  ++ (A.terms[i.toNat]'hiA).exp.map (BitVec.ofNat 32) →
              (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 0) ⋆
               cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
               cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
               array64 cR csL1 ⋆ array (t := i32) eR esL1 ⋆
               cell64 aPtr cA4 ⋆ cell64 (aPtr + 8#64) eA4 ⋆
               cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
               cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA4.length + cTailA4.length)) ⋆
               cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
               array64 cA4 (hsA4 ++ cTailA4) ⋆
               array (t := i32) eA4 (mpolyEncodeExps A.terms ++ eTailA4) ⋆
               FlintArenaAt arPtr ar1 ⋆ R) ml2 →
              Js.1 () ml2 := fun esL1 ml2 hesL1Len hesL1Pref hml2 => by
            apply hJs.1 () ml2
            have hldER : loadVal ml2 i64 (resPtr + 8#64) = some eR :=
              loadVal_cell64 (fperm% hml2)
            let offZ := i.toNat * (A.nvars + 1) + A.nvars
            have hoffZLt : offZ + 1 ≤ esL1.length := by
              rw [hesL1Len]
              have hle1 : (i.toNat + 1) * (A.nvars + 1) ≤ cs1.length * (A.nvars + 1) :=
                Nat.mul_le_mul_right (A.nvars + 1) (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hle1; omega
            have hZSp := array32_slice_split (p := eR) (es := esL1) (off := offZ) (len := 1)
              hoffZLt (fperm% hml2 : (array (t := i32) eR esL1 ⋆ _) ml2)
            have hSubLen : ((esL1.drop offZ).take 1).length = 1 := by
              simp [List.length_take, List.length_drop]; omega
            obtain ⟨hstZ, hml3⟩ := array32_store_idx (i := 0#64) (v := 0#32)
              (by rw [hSubLen]; decide) hZSp.1
            have hZAddr :
                eR + (i * BitVec.ofNat 64 (A.nvars + 1) + BitVec.ofNat 64 A.nvars) * 4 =
                eR + BitVec.ofNat 64 (4 * offZ) + 0#64 * 4#64 := by
              simp only [offZ, BitVec.ofNat_mul, BitVec.ofNat_add, BitVec.ofNat_toNat,
                BitVec.setWidth_eq, BitVec.zero_mul, BitVec.add_zero]
              rw [BitVec.mul_comm 4#64]; rfl
            fsteps_straight; refine wp_ld hldER ?_; fsteps_straight
            rw [hZAddr]; refine wp_st_imm hstZ ?_; fsteps_straight
            have hReZ := hZSp.2 (((esL1.drop offZ).take 1).set 0 0#32) _
              (storeMem ml2 i32 (eR + BitVec.ofNat 64 (4 * offZ) + 0#64 * 4#64) 0#32)
              (by simp [hSubLen]) (fperm% hml3)
            have hSetSingle : ((esL1.drop offZ).take 1).set 0 0#32 = [0#32] := by
              cases h : (esL1.drop offZ).take 1 with
              | nil => simp [h] at hSubLen
              | cons x xs =>
                cases xs with
                | nil => rfl
                | cons _ _ => simp [h] at hSubLen
            rw [hSetSingle] at hReZ
            let esL2 := esL1.take offZ ++ [0#32] ++ esL1.drop (offZ + 1)
            refine hBack (i + 1#64) _ (by omega)
              ⟨csL1, esL2, by omega, hcsL1Len, ?_, by rw [hi1]; exact hcsL1Pref, ?_, fperm% hReZ⟩
            · simp only [esL2, List.length_append, List.length_take, List.length_cons,
                List.length_nil, List.length_drop, hesL1Len]
              omega
            · rw [hi1, show (i.toNat + 1) * (A.nvars + 1) = offZ + 1 by
                  simp only [offZ]; rw [Nat.add_mul, Nat.one_mul]; omega]
              have hPL : (esL1.take offZ ++ [0#32]).length = offZ + 1 := by
                simp [List.length_take]; omega
              simp only [esL2]
              rw [← hPL, List.take_left]
              simp only [offZ, hesL1Pref, List.take_succ_eq_append_getElem hiA,
                encodeExps_lift_append, List.append_assoc]
          by_cases hnv0 : A.nvars = 0
          · fbranch hP hZ
            · simp only [hnv0, BitVec.toNat_ofNat] at hP
              have h0z : (0 : BitVec 64).toNat = 0 := rfl; omega
            refine hAfterCopy esL ml1 hesLlen ?_ (fperm% hml1)
            have htNil : (A.terms[i.toNat]'hiA).exp = [] :=
              List.eq_nil_of_length_eq_zero ((hCanA4.1 _ (List.getElem_mem hiA)).2.trans hnv0)
            simpa [hnv0, htNil] using hesPref
          · have hnvPos : 0 < A.nvars := Nat.pos_of_ne_zero hnv0
            fbranch hP hZ
            · have hldER1 : loadVal ml1 i64 (resPtr + 8#64) = some eR :=
                loadVal_cell64 (fperm% hml1)
              have hldEA1 : loadVal ml1 i64 (aPtr + 8#64) = some eA4 :=
                loadVal_cell64 (fperm% hml1)
              fsteps_straight; refine wp_ld hldER1 ?_; fsteps_straight
              refine wp_ld hldEA1 ?_; fsteps_straight
              have hDstSp := array32_slice_split (p := eR) (es := esL)
                (off := i.toNat * (A.nvars + 1)) (len := A.nvars)
                (by rw [hesLlen]
                    have hle1 : (i.toNat + 1) * (A.nvars + 1) ≤ cs1.length * (A.nvars + 1) :=
                      Nat.mul_le_mul_right (A.nvars + 1) (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hle1; omega)
                (fperm% hml1 : (array (t := i32) eR esL ⋆ _) ml1)
              have hDst1 := hDstSp.1
              have hSrcSp := array32_slice_split (p := eA4)
                (es := mpolyEncodeExps A.terms ++ eTailA4)
                (off := i.toNat * A.nvars) (len := A.nvars)
                (by rw [List.length_append, hEncLenA]
                    have hle1 : (i.toNat + 1) * A.nvars ≤ A.terms.length * A.nvars :=
                      Nat.mul_le_mul_right A.nvars (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hle1; omega)
                (fperm% hDst1 :
                  (array (t := i32) eA4 (mpolyEncodeExps A.terms ++ eTailA4) ⋆ _) ml1)
              have hSrcEq : ((mpolyEncodeExps A.terms ++ eTailA4).drop
                  (i.toNat * A.nvars)).take A.nvars =
                  (A.terms[i.toNat]'hiA).exp.map (BitVec.ofNat 32) := by
                rw [List.drop_append_of_le_length (by
                    rw [hEncLenA]; exact Nat.mul_le_mul_right A.nvars (by omega)),
                  List.take_append_of_le_length (by
                    rw [List.length_drop, hEncLenA]
                    have hle1 : (i.toNat + 1) * A.nvars ≤ A.terms.length * A.nvars :=
                      Nat.mul_le_mul_right A.nvars (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hle1; omega)]
                exact encodeExps_take_slice A.nvars A.terms (fun t ht => (hCanA4.1 t ht).2) hiA
              have hDstAddr : eR + i * BitVec.ofNat 64 (A.nvars + 1) * 4 =
                  eR + BitVec.ofNat 64 (4 * (i.toNat * (A.nvars + 1))) := by
                simp only [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                rw [BitVec.mul_comm 4#64]; rfl
              have hSrcAddr : eA4 + i * BitVec.ofNat 64 A.nvars * 4 =
                  eA4 + BitVec.ofNat 64 (4 * (i.toNat * A.nvars)) := by
                simp only [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                rw [BitVec.mul_comm 4#64]; rfl
              rw [hDstAddr, hSrcAddr]
              have hSrc1 := hSrcSp.1
              let srcSlice := ((mpolyEncodeExps A.terms ++ eTailA4).drop
                (i.toNat * A.nvars)).take A.nvars
              have hSrcSliceLen : srcSlice.length = A.nvars := by
                simp only [srcSlice, hSrcEq, List.length_map]
                exact (hCanA4.1 _ (List.getElem_mem hiA)).2
              refine wp_call_spec hExpCopy ?_; dsimp only [vals, Arg.val]
              refine Or.inl ⟨(esL.drop (i.toNat * (A.nvars + 1))).take A.nvars, srcSlice, _,
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64, List.length_take,
                   List.length_drop, hesLlen]
                   have hle1 : (i.toNat + 1) * (A.nvars + 1) ≤ cs1.length * (A.nvars + 1) :=
                     Nat.mul_le_mul_right (A.nvars + 1) (by omega)
                   rw [Nat.add_mul, Nat.one_mul] at hle1; omega,
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64]; exact hSrcSliceLen,
                fperm% hSrc1, ?_⟩
              dsimp only; intro ml2 hml2
              have hReA := hSrcSp.2 srcSlice _ ml2 hSrcSliceLen (fperm% hml2)
              have hSrcId : (mpolyEncodeExps A.terms ++ eTailA4).take (i.toNat * A.nvars) ++
                  srcSlice ++
                  (mpolyEncodeExps A.terms ++ eTailA4).drop (i.toNat * A.nvars + A.nvars) =
                  mpolyEncodeExps A.terms ++ eTailA4 := by
                simp only [srcSlice]
                have h2 := (List.take_append_drop A.nvars
                  ((mpolyEncodeExps A.terms ++ eTailA4).drop (i.toNat * A.nvars))).symm
                rw [List.drop_drop] at h2
                rw [List.append_assoc, ← h2, List.take_append_drop]
              rw [hSrcId] at hReA
              have hReR := hDstSp.2 srcSlice _ ml2 hSrcSliceLen (fperm% hReA)
              simp only [srcSlice, hSrcEq] at hReR
              let esL1 := esL.take (i.toNat * (A.nvars + 1)) ++
                (A.terms[i.toNat]'hiA).exp.map (BitVec.ofNat 32) ++
                esL.drop (i.toNat * (A.nvars + 1) + A.nvars)
              refine hAfterCopy esL1 ml2 ?_ ?_ (fperm% hReR)
              · simp only [esL1, List.length_append, List.length_take, List.length_map,
                  List.length_drop, (hCanA4.1 _ (List.getElem_mem hiA)).2, hesLlen]
                have hle1 : (i.toNat + 1) * (A.nvars + 1) ≤ cs1.length * (A.nvars + 1) :=
                  Nat.mul_le_mul_right (A.nvars + 1) (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hle1; omega
              · have hPrefLen : (esL.take (i.toNat * (A.nvars + 1)) ++
                    (A.terms[i.toNat]'hiA).exp.map (BitVec.ofNat 32)).length =
                    i.toNat * (A.nvars + 1) + A.nvars := by
                  simp only [List.length_append, List.length_take, List.length_map,
                    (hCanA4.1 _ (List.getElem_mem hiA)).2, hesLlen]
                  have hle1 : (i.toNat + 1) * (A.nvars + 1) ≤ cs1.length * (A.nvars + 1) :=
                    Nat.mul_le_mul_right (A.nvars + 1) (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hle1; omega
                simp only [esL1, ← hPrefLen, List.take_left, hesPref]
            · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv64] at hZ
              have h0z : (0 : BitVec 64).toNat = 0 := rfl; omega
        · -- Loop done (`i = A.terms.length`): store `res->length = len`, pack `FmpzMpolyAt`
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hiGe
          have hiEq : i.toNat = A.terms.length := by omega
          have hhsAll : hsA4.take A.terms.length = hsA4 :=
            List.take_of_length_le (by omega)
          rw [hiEq, hhsAll] at hcsPref
          rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hesPref
          obtain ⟨hstLen, hmlFin⟩ := store_cell64 (a := resPtr + 16#64) (m := ml)
            (BitVec.ofNat 64 A.terms.length) (fperm% hml)
          fsteps_straight; refine wp_st hstLen ?_; fsteps_straight
          generalize hmlFinEq :
            storeMem ml i64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) = mlFin at hmlFin ⊢
          have hAback : (FmpzMpolyAt st aPtr A ⋆
              (cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
               cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
               cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
               array64 cR csL ⋆ array (t := i32) eR esL ⋆
               FlintArenaAt arPtr ar1 ⋆ R)) mlFin := by
            obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (fperm% hmlFin :
              ((cell64 aPtr cA4 ⋆ cell64 (aPtr + 8#64) eA4 ⋆
                cell64 (aPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                cell64 (aPtr + 24#64) (BitVec.ofNat 64 (hsA4.length + cTailA4.length)) ⋆
                cell64 (aPtr + 32#64) (BitVec.ofNat 64 A.nvars) ⋆
                array64 cA4 (hsA4 ++ cTailA4) ⋆
                array (t := i32) eA4 (mpolyEncodeExps A.terms ++ eTailA4)) ⋆ _) mlFin)
            exact sep_iff.mpr ⟨m1, m2, hu, hd,
              ⟨cA4, eA4, hsA4, cTailA4, eTailA4, hCanA4, hU32A4, hhsLenA4, halLtA4, heTailLenA4,
                hBiA4, h1⟩, fperm% h2⟩
          have hResAt : (FmpzMpolyAt st resPtr (mpolyLiftVar A) ⋆
              (FlintArenaAt arPtr ar1 ⋆ FmpzMpolyAt st aPtr A ⋆ R)) mlFin := by
            have hcsSplit : csL = hsA4 ++ csL.drop A.terms.length := by
              rw [← hcsPref, List.take_append_drop]
            have hesSplit : esL = mpolyEncodeExps (mpolyLiftVar A).terms ++
                esL.drop (A.terms.length * (A.nvars + 1)) := by
              simp only [mpolyLiftVar]; rw [← hesPref, List.take_append_drop]
            obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (fperm% hAback :
              ((cell64 resPtr cR ⋆ cell64 (resPtr + 8#64) eR ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 A.terms.length) ⋆
                cell64 (resPtr + 24#64) (BitVec.ofNat 64 cs1.length) ⋆
                cell64 (resPtr + 32#64) (BitVec.ofNat 64 (A.nvars + 1)) ⋆
                array64 cR csL ⋆ array (t := i32) eR esL) ⋆
                (FlintArenaAt arPtr ar1 ⋆ FmpzMpolyAt st aPtr A ⋆ R)) mlFin)
            rw [hcsSplit, hesSplit] at h1
            have hBiL : BigIntListDenotes st hsA4
                ((mpolyLiftVar A).terms.map fun t => t.coeff) := by
              have hmap : ((mpolyLiftVar A).terms.map fun t => t.coeff) =
                  (A.terms.map fun t => t.coeff) := by simp [mpolyLiftVar]
              rw [hmap]; exact hBiA4
            have hLenEq : hsA4.length + (csL.drop A.terms.length).length = cs1.length := by
              simp [List.length_drop, hhsLenA4, hcsLlen]; omega
            refine sep_iff.mpr ⟨m1, m2, hu, hd,
              ⟨cR, eR, hsA4, csL.drop A.terms.length, esL.drop (A.terms.length * (A.nvars + 1)),
                liftVar_isCanonical_local A hCanA4, liftVar_expsU32 A.terms hU32A4,
                by simp [mpolyLiftVar, hhsLenA4], by omega,
                by simp [List.length_drop, hesLlen, hcsLlen, mpolyLiftVar]
                   have hsub : cs1.length * (A.nvars + 1) - A.terms.length * (A.nvars + 1) =
                       (cs1.length - A.terms.length) * (A.nvars + 1) :=
                     (Nat.mul_sub_right_distrib cs1.length A.terms.length (A.nvars + 1)).symm
                   exact hsub,
                hBiL, by simp only [mpolyLiftVar, List.length_map, hLenEq]; exact h1⟩, h2⟩
          obtain ⟨dNew, hmNew⟩ := withDom_intro hResAt
          exact (hQ 1#64 ar1 dNew _ (Or.inr rfl) har1 hExtAr01).1 rfl (fperm% hmNew)
      · fsteps_straight
        refine hJ 0#64 m4 ⟨cs1, es1, Nat.zero_le _, rfl, hes1Len, by simp,
          by simp [mpolyEncodeExps], fperm% hm4Flat⟩
    · subst h0F
      fbranch hzF hnzF
      · have hmSl := withDom_mono_pred (P' := FmpzMpolySlot resPtr)
          (fun _ h => ⟨0, fmpzMpolySlotCapNv_to_slotCap ⟨0, [], [], rfl, h⟩⟩)
          (fperm% hm4 :
            (WithDom (FmpzMpolyBufAt resPtr (A.nvars + 1) 0 [] []) dBuf0 ⋆ _) m4)
        exact (hQ 0#64 ar1 dBuf0 m4 (Or.inl rfl) har1 hExtAr01).2 rfl (fperm% hmSl)
      · exact absurd rfl hnzF

#assert_std3 fmpz_mpoly_lift_var_wp

end

end LeanQbe.T.Examples.Flint.Proofs
