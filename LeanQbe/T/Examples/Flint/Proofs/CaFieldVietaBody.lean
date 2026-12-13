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
import LeanQbe.T.Examples.Flint.Proofs.CaFieldOps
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
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldVietaMath

/-!
# Vieta Heap & Commit Helpers (`Flint/Proofs/CaFieldVietaBody.lean`)

Heap, retire, store, and entry-unpack helpers factored out of `CaFieldVieta.lean`.
-/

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

public section

/-! ## 3. Vieta Helper Lemmas (Scaled Eval, Monomials, Array Splits & Retire) -/

theorem vieta_evalZPoly_scaled (P : FmpqPoly) (qs : FmpzPoly) (D : Int) (n : Nat)
    (hPlen : P.length = n + 1) (hqlen : qs.length = n + 1)
    (hqEq : ∀ d, d ≤ n → CComplex.ofRat (qs.getD (n - d) 0 : Rat) =
      CComplex.ofRat (((D ^ d : Int) : Rat) * P.getD (n - d) 0))
    (z : CComplex) :
    evalZPolyC qs (CComplex.ofRat (D : Rat) * z) =
      caComplexPow (CComplex.ofRat (D : Rat)) n * evalQPolyC P z := by
  have hpowD : ∀ k : Nat,
    caComplexPow (CComplex.ofRat (D : Rat)) k = CComplex.ofRat ((D ^ k : Int) : Rat) := by
    intro k; induction k with
    | zero =>
      simp only
        [caComplexPow, Int.pow_zero, Rat.intCast_one]; exact CComplex.ext CReal.ofRat_one.symm rfl
    | succ k' ih =>
      simp only [caComplexPow, Int.pow_succ, Rat.intCast_mul]
      change caComplexPow (CComplex.ofRat (D : Rat)) k' * CComplex.ofRat (D : Rat) = _
      rw [ih]; exact (CComplex.ofRat_mul ((D ^ k' : Int) : Rat) (D : Rat)).symm
  have hpowMul : ∀ (a b : CComplex) (k : Nat),
      caComplexPow (a * b) k = caComplexPow a k * caComplexPow b k := by
    intro a b k; induction k with
    | zero => simp only [caComplexPow]; change (1 : CComplex) = 1 * 1; grind
    | succ k' ih =>
      simp only [caComplexPow]
      change caComplexPow (a * b) k' * (a * b) = (caComplexPow a k' * a) * (caComplexPow b k' * b)
      rw [ih]; grind
  have hpowAdd : ∀ (a : CComplex) (k1 k2 : Nat),
      caComplexPow a (k1 + k2) = caComplexPow a k1 * caComplexPow a k2 := by
    intro a k1 k2; induction k2 with
    | zero => simp only [Nat.add_zero, caComplexPow]; change caComplexPow a k1 = _ * 1; grind
    | succ k2' ih =>
      rw [← Nat.add_assoc]; simp only [caComplexPow]
      change caComplexPow a (k1 + k2') * a = caComplexPow a k1 * (caComplexPow a k2' * a)
      rw [ih]; grind
  rw [evalZPolyC_eq_cSum, hqlen, ← evalCPolyV_ofQPoly, evalCPolyV_eq_cSum, List.length_map, hPlen,
      cSum_mul_left]
  apply cSum_congr; intro i hi
  have hdi : n - (n - i) = i := by omega
  have hqi := hqEq (n - i) (by omega)
  rw [hdi] at hqi
  have hmapP : (P.map CComplex.ofRat).getD i (0, 0) = CComplex.ofRat (P.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < P.length), Option.map_some, Option.getD_some]
  rw [hqi, CComplex.ofRat_mul, ← hpowD (n - i), hpowMul, hmapP]
  have hpowN : caComplexPow (CComplex.ofRat (D : Rat)) n =
      caComplexPow (CComplex.ofRat (D : Rat)) (n - i) * caComplexPow (CComplex.ofRat (D : Rat)) i :=
        by
    have hadd := hpowAdd (CComplex.ofRat (D : Rat)) (n - i) i
    rw [show n - i + i = n by omega] at hadd; exact hadd
  rw [hpowN]
  change (caComplexPow (CComplex.ofRat (D : Rat)) (n - i) * CComplex.ofRat (P.getD i 0)) *
    (caComplexPow (CComplex.ofRat (D : Rat)) i * caComplexPow z i) =
    (caComplexPow (CComplex.ofRat (D : Rat)) (n - i) * caComplexPow (CComplex.ofRat (D : Rat)) i) *
    (CComplex.ofRat (P.getD i 0) * caComplexPow z i)
  grind

theorem vieta_eXs_nodup {cs : CaCtxState} {eXs : List (BitVec 64)} {rs : List CComplex}
    {n : Nat} (heLen : eXs.length = n)
    (hRoots : ∀ i, i < n → ∃ e : CaExtEntry, cs.exts[(eXs.getD i 0#64).toNat]? = some e ∧
      e.kind.denote = rs.getD i (0, 0))
    (hDist : ∀ i j, i < j → j < n → rs.getD i (0, 0) ≠ rs.getD j (0, 0)) :
    (eXs.map BitVec.toNat).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.length_map, heLen] at hi hj
  simp only [List.getElem_map] at heq
  have hge : ∀ k (hk : k < eXs.length), eXs[k]'hk = eXs.getD k 0#64 := fun k hk => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [hge i (by omega), hge j (by omega)] at heq
  obtain ⟨ei, hei, hri⟩ := hRoots i (by omega)
  obtain ⟨ej, hej, hrj⟩ := hRoots j (by omega)
  rw [heq] at hei
  have heEq := Option.some.inj (hei.symm.trans hej); subst heEq
  exact hDist i j hij hj (hri.symm.trans hrj)

theorem vieta_evalMonomial_zero (v : Nat → CComplex) :
    ∀ (i k : Nat), evalMonomialCAux v i (List.replicate k 0) = (1, 0)
  | _, 0 => rfl
  | i, k + 1 => by
    simp only
      [List.replicate_succ, evalMonomialCAux, caComplexPow, vieta_evalMonomial_zero v (i + 1) k]
    change (1 : CComplex) * 1 = 1; grind

theorem vieta_evalMonomial_unit (v : Nat → CComplex) (n k : Nat) (hk : k < n) :
    evalMonomialCAux v 0 ((List.range n).map (fun i => if i = k then 1 else 0)) = v k := by
  have hgen : ∀ (start len : Nat),
      evalMonomialCAux v start ((List.range len).map (fun j => if start + j = k then 1 else 0)) =
        if start ≤ k ∧ k < start + len then v k else (1, 0) := by
    intro start len
    induction len generalizing start with
    | zero =>
      simp only [List.range_zero, List.map_nil, evalMonomialCAux, Nat.add_zero]
      have hnot : ¬(start ≤ k ∧ k < start) := by omega
      simp only [hnot, ↓reduceIte]
    | succ len' ih =>
      have hr : List.range (len' + 1) = 0 :: (List.range len').map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hr, List.map_cons, List.map_map, evalMonomialCAux]
      have hcon : List.map ((fun j => if start + j = k then 1 else 0) ∘ (· + 1)) (List.range len') =
          (List.range len').map (fun j => if (start + 1) + j = k then 1 else 0) := by
        apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 j]
      rw [hcon, ih (start + 1)]
      by_cases hsk : start = k
      · subst hsk
        have h1 : start ≤ start ∧ start < start + (len' + 1) := ⟨Nat.le_refl _, by omega⟩
        have h2 : ¬(start + 1 ≤ start ∧ start < start + 1 + len') := by omega
        simp only [Nat.add_zero, ↓reduceIte, h1, h2, caComplexPow]
        change (1 * v start) * 1 = v start; grind
      · have hne : ¬(start + 0 = k) := by omega
        simp only [hne, ↓reduceIte, caComplexPow]
        by_cases hlt : start + 1 ≤ k ∧ k < start + 1 + len'
        · have h1 : start ≤ k ∧ k < start + (len' + 1) := by omega
          simp only [hlt, h1]; change (1 : CComplex) * v k = v k; grind
        · have h1 : ¬(start ≤ k ∧ k < start + (len' + 1)) := by omega
          simp only [hlt, h1, ↓reduceIte]; change (1 : CComplex) * 1 = 1; grind
  have h0 := hgen 0 n
  have h0eq : (List.range n).map (fun j => if 0 + j = k then 1 else 0) =
      (List.range n).map (fun j => if j = k then 1 else 0) := by
    apply List.map_congr_left; intro j _; simp
  rw [h0eq] at h0
  have hc0 : 0 ≤ k ∧ k < 0 + n := by omega
  rw [show (if 0 ≤ k ∧ k < 0 + n then v k else (1, 0)) = v k from
    ite_eq_left_iff.mpr (fun h => absurd hc0 h)] at h0
  exact h0

theorem vieta_region_split {a : BitVec 64} {n1 n2 : Nat} {FR : Mem 64 → Prop} {m : Mem 64}
    (h : n1 + n2 ≤ 2 ^ 64) (hm : (region a (n1 + n2) ⋆ FR) m) :
    (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ FR) m := by
  have h1 := sep_mono (P := region a (n1 + n2))
    (P' := region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2)
    (fun m0 hm0 => by
      obtain ⟨bs, hbs, hAt⟩ := hm0
      have hlen1 : (bs.take n1).length = n1 := by simp [List.length_take, hbs]
      have hlen2 : (bs.drop n1).length = n2 := by simp [List.length_drop, hbs]
      have hsp := (eq_append_At a (bs.take n1) (bs.drop n1) (by omega))
      rw [List.take_append_drop, hlen1] at hsp
      have hsep : (Eq ((bs.take n1).At a) ⋆ Eq ((bs.drop n1).At (a + BitVec.ofNat 64 n1))) m0 := by
        rw [← hsp]; exact hAt.symm
      obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hsep
      exact sep_iff.mpr
        ⟨_, _, rfl, hd, ⟨bs.take n1, hlen1, h1.symm⟩, ⟨bs.drop n1, hlen2, h2.symm⟩⟩) hm
  framecalc using h1

theorem vieta_array64_to_region {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    (h : 8 * xs.length ≤ 2 ^ 64) (hm : array64 a xs m) : region a (8 * xs.length) m := by
  induction xs generalizing a m with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    have h0 : (emp : Mem 64 → Prop) m := by simpa [array64] using hm
    rw [eq_nil_At a] at h0; exact h0.symm
  | cons x rest ih =>
    simp only [array64] at hm
    have h1 := sep_mono (P := cell64 a x) (P' := region a 8) (fun _ => cell64_to_region8) hm
    have h2 := sep_mono (P := array64 (a + 8#64) rest) (P' := region (a + 8#64) (8 * rest.length))
      (fun _ hr => ih (by simp at h; omega) hr)
        (by framecalc using h1 : (array64 (a + 8#64) rest ⋆ _) m)
    have h3 : (region a 8 ⋆ region (a + BitVec.ofNat 64 8) (8 * rest.length) ⋆ emp) m := by
      framecalc using h2
    have h4 := region_merge_step (p := a) (a := 8) (b := 8 * rest.length) (by simp at h; omega) h3
    rw [show 8 + 8 * rest.length = 8 * (x :: rest).length by simp; omega] at h4
    framecalc using h4

theorem vieta_array32_to_region {a : BitVec 64} {xs : List (BitVec 32)} {m : Mem 64}
    (h : 4 * xs.length ≤ 2 ^ 64) (hm : array (t := i32) a xs m) : region a (4 * xs.length) m := by
  induction xs generalizing a m with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    have h0 : (emp : Mem 64 → Prop) m := by simpa [array] using hm
    rw [eq_nil_At a] at h0; exact h0.symm
  | cons x rest ih =>
    simp only [array] at hm
    have h1 := sep_mono (P := cell (t := i32) a x) (P' := region a 4)
      (fun _ hc => ⟨Int.toBytes i32.bytes (BitVec.setWidth (8 * i32.bytes) (toBits i32 x)).toInt,
        by rw [Int.toBytes_length]; decide, hc.symm⟩) hm
    have h2 :=
      sep_mono (P := array (t := i32) (a + 4#64) rest) (P' := region (a + 4#64) (4 * rest.length))
      (fun _ hr => ih (by simp at h; omega) hr)
      (by framecalc using h1 : (array (t := i32) (a + 4#64) rest ⋆ _) m)
    have h3 : (region a 4 ⋆ region (a + BitVec.ofNat 64 4) (4 * rest.length) ⋆ emp) m := by
      framecalc using h2
    have h4 := region_merge_step (p := a) (a := 4) (b := 4 * rest.length) (by simp at h; omega) h3
    rw [show 4 + 4 * rest.length = 4 * (x :: rest).length by simp; omega] at h4
    framecalc using h4

theorem vieta_mpolyAt_retire {arenaPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {g : FmpzMpoly} {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (h : (FlintArenaAt arenaPtr ar ⋆ FmpzMpolyAt st p g ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ FR) m := by
  obtain ⟨mG, mR, rfl, hd, hG, hR⟩ := sep_iff.mp
    (by framecalc using h : (FmpzMpolyAt st p g ⋆ (FlintArenaAt arenaPtr ar ⋆ FR)) m)
  have hDom : (MemDom (fun k => k ∈ mG) ⋆ (FlintArenaAt arenaPtr ar ⋆ FR)) (mG.union mR) :=
    sep_iff.mpr ⟨mG, mR, rfl, hd, fun _ => Iff.rfl, hR⟩
  have hAbs := arena_absorb_memDom (by framecalc using hDom :
    (FlintArenaAt arenaPtr ar ⋆ MemDom (fun k => k ∈ mG) ⋆ FR) (mG.union mR))
  exact ⟨ar.retire (fun k => k ∈ mG), ArenaState.Wf.retire har, ArenaState.Extends.retire _ _, hAbs⟩

theorem vieta_mpolyArray_retire {arenaPtr p : BitVec 64} {st : PoolState}
    {ar : ArenaState} {gs : List FmpzMpoly} {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (h : (FlintArenaAt arenaPtr ar ⋆ FmpzMpolyArrayAt st p gs ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ FR) m := by
  induction gs generalizing p ar m with
  | nil =>
    simp only [FmpzMpolyArrayAt] at h
    exact ⟨ar, har, ArenaState.Extends.refl ar, by framecalc using h⟩
  | cons g rest ih =>
    simp only [FmpzMpolyArrayAt] at h
    obtain ⟨ar1, har1, hE1, hm1⟩ := vieta_mpolyAt_retire har
      (by framecalc using h : (FlintArenaAt arenaPtr ar ⋆ FmpzMpolyAt st p g ⋆ _) m)
    obtain ⟨ar2, har2, hE2, hm2⟩ := ih (p := p + 40#64) (ar := ar1) har1
      (by framecalc using hm1 :
        (FlintArenaAt arenaPtr ar1 ⋆ FmpzMpolyArrayAt st (p + 40#64) rest ⋆ FR) m)
    exact ⟨ar2, har2, ArenaState.Extends.trans hE1 hE2, hm2⟩

theorem vieta_mpolyArray_split_idx {st : PoolState} {p : BitVec 64}
    {gs : List FmpzMpoly} {j : Nat} {FR : Mem 64 → Prop} {m : Mem 64}
    (hj : j < gs.length) (hm : (FmpzMpolyArrayAt st p gs ⋆ FR) m) :
    ∃ (F : PoolState → Mem 64 → Prop),
      (FmpzMpolyAt st (p + BitVec.ofNat 64 (40 * j)) (gs[j]'hj) ⋆ F st ⋆ FR) m ∧
      (∀ st1 st2 m0, st1.Extends st2 → F st1 m0 → F st2 m0) ∧
      (∀ st' g' R' m',
        (FmpzMpolyAt st' (p + BitVec.ofNat 64 (40 * j)) g' ⋆ F st' ⋆ R') m' →
        (FmpzMpolyArrayAt st' p (gs.set j g') ⋆ R') m') := by
  induction gs generalizing p j m FR with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons g rest ih =>
    cases j with
    | zero =>
      simp only [FmpzMpolyArrayAt, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hm ⊢
      refine ⟨fun st' => FmpzMpolyArrayAt st' (p + 40#64) rest,
        by dsimp only; framecalc using hm,
        fun st1 st2 m0 hExt h => FmpzMpolyArrayAt.monoC hExt h,
        fun st' g' R' m' h =>
          by simp only [List.set_cons_zero, FmpzMpolyArrayAt]; dsimp only at h; framecalc using h⟩
    | succ j' =>
      simp only [FmpzMpolyArrayAt] at hm
      have hj' : j' < rest.length := by simp at hj; omega
      obtain ⟨F', hSp, hMono, hRe⟩ :=
        ih (p := p + 40#64) (j := j') (FR := FmpzMpolyAt st p g ⋆ FR) (m := m) hj'
        (by framecalc using hm)
      have hAddr : p + 40#64 + BitVec.ofNat 64 (40 * j') = p + BitVec.ofNat 64 (40 * (j' + 1)) := by
        rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
          ← BitVec.ofNat_add]
        congr 2; omega
      rw [hAddr] at hSp
      refine ⟨fun st' => FmpzMpolyAt st' p g ⋆ F' st',
        by simp only [List.getElem_cons_succ]; framecalc using hSp,
        fun st1 st2 m0 hExt h => by
          dsimp only at h ⊢
          have h1 := sep_mono (P := FmpzMpolyAt st1 p g) (P' := FmpzMpolyAt st2 p g)
            (fun _ => FmpzMpolyAt.mono hExt) h
          have h2 := sep_mono (P := F' st1) (P' := F' st2) (fun _ => hMono st1 st2 _ hExt)
            (by framecalc using h1 : (F' st1 ⋆ _) m0)
          framecalc using h2,
        fun st' g' R' m' h => by
          dsimp only at h
          have h1 := hRe st' g' (FmpzMpolyAt st' p g ⋆ R') m'
            (by rw [hAddr]; framecalc using h)
          simp only [List.set_cons_succ, FmpzMpolyArrayAt]; framecalc using h1⟩

theorem vieta_mpolyArray_zero_init {st : PoolState} {p : BitVec 64} {nv : Nat}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ FR) m) :
    (FmpzMpolyAt st p ⟨nv, []⟩ ⋆ FR) m := by
  have hsp : ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
      array64 0#64 [] ⋆ array (t := i32) 0#64 []) ⋆ FR) m := by
    simp only [array64, array]; framecalc using hm
  obtain ⟨ma, mb, hEq, hd, ha, hb⟩ := sep_iff.mp hsp
  exact sep_iff.mpr ⟨ma, mb, hEq, hd,
    ⟨0#64, 0#64, [], [], [], ⟨(fun _ h => by cases h), trivial⟩, (fun _ h => by cases h),
     rfl, by simp, by simp, trivial, ha⟩, hb⟩

def vieta_opt_region (p : BitVec 64) (sz : Nat) : Mem 64 → Prop :=
  if p = 0#64 then emp else region p sz

theorem vieta_opt_region_ne {p : BitVec 64} {sz : Nat} (h : p ≠ 0#64) :
    vieta_opt_region p sz = region p sz := by
  simp [vieta_opt_region, h]

theorem vieta_retire_region {arenaPtr p : BitVec 64} {sz : Nat}
    {ar : ArenaState} {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hsz : sz ≤ 2 ^ 64)
    (hm : (FlintArenaAt arenaPtr ar ⋆ region p sz ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ FR) m :=
  ⟨ar.retire (inRange p sz), ArenaState.Wf.retire har, ArenaState.Extends.retire _ _,
    arena_absorb_region hsz hm⟩

theorem vieta_retire_opt_region {arenaPtr p : BitVec 64} {sz : Nat}
    {ar : ArenaState} {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hsz : sz ≤ 2 ^ 64)
    (hm : (FlintArenaAt arenaPtr ar ⋆ vieta_opt_region p sz ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ FR) m := by
  by_cases hp : p = 0#64
  · simp only [vieta_opt_region, hp, ↓reduceIte] at hm
    exact ⟨ar, har, ArenaState.Extends.refl ar, by framecalc using hm⟩
  · simp only [vieta_opt_region, hp, ↓reduceIte] at hm
    exact vieta_retire_region har hsz hm

theorem vieta_retire_slot {arenaPtr p : BitVec 64}
    {ar : ArenaState} {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (FlintArenaAt arenaPtr ar ⋆ FmpzMpolySlot p ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ FR) m := by
  obtain ⟨mS, mR, rfl, hd, _, hR⟩ := sep_iff.mp
    (by framecalc using hm : (FmpzMpolySlot p ⋆ (FlintArenaAt arenaPtr ar ⋆ FR)) m)
  have hDom : (MemDom (fun k => k ∈ mS) ⋆ (FlintArenaAt arenaPtr ar ⋆ FR)) (mS.union mR) :=
    sep_iff.mpr ⟨mS, mR, rfl, hd, fun _ => Iff.rfl, hR⟩
  exact ⟨ar.retire (fun k => k ∈ mS), ArenaState.Wf.retire har, ArenaState.Extends.retire _ _,
    arena_absorb_memDom (by framecalc using hDom :
      (FlintArenaAt arenaPtr ar ⋆ MemDom (fun k => k ∈ mS) ⋆ FR) (mS.union mR))⟩

theorem vieta_region_to_array32 {a : BitVec 64} {n : Nat} {FR : Mem 64 → Prop} {m : Mem 64}
    (h : 4 * n ≤ 2 ^ 64) (hm : (region a (4 * n) ⋆ FR) m) :
    ∃ xs : List (BitVec 32), xs.length = n ∧ (array (t := i32) a xs ⋆ FR) m := by
  induction n generalizing a m FR with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    have h0 : (emp ⋆ FR) m := sep_mono (P := region a 0) (P' := emp)
      (fun _ ⟨bs, hbs, hAt⟩ => by
        cases bs with
        | nil =>
          have h0 : (emp : Mem 64 → Prop) = Eq ([].At a) := eq_nil_At a
          rw [h0]; exact hAt.symm
        | cons _ _ => simp at hbs) (by simpa using hm)
    simp only [array]; exact h0
  | succ n' ih =>
    have hsp := vieta_region_split (a := a) (n1 := 4) (n2 := 4 * n') (by omega)
      (by rw [show 4 + 4 * n' = 4 * (n' + 1) by omega]; exact hm)
    have hcell :=
      sep_mono (P := region a 4) (P' := fun m0 => ∃ v : BitVec 32, cell (t := i32) a v m0)
      (fun m0 ⟨bs, hbs, hAt⟩ => by
        refine ⟨BitVec.ofInt 32 (Int.ofBytes bs), ?_⟩
        simp only [cell]
        have hEq : Int.toBytes i32.bytes (BitVec.setWidth (8 * i32.bytes)
            (toBits i32 (BitVec.ofInt 32 (Int.ofBytes bs)))).toInt = bs := by
          have hb4 : i32.bytes = 4 := by decide
          rw [hb4]
          have hsw : (BitVec.setWidth 32 (toBits i32 (BitVec.ofInt 32 (Int.ofBytes bs)))).toInt =
              (Int.ofBytes bs).bmod (2 ^ 32) := by
            simp only [toBits, BitVec.setWidth_eq, BitVec.toInt_ofInt]
          rw [hsw, Int.toBytes_bmod_ofBytes 4 bs (by omega)]
        rw [hEq]; exact hAt.symm)
      (by framecalc using hsp : (region a 4 ⋆ (region (a + BitVec.ofNat 64 4) (4 * n') ⋆ FR)) m)
    obtain ⟨m1, m2, rfl, hd, ⟨v, hv⟩, h2⟩ := sep_iff.mp hcell
    have hm2 : (region (a + BitVec.ofNat 64 4) (4 * n') ⋆ (cell (t := i32) a v ⋆ FR))
      (m1.union m2) := by
      have htmp : (cell (t := i32) a v ⋆ (region (a + BitVec.ofNat 64 4) (4 * n') ⋆ FR))
        (m1.union m2) :=
        sep_iff.mpr ⟨m1, m2, rfl, hd, hv, h2⟩
      framecalc using htmp
    obtain ⟨xs, hlen, hxs⟩ := ih (a := a + BitVec.ofNat 64 4) (by omega) hm2
    refine ⟨v :: xs, by simp [hlen], ?_⟩
    simp only [array]; framecalc using hxs

theorem vieta_mpolyAt_wf_info {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {FR : Mem 64 → Prop} {m : Mem 64} (hm : (FmpzMpolyAt st p P ⋆ FR) m) :
    mpolyIsCanonical P ∧ mpolyExpsU32 P.terms := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, _, hCan, hU, _, _, _, _, _⟩, _⟩ := sep_iff.mp hm
  exact ⟨hCan, hU⟩

theorem vieta_mpolyAt_to_slot {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {FR : Mem 64 → Prop} {m : Mem 64} (hNvLt : P.nvars < 2 ^ 64)
    (hm : (FmpzMpolyAt st p P ⋆ FR) m) :
    (FmpzMpolySlot p ⋆ FR) m :=
  sep_mono (P := FmpzMpolyAt st p P) (P' := FmpzMpolySlot p)
    (fun _ ⟨cP, eP, hs, cT, eT, hCan, _, hHs, hAl, hET, _, hC⟩ => by
      have hEncLen : (mpolyEncodeExps P.terms).length = P.terms.length * P.nvars := by
        have haux : ∀ (ts : List MpolyTerm), (∀ t ∈ ts, t.exp.length = P.nvars) →
            (mpolyEncodeExps ts).length = ts.length * P.nvars := by
          intro ts; induction ts with
          | nil => intro _; simp [mpolyEncodeExps]
          | cons t rest ih =>
            intro hall
            simp only [mpolyEncodeExps, List.flatMap_cons, List.length_append, List.length_map,
              List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
            rw [hall t List.mem_cons_self, ih (fun u hu => hall u (List.mem_cons_of_mem _ hu)),
                Nat.add_comm]
        exact haux P.terms (fun t ht => (hCan.1 t ht).2)
      refine ⟨hs.length + cT.length, cP, eP, BitVec.ofNat 64 P.nvars, P.terms.length,
        hs ++ cT, mpolyEncodeExps P.terms ++ eT, by simp [hHs], by simp, hAl, ?_, hC⟩
      rw [List.length_append, hEncLen, hET, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNvLt, hHs,
          Nat.add_mul]) hm

theorem vieta_field_entry_wf {cs : CaCtxState} {eXs : List (BitVec 64)}
    {rs : List CComplex} {P : FmpqPoly} {qs : FmpzPoly} {gs : List FmpzMpoly}
    {n den : Nat} (hn : 1 ≤ n) (hnLt : n < 2 ^ 24) (hden : 0 < den)
    (heLen : eXs.length = n) (hrsLen : rs.length = n)
    (hPlen : P.length = n + 1) (hPmon : qPolyIsMonic P)
    (hqLen : qs.length = n + 1)
    (hqEq : ∀ d, d ≤ n → CComplex.ofRat (qs.getD (n - d) 0 : Rat) =
      CComplex.ofRat ((((den : Int) ^ d : Int) : Rat) * P.getD (n - d) 0))
    (hRoots : ∀ i, i < n → ∃ e : CaExtEntry, cs.exts[(eXs.getD i 0#64).toNat]? = some e ∧
      e.kind.denote = rs.getD i (0, 0) ∧ evalQPolyC P (rs.getD i (0, 0)) = (0, 0))
    (hDist : ∀ i j, i < j → j < n → rs.getD i (0, 0) ≠ rs.getD j (0, 0))
    (hgsLen : gs.length = n)
    (hgsWf : ∀ k, k < n →
      (gs.getD k ⟨n, []⟩).nvars = n ∧ mpolyIsCanonical (gs.getD k ⟨n, []⟩) ∧
      mpolyExpsU32 (gs.getD k ⟨n, []⟩).terms ∧
      ∀ v, evalMpolyC (gs.getD k ⟨n, []⟩) v =
        cSum (fun j => CComplex.ofRat (qs.getD (n - (k + 1) + j) 0 : Rat) *
          completeHomogEval v n (n - k) j) (k + 2)) :
    CaFieldEntry.Wf cs.exts (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs) := by
  have hNodup := vieta_eXs_nodup heLen
    (fun i hi => let ⟨e, he, hdenE, _⟩ := hRoots i hi; ⟨e, he, hdenE⟩) hDist
  have hInBnd : ∀ i ∈ eXs.map BitVec.toNat, i < cs.exts.length := by
    intro idx hidx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hidx
    obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp hw
    have hgd : eXs.getD k 0#64 = w := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hwk]
    obtain ⟨e, he, _, _⟩ := hRoots k (by omega)
    rw [hgd] at he
    exact (List.getElem?_eq_some_iff.mp he).1
  have hQsNeNil : qs ≠ [] := by intro h; simp [h] at hqLen
  have hEnv : ∀ i, i < n →
      (CaFieldEntry.toRef cs.exts (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs)).env i =
        CComplex.ofRat ((den : Int) : Rat) * rs.getD i (0, 0) := by
    intro i hi
    simp only [CaFieldEntry.toRef, CaFieldRef.env, ↓reduceIte]
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega : i < eXs.length)]
    simp only [Option.map_some]
    have hgd : eXs[i]'(by omega) = eXs.getD i 0#64 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < eXs.length)]
    obtain ⟨e, he, hdenE, _⟩ := hRoots i hi
    rw [hgd, he]
    change CComplex.ofRat ((den : Int) : Rat) * e.kind.denote = _
    rw [hdenE]
  have hProdLin : ∀ d, d ≤ n →
      prodLinCoeff (fun i => CComplex.ofRat ((den : Int) : Rat) * rs.getD i (0, 0)) n d =
        CComplex.ofRat (qs.getD (n - d) 0 : Rat) := by
    intro d hd
    have h1 := prodLinCoeff_eq_scaled_vietaC P rs (den : Int)
      (fun i j hij hj => hDist i j hij (by omega)) (by omega) hPmon
      (fun i hi => let ⟨_, _, _, h0⟩ := hRoots i (by omega); h0) d (by omega)
    rw [hrsLen] at h1
    rw [← h1, hqEq d hd]
  have hValid :
    (CaFieldEntry.toRef cs.exts (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs)).Valid := by
    refine ⟨?_, ?_⟩
    · intro ext hext
      simp only [CaFieldEntry.toRef, ↓reduceIte] at hext
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hext
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hidx
      obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp hw
      have hgd : eXs.getD k 0#64 = w := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hwk]
      obtain ⟨e, he, hdenE, hP0⟩ := hRoots k (by omega)
      rw [hgd] at he; rw [he]
      simp only [CaExtKind.Wf]
      refine ⟨hQsNeNil, ?_⟩
      change evalZPolyC qs (CComplex.ofRat ((den : Int) : Rat) * e.kind.denote) = (0, 0)
      rw [hdenE, vieta_evalZPoly_scaled P qs (den : Int) n hPlen hqLen hqEq, hP0]
      change caComplexPow (CComplex.ofRat ((den : Int) : Rat)) n * (0 : CComplex) = 0; grind
    · intro g hg
      simp only [CaFieldEntry.toRef, ↓reduceIte] at hg
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
      have hgd : gs.getD k ⟨n, []⟩ = gs[k]'hk := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      obtain ⟨_, _, _, hEval⟩ := hgsWf k (by omega)
      rw [hgd] at hEval
      rw [hEval]
      have hCheCongr : ∀ (v1 v2 : Nat → CComplex), (∀ i, i < n → v1 i = v2 i) →
          ∀ m j, m ≤ n → completeHomogEval v1 n m j = completeHomogEval v2 n m j := by
        intro v1 v2 hveq m
        induction m with
        | zero => intro j _; cases j <;> simp [completeHomogEval]
        | succ m' ih =>
          intro j hm
          induction j with
          | zero => simp [completeHomogEval]
          | succ j' ihj =>
            simp only [completeHomogEval]
            rw [ih (j' + 1) (by omega), ihj, hveq (n - 1 - m') (by omega)]
      have hSumEq : cSum (fun j => CComplex.ofRat (qs.getD (n - (k + 1) + j) 0 : Rat) *
            completeHomogEval (CaFieldEntry.toRef cs.exts
              (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs)).env n (n - k) j) (k + 2) =
          cSum (fun j => CComplex.ofRat (qs.getD (n - (k + 1) + j) 0 : Rat) *
            completeHomogEval (fun i => CComplex.ofRat ((den : Int) : Rat) * rs.getD i (0, 0)) n
              (n - k) j) (k + 2) := by
        apply cSum_congr; intro j _
        rw [hCheCongr _ _ hEnv (n - k) j (by omega)]
      rw [hSumEq]
      exact vieta_complete_homog_vanishes
        (fun i => CComplex.ofRat ((den : Int) : Rat) * rs.getD i (0, 0))
        (fun i => CComplex.ofRat (qs.getD i 0 : Rat)) n
        (fun d hd => (hProdLin d hd).symm) (by omega)
  refine ⟨hValid, hInBnd, by simp [heLen]; omega, ?_, (fun h => by cases h),
    fun _ => ⟨by omega, hQsNeNil⟩, by simp [heLen]; omega, hNodup⟩
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgd : gs.getD k ⟨n, []⟩ = gs[k]'hk := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  obtain ⟨hnv, hCan, hU32, hEval⟩ := hgsWf k (by omega)
  rw [hgd] at hnv hCan hU32 hEval
  refine ⟨by simp [heLen, hnv], hCan, hU32, ?_⟩
  have hqn : CComplex.ofRat (qs.getD n 0 : Rat) = (1, 0) := by
    have h0 := hqEq 0 (Nat.zero_le n)
    simp only [Nat.sub_zero] at h0
    have hPn : P.getD n 0 = 1 := by
      have hlead := hPmon.2.2
      unfold qPolyLead at hlead
      rw [← hPmon.1] at hlead
      have hpl : ∀ (xs : List Rat), polyLastD xs 0 = xs.getD (xs.length - 1) 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ih =>
          cases rest with
          | nil => rfl
          | cons y ys => simpa [polyLastD] using ih
      rw [hpl P, hPlen, Nat.add_sub_cancel] at hlead; exact hlead
    rw [h0, hPn]
    change CComplex.ofRat ((1 : Rat) * 1) = (1, 0)
    simp [CComplex.ofRat, CReal.ofRat_one]
  exact mpoly_vieta_lead_one (g := gs[k]'hk) (q := fun i => CComplex.ofRat (qs.getD i 0 : Rat))
    (n := n) (k := k) (by omega) hqn hnv hCan hEval

theorem vieta_region8_to_cell64 {a : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ FR) m) :
    ∃ v : BitVec 64, (cell64 a v ⋆ FR) m := by
  obtain ⟨m1, m2, rfl, hd, ⟨bs, hbs, hAt⟩, h2⟩ := sep_iff.mp hm
  refine ⟨BitVec.ofInt 64 (Int.ofBytes bs), sep_iff.mpr ⟨m1, m2, rfl, hd, ?_, h2⟩⟩
  simp only [cell64, BitVec.toInt_ofInt, Int.toBytes_bmod_ofBytes 8 bs (by omega)]
  exact hAt.symm

theorem vieta_region40_to_5cells {p : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 40 ⋆ FR) m) :
    ∃ c0 c1 c2 c3 c4 : BitVec 64,
      (cell64 p c0 ⋆ cell64 (p + 8#64) c1 ⋆ cell64 (p + 16#64) c2 ⋆
       cell64 (p + 24#64) c3 ⋆ cell64 (p + 32#64) c4 ⋆ FR) m := by
  have h1 := vieta_region_split (a := p) (n1 := 8) (n2 := 32) (by omega) hm
  have h2 := vieta_region_split (a := p + 8#64) (n1 := 8) (n2 := 24) (by omega)
    (by framecalc using h1 : (region (p + 8#64) 32 ⋆ _) m)
  rw [BitVec.add_assoc] at h2
  have h3 := vieta_region_split (a := p + 16#64) (n1 := 8) (n2 := 16) (by omega)
    (by framecalc using h2 : (region (p + 16#64) 24 ⋆ _) m)
  rw [BitVec.add_assoc] at h3
  have h4 := vieta_region_split (a := p + 24#64) (n1 := 8) (n2 := 8) (by omega)
    (by framecalc using h3 : (region (p + 24#64) 16 ⋆ _) m)
  rw [BitVec.add_assoc] at h4
  obtain ⟨c0, hm0⟩ := vieta_region8_to_cell64 (by framecalc using h4 : (region p 8 ⋆ _) m)
  obtain ⟨c1, hm1⟩ := vieta_region8_to_cell64 (by framecalc using hm0 : (region (p + 8#64) 8 ⋆ _) m)
  obtain ⟨c2, hm2⟩ :=
    vieta_region8_to_cell64 (by framecalc using hm1 : (region (p + 16#64) 8 ⋆ _) m)
  obtain ⟨c3, hm3⟩ :=
    vieta_region8_to_cell64 (by framecalc using hm2 : (region (p + 24#64) 8 ⋆ _) m)
  obtain ⟨c4, hm4⟩ :=
    vieta_region8_to_cell64 (by framecalc using hm3 : (region (p + 32#64) 8 ⋆ _) m)
  exact ⟨c0, c1, c2, c3, c4, by framecalc using hm4⟩

theorem vieta_region96_to_12cells {p : BitVec 64} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 96 ⋆ FR) m) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64,
      (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆
       cell64 (p + 24#64) v3 ⋆ cell64 (p + 32#64) v4 ⋆ cell64 (p + 40#64) v5 ⋆
       cell64 (p + 48#64) v6 ⋆ cell64 (p + 56#64) v7 ⋆ cell64 (p + 64#64) v8 ⋆
       cell64 (p + 72#64) v9 ⋆ cell64 (p + 80#64) v10 ⋆ cell64 (p + 88#64) v11 ⋆ FR) m := by
  have ha := vieta_region_split (a := p) (n1 := 40) (n2 := 56) (by omega) hm
  have hb := vieta_region_split (a := p + 40#64) (n1 := 40) (n2 := 16) (by omega)
    (by framecalc using ha : (region (p + 40#64) 56 ⋆ _) m)
  rw [BitVec.add_assoc] at hb
  have hc := vieta_region_split (a := p + 80#64) (n1 := 8) (n2 := 8) (by omega)
    (by framecalc using hb : (region (p + 80#64) 16 ⋆ _) m)
  rw [BitVec.add_assoc] at hc
  obtain ⟨v0, v1, v2, v3, v4, hmA⟩ :=
    vieta_region40_to_5cells (by framecalc using hc : (region p 40 ⋆ _) m)
  obtain ⟨v5, v6, v7, v8, v9, hmB⟩ := vieta_region40_to_5cells
    (by framecalc using hmA : (region (p + 40#64) 40 ⋆ _) m)
  obtain ⟨v10, hmC⟩ :=
    vieta_region8_to_cell64 (by framecalc using hmB : (region (p + 80#64) 8 ⋆ _) m)
  obtain ⟨v11, hmD⟩ :=
    vieta_region8_to_cell64 (by framecalc using hmC : (region (p + 88#64) 8 ⋆ _) m)
  simp only [BitVec.add_assoc] at hmD
  exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, by framecalc using hmD⟩

theorem vieta_retire_7opt {arenaPtr p0 p1 p2 p3 p4 p5 p6 : BitVec 64}
    {s0 s1 s2 s3 s4 s5 s6 : Nat} {ar : ArenaState} {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (h0 : s0 ≤ 2 ^ 64) (h1 : s1 ≤ 2 ^ 64) (h2 : s2 ≤ 2 ^ 64)
    (h3 : s3 ≤ 2 ^ 64) (h4 : s4 ≤ 2 ^ 64) (h5 : s5 ≤ 2 ^ 64) (h6 : s6 ≤ 2 ^ 64)
    (hm : (FlintArenaAt arenaPtr ar ⋆ vieta_opt_region p0 s0 ⋆ vieta_opt_region p1 s1 ⋆
      vieta_opt_region p2 s2 ⋆ vieta_opt_region p3 s3 ⋆ vieta_opt_region p4 s4 ⋆
      vieta_opt_region p5 s5 ⋆ vieta_opt_region p6 s6 ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ FR) m := by
  obtain ⟨a0, ha0, he0, m0⟩ := vieta_retire_opt_region (m := m) har h0 (by framecalc using hm)
  obtain ⟨a1, ha1, he1, m1⟩ := vieta_retire_opt_region (m := m) ha0 h1 (by framecalc using m0)
  obtain ⟨a2, ha2, he2, m2⟩ := vieta_retire_opt_region (m := m) ha1 h2 (by framecalc using m1)
  obtain ⟨a3, ha3, he3, m3⟩ := vieta_retire_opt_region (m := m) ha2 h3 (by framecalc using m2)
  obtain ⟨a4, ha4, he4, m4⟩ := vieta_retire_opt_region (m := m) ha3 h4 (by framecalc using m3)
  obtain ⟨a5, ha5, he5, m5⟩ := vieta_retire_opt_region (m := m) ha4 h5 (by framecalc using m4)
  obtain ⟨a6, ha6, he6, m6⟩ := vieta_retire_opt_region (m := m) ha5 h6 (by framecalc using m5)
  exact ⟨a6, ha6, ArenaState.Extends.trans he0 (ArenaState.Extends.trans he1
    (ArenaState.Extends.trans he2 (ArenaState.Extends.trans he3
      (ArenaState.Extends.trans he4 (ArenaState.Extends.trans he5 he6))))), by framecalc using m6⟩

theorem vieta_pack_field_mpoly {st : PoolState} {p extPtr idealPtr hScale : BitVec 64}
    {eXs : List (BitVec 64)} {gs : List FmpzMpoly} {den : Nat} {qs : FmpzPoly}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hLenEq : gs.length = eXs.length) (hCapLt : eXs.length < 2 ^ 30)
    (hScaleDen : BigInt.Denotes st hScale (den : Int))
    (hm : (cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 eXs.length) ⋆
      cell64 (p + 16#64) extPtr ⋆ array64 extPtr eXs ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 3#64 ⋆
      cell64 (p + 40#64) 0#64 ⋆ cell64 (p + 48#64) 0#64 ⋆
      cell64 (p + 56#64) idealPtr ⋆ cell64 (p + 64#64) (BitVec.ofNat 64 eXs.length) ⋆
      cell64 (p + 72#64) (BitVec.ofNat 64 eXs.length) ⋆ cell64 (p + 80#64) 1#64 ⋆
      cell64 (p + 88#64) hScale ⋆ FmpzMpolyArrayAt st idealPtr gs ⋆ FR) m) :
    (CaFieldFullAt st p (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs) ⋆ FR) m := by
  have hExMap : ∀ xs : List (BitVec 64), (xs.map BitVec.toNat).map (BitVec.ofNat 64) = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih => simp only [List.map_cons, BitVec.ofNat_toNat, BitVec.setWidth_eq, ih]
  have hEmpty : ((cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 3#64 ⋆
      cell64 (p + 40#64) 0#64 ⋆ cell64 (p + 48#64) 0#64) ⋆
      (cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 eXs.length) ⋆
       cell64 (p + 16#64) extPtr ⋆ array64 extPtr eXs ⋆
       cell64 (p + 56#64) idealPtr ⋆ cell64 (p + 64#64) (BitVec.ofNat 64 eXs.length) ⋆
       cell64 (p + 72#64) (BitVec.ofNat 64 eXs.length) ⋆ cell64 (p + 80#64) 1#64 ⋆
       cell64 (p + 88#64) hScale ⋆ FmpzMpolyArrayAt st idealPtr gs ⋆ FR)) m := by
    framecalc using hm
  have hEmpty2 := sep_mono
    (P := cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) 3#64 ⋆
          cell64 (p + 40#64) 0#64 ⋆ cell64 (p + 48#64) 0#64)
    (P' := FmpqPolyEmptySlot (p + 24#64))
    (fun _ h0 => ⟨0#64, 3#64, by
      simp only [BitVec.add_assoc]; framecalc using h0⟩) hEmpty
  have hReg0 :
    (region (idealPtr + BitVec.ofNat 64 (40 * gs.length)) (40 * (eXs.length - gs.length)) ⋆
      (FmpqPolyEmptySlot (p + 24#64) ⋆ cell64 p 2#64 ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 eXs.length) ⋆
       cell64 (p + 16#64) extPtr ⋆ array64 extPtr eXs ⋆
       cell64 (p + 56#64) idealPtr ⋆ cell64 (p + 64#64) (BitVec.ofNat 64 eXs.length) ⋆
       cell64 (p + 72#64) (BitVec.ofNat 64 eXs.length) ⋆ cell64 (p + 80#64) 1#64 ⋆
       cell64 (p + 88#64) hScale ⋆ FmpzMpolyArrayAt st idealPtr gs ⋆ FR)) m := by
    have h0 : 40 * (eXs.length - gs.length) = 0 := by omega
    rw [h0]
    have hEmp : (emp ⋆ (FmpqPolyEmptySlot (p + 24#64) ⋆ cell64 p 2#64 ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 eXs.length) ⋆
        cell64 (p + 16#64) extPtr ⋆ array64 extPtr eXs ⋆
        cell64 (p + 56#64) idealPtr ⋆ cell64 (p + 64#64) (BitVec.ofNat 64 eXs.length) ⋆
        cell64 (p + 72#64) (BitVec.ofNat 64 eXs.length) ⋆ cell64 (p + 80#64) 1#64 ⋆
        cell64 (p + 88#64) hScale ⋆ FmpzMpolyArrayAt st idealPtr gs ⋆ FR)) m :=
          by framecalc using hEmpty2
    exact sep_mono (P := emp) (P' := region (idealPtr + BitVec.ofNat 64 (40 * gs.length)) 0)
      (fun _ he => ⟨[], rfl, by rw [eq_nil_At] at he; exact he.symm⟩) hEmp
  obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp
    (by framecalc using hReg0 :
      ((cell64 p 2#64 ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 eXs.length) ⋆
        cell64 (p + 16#64) extPtr ⋆ array64 extPtr eXs ⋆
        FmpqPolyEmptySlot (p + 24#64) ⋆ cell64 (p + 56#64) idealPtr ⋆
        cell64 (p + 64#64) (BitVec.ofNat 64 eXs.length) ⋆
        cell64 (p + 72#64) (BitVec.ofNat 64 eXs.length) ⋆
        cell64 (p + 80#64) 1#64 ⋆ cell64 (p + 88#64) hScale ⋆
        FmpzMpolyArrayAt st idealPtr gs ⋆
        region (idealPtr + BitVec.ofNat 64 (40 * gs.length)) (40 * (eXs.length - gs.length))) ⋆
          FR) m)
  refine sep_iff.mpr ⟨mA, mB, rfl, hd,
    ⟨extPtr, idealPtr, hScale, eXs.length, by omega, hCapLt, hScaleDen, ?_⟩, hB⟩
  simp only [List.length_map, hExMap eXs, ↓reduceIte, hLenEq] at hA ⊢
  exact hA

theorem vieta_alloc_step {L : CaCtxLayout} {ctx sz : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (BitVec 64 × Unit) → Mem 64 → Prop} {E : XPost}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hCont : ∀ (ret : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      (CaCtxFullAt L ctx st ar' cs ⋆
        vieta_opt_region ret (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8) ⋆ R) m' →
      Q (ret, ()) m') :
    caFieldArenaAllocSpec (L.arenaPtr, sz, ()) m Q E := by
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena hm
  refine ⟨ar, FA ⋆ R, har, by framecalc using hSp, fun ret m' hRes => ?_⟩
  rcases hRes with ⟨rfl, hm'⟩ | ⟨_, hNe, _, har', hExt', hm'⟩
  · have hEmp : (vieta_opt_region 0#64 (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8) ⋆
        (FlintArenaAt L.arenaPtr ar ⋆ FA ⋆ R)) m' := by
      simp only [vieta_opt_region, ↓reduceIte]; framecalc using hm'
    have hC :=
      hRe ar (vieta_opt_region 0#64 (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8) ⋆ R) m'
      (by framecalc using hEmp)
    exact hCont 0#64 ar m' har (ArenaState.Extends.refl ar) (by framecalc using hC)
  · have hReg : (vieta_opt_region ret (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8) ⋆
        (FlintArenaAt L.arenaPtr (ar.bump (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8)) ⋆
          FA ⋆ R)) m' := by
      simp only [vieta_opt_region, hNe, ↓reduceIte]; framecalc using hm'
    have hC := hRe (ar.bump (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8))
      (vieta_opt_region ret (((if sz.toNat = 0 then 8 else sz.toNat) + 7) / 8 * 8) ⋆ R) m'
      (by framecalc using hReg)
    exact hCont ret _ m' har' hExt' (by framecalc using hC)

theorem vieta_retire_scratch5 {L : CaCtxLayout} {ctx qPtr hPtr tmpPtr uPtr zPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {qhs : List (BitVec 64)} {hs : List FmpzMpoly} {us zs : List (BitVec 32)}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hqBnd : 8 * qhs.length ≤ 2 ^ 64)
    (huBnd : 4 * us.length ≤ 2 ^ 64) (hzBnd : 4 * zs.length ≤ 2 ^ 64)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ array64 qPtr qhs ⋆ FmpzMpolyArrayAt st hPtr hs ⋆
      FmpzMpolySlot tmpPtr ⋆ array (t := i32) uPtr us ⋆ array (t := i32) zPtr zs ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ FR) m := by
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (array64 qPtr qhs ⋆ FmpzMpolyArrayAt st hPtr hs ⋆
      FmpzMpolySlot tmpPtr ⋆ array (t := i32) uPtr us ⋆ array (t := i32) zPtr zs ⋆ FR)) m)
  have h1 := sep_mono (P := array64 qPtr qhs) (P' := region qPtr (8 * qhs.length))
    (fun _ => vieta_array64_to_region hqBnd) (by framecalc using hSp : (array64 qPtr qhs ⋆ _) m)
  have h2 := sep_mono (P := array (t := i32) uPtr us) (P' := region uPtr (4 * us.length))
    (fun _ => vieta_array32_to_region huBnd)
      (by framecalc using h1 : (array (t := i32) uPtr us ⋆ _) m)
  have h3 := sep_mono (P := array (t := i32) zPtr zs) (P' := region zPtr (4 * zs.length))
    (fun _ => vieta_array32_to_region hzBnd)
      (by framecalc using h2 : (array (t := i32) zPtr zs ⋆ _) m)
  obtain ⟨a1, ha1, he1, m1⟩ := vieta_retire_region (m := m) har hqBnd (by framecalc using h3)
  obtain ⟨a2, ha2, he2, m2⟩ := vieta_mpolyArray_retire (m := m) ha1 (by framecalc using m1)
  obtain ⟨a3, ha3, he3, m3⟩ := vieta_retire_slot (m := m) ha2 (by framecalc using m2)
  obtain ⟨a4, ha4, he4, m4⟩ := vieta_retire_region (m := m) ha3 huBnd (by framecalc using m3)
  obtain ⟨a5, ha5, he5, m5⟩ := vieta_retire_region (m := m) ha4 hzBnd (by framecalc using m4)
  exact ⟨a5, ha5, ArenaState.Extends.trans he1 (ArenaState.Extends.trans he2
    (ArenaState.Extends.trans he3 (ArenaState.Extends.trans he4 he5))),
    hRe a5 FR m (by framecalc using m5)⟩

theorem vieta_store_zero_mpoly5 {p : BitVec 64} {nv : Nat} {st : PoolState}
    {FR : Mem 64 → Prop} {m : Mem 64} (hm : (region p 40 ⋆ FR) m) :
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    (FmpzMpolyAt st p ⟨nv, []⟩ ⋆ FR) m5 := by
  dsimp only
  obtain ⟨c0, c1, c2, c3, c4, h5⟩ := vieta_region40_to_5cells hm
  obtain ⟨ok1, hm1⟩ := store_cell64 0#64 (by framecalc using h5 : (cell64 p c0 ⋆ _) m)
  obtain ⟨ok2, hm2⟩ := store_cell64 0#64
    (by framecalc using hm1 : (cell64 (p + 8#64) c1 ⋆ _) (storeMem m i64 p 0#64))
  obtain ⟨ok3, hm3⟩ := store_cell64 0#64
    (by framecalc using hm2 : (cell64 (p + 16#64) c2 ⋆ _)
      (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64))
  obtain ⟨ok4, hm4⟩ := store_cell64 0#64
    (by framecalc using hm3 : (cell64 (p + 24#64) c3 ⋆ _)
      (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64))
  obtain ⟨ok5, hm5⟩ := store_cell64 (BitVec.ofNat 64 nv)
    (by framecalc using hm4 : (cell64 (p + 32#64) c4 ⋆ _)
      (storeMem
        (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64) i64
          (p + 24#64) 0#64))
  exact ⟨ok1, ok2, ok3, ok4, ok5, vieta_mpolyArray_zero_init (by framecalc using hm5)⟩

theorem vieta_store_field12 {st : PoolState} {p extPtr idealPtr hScale : BitVec 64}
    {eXs : List (BitVec 64)} {gs : List FmpzMpoly} {den : Nat} {qs : FmpzPoly}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hLenEq : gs.length = eXs.length) (hCapLt : eXs.length < 2 ^ 30)
    (hScaleDen : BigInt.Denotes st hScale (den : Int))
    (hm : (region p 96 ⋆ array64 extPtr eXs ⋆ FmpzMpolyArrayAt st idealPtr gs ⋆ FR) m) :
    let nBv := BitVec.ofNat 64 eXs.length
    let m1 := storeMem m i64 p 2#64
    let m2 := storeMem m1 i64 (p + 8#64) nBv
    let m3 := storeMem m2 i64 (p + 16#64) extPtr
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) 3#64
    let m6 := storeMem m5 i64 (p + 40#64) 0#64
    let m7 := storeMem m6 i64 (p + 48#64) 0#64
    let m8 := storeMem m7 i64 (p + 56#64) idealPtr
    let m9 := storeMem m8 i64 (p + 64#64) nBv
    let m10 := storeMem m9 i64 (p + 72#64) nBv
    let m11 := storeMem m10 i64 (p + 80#64) 1#64
    let m12 := storeMem m11 i64 (p + 88#64) hScale
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    (CaFieldFullAt st p (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs) ⋆ FR) m12 := by
  intro nBv m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, h12⟩ :=
    vieta_region96_to_12cells (by framecalc using hm :
      (region p 96 ⋆ (array64 extPtr eXs ⋆ FmpzMpolyArrayAt st idealPtr gs ⋆ FR)) m)
  obtain ⟨ok1, hm1⟩ := store_cell64 2#64 (by framecalc using h12 : (cell64 p v0 ⋆ _) m)
  rw [show storeMem m i64 p 2#64 = m1 from rfl] at hm1
  obtain ⟨ok2, hm2⟩ := store_cell64 nBv (by framecalc using hm1 : (cell64 (p + 8#64) v1 ⋆ _) m1)
  rw [show storeMem m1 i64 (p + 8#64) nBv = m2 from rfl] at hm2
  obtain ⟨ok3, hm3⟩ := store_cell64 extPtr (by framecalc using hm2 : (cell64 (p + 16#64) v2 ⋆ _) m2)
  rw [show storeMem m2 i64 (p + 16#64) extPtr = m3 from rfl] at hm3
  obtain ⟨ok4, hm4⟩ := store_cell64 0#64 (by framecalc using hm3 : (cell64 (p + 24#64) v3 ⋆ _) m3)
  rw [show storeMem m3 i64 (p + 24#64) 0#64 = m4 from rfl] at hm4
  obtain ⟨ok5, hm5⟩ := store_cell64 3#64 (by framecalc using hm4 : (cell64 (p + 32#64) v4 ⋆ _) m4)
  rw [show storeMem m4 i64 (p + 32#64) 3#64 = m5 from rfl] at hm5
  obtain ⟨ok6, hm6⟩ := store_cell64 0#64 (by framecalc using hm5 : (cell64 (p + 40#64) v5 ⋆ _) m5)
  rw [show storeMem m5 i64 (p + 40#64) 0#64 = m6 from rfl] at hm6
  obtain ⟨ok7, hm7⟩ := store_cell64 0#64 (by framecalc using hm6 : (cell64 (p + 48#64) v6 ⋆ _) m6)
  rw [show storeMem m6 i64 (p + 48#64) 0#64 = m7 from rfl] at hm7
  obtain ⟨ok8, hm8⟩ :=
    store_cell64 idealPtr (by framecalc using hm7 : (cell64 (p + 56#64) v7 ⋆ _) m7)
  rw [show storeMem m7 i64 (p + 56#64) idealPtr = m8 from rfl] at hm8
  obtain ⟨ok9, hm9⟩ := store_cell64 nBv (by framecalc using hm8 : (cell64 (p + 64#64) v8 ⋆ _) m8)
  rw [show storeMem m8 i64 (p + 64#64) nBv = m9 from rfl] at hm9
  obtain ⟨ok10, hm10⟩ := store_cell64 nBv (by framecalc using hm9 : (cell64 (p + 72#64) v9 ⋆ _) m9)
  rw [show storeMem m9 i64 (p + 72#64) nBv = m10 from rfl] at hm10
  obtain ⟨ok11, hm11⟩ :=
    store_cell64 1#64 (by framecalc using hm10 : (cell64 (p + 80#64) v10 ⋆ _) m10)
  rw [show storeMem m10 i64 (p + 80#64) 1#64 = m11 from rfl] at hm11
  obtain ⟨ok12, hm12⟩ :=
    store_cell64 hScale (by framecalc using hm11 : (cell64 (p + 88#64) v11 ⋆ _) m11)
  rw [show storeMem m11 i64 (p + 88#64) hScale = m12 from rfl] at hm12
  exact ⟨ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12,
    vieta_pack_field_mpoly (qs := qs) hLenEq hCapLt hScaleDen (by framecalc using hm12)⟩

/-! ### Part 3b: `ca_field_build_ideal_vieta_wp` (Fn 20) -/

theorem vieta_mpoly_mul_term_step {L : CaCtxLayout} {ctx res a cH expPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {A : FmpzMpoly}
    {zc : Int} {es : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (BitVec 64 × Unit) → Mem 64 → Prop} {E : XPost}
    (hst : st.Wf) (har : ar.Wf) (hDen : BigInt.Denotes st cH zc) (hesLen : es.length = A.nvars)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FmpzMpolySlot res ⋆ array (t := i32) expPtr es ⋆
      FmpzMpolyAt st a A ⋆ R) m)
    (hCont : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resP : FmpzMpoly)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → resP.nvars = A.nvars →
        (∀ v, evalMpolyC resP v = CComplex.cMul (evalMpolyC A v)
          (CComplex.cMul (CReal.ofRat (zc : Rat), 0)
            (evalMonomialCAux v 0 (es.map BitVec.toNat)))) →
        (CaCtxFullAt L ctx st' ar' cs ⋆ FmpzMpolyAt st' res resP ⋆
         array (t := i32) expPtr es ⋆ FmpzMpolyAt st' a A ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaCtxFullAt L ctx st' ar' cs ⋆ FmpzMpolySlot res ⋆
         array (t := i32) expPtr es ⋆ FmpzMpolyAt st' a A ⋆ R) m' → Q (0#64, ()) m')) :
    fmpzMpolyMulTermSpec (L.polyPtr, res, a, cH, expPtr, ()) m Q E := by
  obtain ⟨FP, hSp, hFPMono, hRe⟩ := caCtxFullAt_split_poly (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (FmpzMpolySlot res ⋆ array (t := i32) expPtr es ⋆
      FmpzMpolyAt st a A ⋆ R)) m)
  refine ⟨L.poolPtr, L.arenaPtr, st, ar, A, zc, es, FP st ⋆ FmpzMpolyAt st a A ⋆ R,
    hst, har, hDen, hesLen, ?_, fun rc st' ar' resP m' hRc hStep => ?_⟩
  · have hsp2 : (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolySlot res ⋆
        array (t := i32) expPtr es ⋆ (FP st ⋆ FmpzMpolyAt st a A ⋆ R)) m := by framecalc using hSp
    obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp (by framecalc using hsp2 :
      ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolySlot res ⋆
        array (t := i32) expPtr es) ⋆ (FP st ⋆ FmpzMpolyAt st a A ⋆ R)) m)
    have hRd : FmpzMpolyReads st m2 a A := by
      obtain ⟨mA, mB, rfl, hd2, hA, _⟩ :=
        sep_iff.mp (by framecalc using h2 : (FmpzMpolyAt st a A ⋆ _) m2)
      exact ⟨mA, memSub_union_left hd2, hA⟩
    have h3 : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FmpzMpolySlot res ⋆
        array (t := i32) expPtr es) ⋆ (fun mR => FmpzMpolyReads st mR a A ∧
        (FP st ⋆ FmpzMpolyAt st a A ⋆ R) mR)) (m1.union m2) :=
      sep_iff.mpr ⟨m1, m2, rfl, hd, h1, ⟨hRd, h2⟩⟩
    framecalc using h3
  · refine ⟨fun h1 hNv hEv hm' => ?_, fun h0 hm' => ?_⟩
    · have hMono1 := sep_mono (P := FmpzMpolyAt st a A) (P' := FmpzMpolyAt st' a A)
        (fun _ => FmpzMpolyAt.mono hStep.2.1) (by framecalc using hm' : (FmpzMpolyAt st a A ⋆ _) m')
      have hMono2 := sep_mono (P := FP st) (P' := FP st')
        (fun _ => hFPMono st st' _ hStep.2.1) (by framecalc using hMono1 : (FP st ⋆ _) m')
      have hC := hRe st' ar' (FmpzMpolyAt st' res resP ⋆ array (t := i32) expPtr es ⋆
        FmpzMpolyAt st' a A ⋆ R) m' (by framecalc using hMono2)
      exact (hCont rc st' ar' resP m' hRc hStep).1 h1 hNv hEv (by framecalc using hC)
    · have hMono1 := sep_mono (P := FmpzMpolyAt st a A) (P' := FmpzMpolyAt st' a A)
        (fun _ => FmpzMpolyAt.mono hStep.2.1) (by framecalc using hm' : (FmpzMpolyAt st a A ⋆ _) m')
      have hMono2 := sep_mono (P := FP st) (P' := FP st')
        (fun _ => hFPMono st st' _ hStep.2.1) (by framecalc using hMono1 : (FP st ⋆ _) m')
      have hC := hRe st' ar' (FmpzMpolySlot res ⋆ array (t := i32) expPtr es ⋆
        FmpzMpolyAt st' a A ⋆ R) m' (by framecalc using hMono2)
      exact (hCont rc st' ar' resP m' hRc hStep).2 h0 (by framecalc using hC)

theorem vieta_mpoly_add_inplace_step {L : CaCtxLayout} {ctx res b : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {A B : FmpzMpoly}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (BitVec 64 × Unit) → Mem 64 → Prop} {E : XPost}
    (hst : st.Wf) (har : ar.Wf) (hNvLt : A.nvars < 2 ^ 64) (hNv : A.nvars = B.nvars)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FmpzMpolyAt st res A ⋆ FmpzMpolyAt st b B ⋆ R) m)
    (hCont : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resP : FmpzMpoly)
      (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → resP.nvars = A.nvars →
        (∀ v, evalMpolyC resP v = CComplex.cAdd (evalMpolyC A v) (evalMpolyC B v)) →
        (CaCtxFullAt L ctx st' ar' cs ⋆ FmpzMpolyAt st' res resP ⋆ FmpzMpolyAt st' b B ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaCtxFullAt L ctx st' ar' cs ⋆ FmpzMpolySlot res ⋆ FmpzMpolyAt st' b B ⋆ R) m' →
        Q (0#64, ()) m')) :
    CaDeps.fmpzMpolyAddSpec (L.polyPtr, res, res, b, ()) m Q E := by
  obtain ⟨FP, hSp, hFPMono, hRe⟩ := caCtxFullAt_split_poly (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (FmpzMpolyAt st res A ⋆ FmpzMpolyAt st b B ⋆ R)) m)
  obtain ⟨mA, mRest, hEq, hd, hA, hRest⟩ := sep_iff.mp
    (by framecalc using hSp : (FmpzMpolyAt st res A ⋆
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FP st ⋆ FmpzMpolyAt st b B ⋆ R)) m)
  let dRes : BitVec 64 → Prop := fun k => k ∈ mA
  have hWD : (WithDom (if res = res then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes ⋆
      (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆ FP st ⋆ FmpzMpolyAt st b B ⋆ R)) m := by
    rw [← hEq]; exact sep_iff.mpr ⟨mA, mRest, rfl, hd, ⟨by simp [hA], fun _ => Iff.rfl⟩, hRest⟩
  refine ⟨L.poolPtr, L.arenaPtr, st, ar, A, B, dRes, FP st ⋆ FmpzMpolyAt st b B ⋆ R,
    hst, har, hNvLt, hNv, ?_, fun rc st' ar' dRes' resP m' hRc hStep _ => ?_⟩
  · obtain ⟨m1, m2, rfl, hd1, h1, h2⟩ := sep_iff.mp (by framecalc using hWD :
      ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆
        WithDom (if res = res then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes) ⋆
        (FP st ⋆ FmpzMpolyAt st b B ⋆ R)) m)
    have hRdB : FmpzMpolyReads st m2 b B := by
      obtain ⟨mB, mB2, rfl, hdB, hB, _⟩ :=
        sep_iff.mp (by framecalc using h2 : (FmpzMpolyAt st b B ⋆ _) m2)
      exact ⟨mB, memSub_union_left hdB, hB⟩
    have h3 : ((CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr st ar ⋆
        WithDom (if res = res then FmpzMpolyAt st res A else FmpzMpolySlot res) dRes) ⋆
        (fun mR => (res ≠ res → FmpzMpolyReads st mR res A) ∧ FmpzMpolyReads st mR b B ∧
        (FP st ⋆ FmpzMpolyAt st b B ⋆ R) mR)) (m1.union m2) :=
      sep_iff.mpr ⟨m1, m2, rfl, hd1, h1, ⟨fun h => absurd rfl h, hRdB, h2⟩⟩
    exact h3
  · refine ⟨fun h1 hNv' hEv hm' => ?_, fun h0 hm' => ?_⟩
    · have hUn := sep_mono (P := WithDom (FmpzMpolyAt st' res resP) dRes')
        (P' := FmpzMpolyAt st' res resP) (fun _ h => h.1)
        (by framecalc using hm' : (WithDom (FmpzMpolyAt st' res resP) dRes' ⋆ _) m')
      have hMono := sep_mono (P := FmpzMpolyAt st b B) (P' := FmpzMpolyAt st' b B)
        (fun _ => FmpzMpolyAt.mono hStep.2.1) (by framecalc using hUn : (FmpzMpolyAt st b B ⋆ _) m')
      have hMonoFP := sep_mono (P := FP st) (P' := FP st')
        (fun _ => hFPMono st st' _ hStep.2.1) (by framecalc using hMono : (FP st ⋆ _) m')
      have hC := hRe st' ar' (FmpzMpolyAt st' res resP ⋆ FmpzMpolyAt st' b B ⋆ R) m'
        (by framecalc using hMonoFP)
      exact (hCont rc st' ar' resP m' hRc hStep).1 h1 hNv' hEv (by framecalc using hC)
    · have hUn := sep_mono (P := WithDom (FmpzMpolySlot res) dRes')
        (P' := FmpzMpolySlot res) (fun _ h => h.1)
        (by framecalc using hm' : (WithDom (FmpzMpolySlot res) dRes' ⋆ _) m')
      have hMono := sep_mono (P := FmpzMpolyAt st b B) (P' := FmpzMpolyAt st' b B)
        (fun _ => FmpzMpolyAt.mono hStep.2.1) (by framecalc using hUn : (FmpzMpolyAt st b B ⋆ _) m')
      have hMonoFP := sep_mono (P := FP st) (P' := FP st')
        (fun _ => hFPMono st st' _ hStep.2.1) (by framecalc using hMono : (FP st ⋆ _) m')
      have hC := hRe st' ar' (FmpzMpolySlot res ⋆ FmpzMpolyAt st' b B ⋆ R) m'
        (by framecalc using hMonoFP)
      exact (hCont rc st' ar' resP m' hRc hStep).2 h0 (by framecalc using hC)

def vieta_rcp (cpPtr cPtr dH extsPtr : BitVec 64) (n cap : Nat)
    (cpAll eXs : List (BitVec 64)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cell64 cpPtr cPtr ⋆ cell64 (cpPtr + 8#64) dH ⋆
  cell64 (cpPtr + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
  cell64 (cpPtr + 24#64) (BitVec.ofNat 64 cap) ⋆
  array64 cPtr cpAll ⋆ array64 extsPtr eXs ⋆ R

theorem vieta_region_to_array64 {a : BitVec 64} {n : Nat} {FR : Mem 64 → Prop} {m : Mem 64}
    (h : 8 * n ≤ 2 ^ 64) (hm : (region a (8 * n) ⋆ FR) m) :
    ∃ xs : List (BitVec 64), xs.length = n ∧ (array64 a xs ⋆ FR) m := by
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64C n a h h1
  exact ⟨xs, hlen, sep_iff.mpr ⟨m1, m2, rfl, hd, hxs, h2⟩⟩

theorem vieta_load_rcp_cp {cpPtr cPtr dH extsPtr : BitVec 64} {n cap i : Nat}
    {cpAll eXs : List (BitVec 64)} {R FR : Mem 64 → Prop} {m : Mem 64}
    (hi : i < cpAll.length)
    (hm : (vieta_rcp cpPtr cPtr dH extsPtr n cap cpAll eXs R ⋆ FR) m) :
    loadVal m i64 (cPtr + BitVec.ofNat 64 (8 * i)) = some (cpAll[i]'hi) := by
  unfold vieta_rcp at hm
  exact loadVal_array64 (a := cPtr) (m := m) hi
    (by framecalc using hm : (array64 cPtr cpAll ⋆ (cell64 cpPtr cPtr ⋆ cell64 (cpPtr + 8#64) dH ⋆
      cell64 (cpPtr + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
      cell64 (cpPtr + 24#64) (BitVec.ofNat 64 cap) ⋆ array64 extsPtr eXs ⋆ R ⋆ FR)) m)

theorem vieta_load_rcp_ptr {cpPtr cPtr dH extsPtr : BitVec 64} {n cap : Nat}
    {cpAll eXs : List (BitVec 64)} {R FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (vieta_rcp cpPtr cPtr dH extsPtr n cap cpAll eXs R ⋆ FR) m) :
    loadVal m i64 cpPtr = some cPtr := by
  unfold vieta_rcp at hm; exact loadVal_cell64 (by framecalc using hm)

theorem vieta_load_rcp_len {cpPtr cPtr dH extsPtr : BitVec 64} {n cap : Nat}
    {cpAll eXs : List (BitVec 64)} {R FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (vieta_rcp cpPtr cPtr dH extsPtr n cap cpAll eXs R ⋆ FR) m) :
    loadVal m i64 (cpPtr + 16#64) = some (BitVec.ofNat 64 (n + 1)) := by
  unfold vieta_rcp at hm; exact loadVal_cell64 (by framecalc using hm)

theorem vieta_load_rcp_ex {cpPtr cPtr dH extsPtr : BitVec 64} {n cap i : Nat}
    {cpAll eXs : List (BitVec 64)} {R FR : Mem 64 → Prop} {m : Mem 64}
    (hi : i < eXs.length)
    (hm : (vieta_rcp cpPtr cPtr dH extsPtr n cap cpAll eXs R ⋆ FR) m) :
    loadVal m i64 (extsPtr + BitVec.ofNat 64 (8 * i)) = some (eXs[i]'hi) := by
  unfold vieta_rcp at hm
  exact loadVal_array64 (a := extsPtr) (m := m) hi
    (by framecalc using hm : (array64 extsPtr eXs ⋆ (cell64 cpPtr cPtr ⋆ cell64 (cpPtr + 8#64) dH ⋆
      cell64 (cpPtr + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
      cell64 (cpPtr + 24#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr cpAll ⋆ R ⋆ FR)) m)

theorem vieta_retire_pre {L : CaCtxLayout}
  {ctx eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {eXs qhs : List (BitVec 64)} {us : List (BitVec 32)} {n : Nat}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hnLt : n < 2 ^ 24) (heLen : eXs.length = n) (hqLen : qhs.length = n + 1)
      (huLen : us.length = n)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ array64 eidxs eXs ⋆ region gens (40 * n) ⋆
      array64 qCoeffs qhs ⋆ region hArr (40 * (n + 1)) ⋆ region tmpPtr 40 ⋆
      array (t := i32) unitExp us ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ FR) m := by
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (array64 eidxs eXs ⋆ region gens (40 * n) ⋆
      array64 qCoeffs qhs ⋆ region hArr (40 * (n + 1)) ⋆ region tmpPtr 40 ⋆
      array (t := i32) unitExp us ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆ FR)) m)
  have h1 := sep_mono (P := array64 eidxs eXs) (P' := region eidxs (8 * n))
    (fun _ h => by rw [← heLen]; exact vieta_array64_to_region (by omega) h)
    (by framecalc using hSp : (array64 eidxs eXs ⋆ _) m)
  have h2 := sep_mono (P := array64 qCoeffs qhs) (P' := region qCoeffs (8 * (n + 1)))
    (fun _ h => by rw [← hqLen]; exact vieta_array64_to_region (by omega) h)
    (by framecalc using h1 : (array64 qCoeffs qhs ⋆ _) m)
  have h3 := sep_mono (P := array (t := i32) unitExp us) (P' := region unitExp (4 * n))
    (fun _ h => by rw [← huLen]; exact vieta_array32_to_region (by omega) h)
    (by framecalc using h2 : (array (t := i32) unitExp us ⋆ _) m)
  have h4 :=
    sep_mono (P := array (t := i32) zeroExp (List.replicate n 0#32)) (P' := region zeroExp (4 * n))
    (fun _ h => by simpa using vieta_array32_to_region (by simp; omega) h)
    (by framecalc using h3 : (array (t := i32) zeroExp (List.replicate n 0#32) ⋆ _) m)
  obtain ⟨a1, ha1, he1, m1⟩ :=
    vieta_retire_region (m := m) har (by omega : 8 * n ≤ 2 ^ 64) (by framecalc using h4)
  obtain ⟨a2, ha2, he2, m2⟩ :=
    vieta_retire_region (m := m) ha1 (by omega : 40 * n ≤ 2 ^ 64) (by framecalc using m1)
  obtain ⟨a3, ha3, he3, m3⟩ :=
    vieta_retire_region (m := m) ha2 (by omega : 8 * (n + 1) ≤ 2 ^ 64) (by framecalc using m2)
  obtain ⟨a4, ha4, he4, m4⟩ :=
    vieta_retire_region (m := m) ha3 (by omega : 40 * (n + 1) ≤ 2 ^ 64) (by framecalc using m3)
  obtain ⟨a5, ha5, he5, m5⟩ :=
    vieta_retire_region (m := m) ha4 (by omega : 40 ≤ 2 ^ 64) (by framecalc using m4)
  obtain ⟨a6, ha6, he6, m6⟩ :=
    vieta_retire_region (m := m) ha5 (by omega : 4 * n ≤ 2 ^ 64) (by framecalc using m5)
  obtain ⟨a7, ha7, he7, m7⟩ :=
    vieta_retire_region (m := m) ha6 (by omega : 4 * n ≤ 2 ^ 64) (by framecalc using m6)
  exact ⟨a7, ha7, ArenaState.Extends.trans he1 (ArenaState.Extends.trans he2
    (ArenaState.Extends.trans he3 (ArenaState.Extends.trans he4
      (ArenaState.Extends.trans he5 (ArenaState.Extends.trans he6 he7))))),
    hRe a7 FR m (by framecalc using m7)⟩

theorem vieta_retire_l4 {L : CaCtxLayout}
  {ctx eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {eXs qhs : List (BitVec 64)} {gs hs : List FmpzMpoly} {us : List (BitVec 32)} {n k : Nat}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hnLt : n < 2 ^ 24) (hk : k ≤ n)
    (heLen : eXs.length = n) (hqLen : qhs.length = n + 1) (huLen : us.length = n)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ array64 eidxs eXs ⋆
      region gens (40 * k) ⋆ FmpzMpolyArrayAt st (gens + BitVec.ofNat 64 (40 * k)) gs ⋆
      array64 qCoeffs qhs ⋆ FmpzMpolyArrayAt st hArr hs ⋆ FmpzMpolySlot tmpPtr ⋆
      array (t := i32) unitExp us ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ FR) m := by
  obtain ⟨arS, harS, hES, hmS⟩ :=
    vieta_retire_scratch5 (m := m) (hPtr := hArr) (hs := hs) (qhs := qhs) (us := us)
    (zs := List.replicate n 0#32) har (by omega) (by omega) (by simp; omega) (by framecalc using hm)
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena (by framecalc using hmS :
    (CaCtxFullAt L ctx st arS cs ⋆ (array64 eidxs eXs ⋆ region gens (40 * k) ⋆
      FmpzMpolyArrayAt st (gens + BitVec.ofNat 64 (40 * k)) gs ⋆ FR)) m)
  have hE := sep_mono (P := array64 eidxs eXs) (P' := region eidxs (8 * n))
    (fun _ h => by rw [← heLen]; exact vieta_array64_to_region (by omega) h)
    (by framecalc using hSp : (array64 eidxs eXs ⋆ _) m)
  obtain ⟨a1, ha1, he1, m1⟩ :=
    vieta_retire_region (m := m) harS (by omega : 8 * n ≤ 2 ^ 64) (by framecalc using hE)
  obtain ⟨a2, ha2, he2, m2⟩ :=
    vieta_retire_region (m := m) ha1 (by omega : 40 * k ≤ 2 ^ 64) (by framecalc using m1)
  obtain ⟨a3, ha3, he3, m3⟩ := vieta_mpolyArray_retire (m := m) ha2 (by framecalc using m2)
  exact
    ⟨a3, ha3,
      ArenaState.Extends.trans hES
        (ArenaState.Extends.trans he1 (ArenaState.Extends.trans he2 he3)),
    hRe a3 FR m (by framecalc using m3)⟩

theorem vieta_i32_bytes_le : i32.bytes ≤ 2 ^ 64 := by
  have : i32.bytes = 4 := by decide
  omega

theorem vieta_mul_bv (x : BitVec 64) (c : Nat) (hc : c ≤ 96) (hx : x.toNat < 2 ^ 25) :
    x * BitVec.ofNat 64 c = BitVec.ofNat 64 (c * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    have hmul : c * x.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul hc (Nat.le_of_lt hx)) (by omega)
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mul_comm, Nat.mod_eq_of_lt hmul])

theorem vieta_sep_comm_assoc {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : ((B ⋆ A) ⋆ C) m := by framecalc using h

theorem vieta_retire_one_fail {L : CaCtxLayout}
  {ctx eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {eXs qhs : List (BitVec 64)} {us : List (BitVec 32)} {n : Nat}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hnLt : n < 2 ^ 24) (heLen : eXs.length = n) (hqLen : qhs.length = n + 1)
      (huLen : us.length = n)
    (hm :
      (CaCtxFullAt L ctx st ar cs ⋆ FmpzMpolySlot hArr ⋆ array64 eidxs eXs ⋆ region gens (40 * n) ⋆
      array64 qCoeffs qhs ⋆ FmpzMpolyArrayAt st (hArr + 40#64) (List.replicate n ⟨n, []⟩) ⋆
      region tmpPtr 40 ⋆ array (t := i32) unitExp us ⋆
        array (t := i32) zeroExp (List.replicate n 0#32) ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ FR) m := by
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ (FmpzMpolySlot hArr ⋆ array64 eidxs eXs ⋆ region gens (40 * n) ⋆
      array64 qCoeffs qhs ⋆ FmpzMpolyArrayAt st (hArr + 40#64) (List.replicate n ⟨n, []⟩) ⋆
      region tmpPtr 40 ⋆ array (t := i32) unitExp us ⋆
        array (t := i32) zeroExp (List.replicate n 0#32) ⋆ FR)) m)
  have h1 := sep_mono (P := array64 eidxs eXs) (P' := region eidxs (8 * n))
    (fun _ h => by rw [← heLen]; exact vieta_array64_to_region (by omega) h)
    (by framecalc using hSp : (array64 eidxs eXs ⋆ _) m)
  have h2 := sep_mono (P := array64 qCoeffs qhs) (P' := region qCoeffs (8 * (n + 1)))
    (fun _ h => by rw [← hqLen]; exact vieta_array64_to_region (by omega) h)
    (by framecalc using h1 : (array64 qCoeffs qhs ⋆ _) m)
  have h3 := sep_mono (P := array (t := i32) unitExp us) (P' := region unitExp (4 * n))
    (fun _ h => by rw [← huLen]; exact vieta_array32_to_region (by omega) h)
    (by framecalc using h2 : (array (t := i32) unitExp us ⋆ _) m)
  have h4 :=
    sep_mono (P := array (t := i32) zeroExp (List.replicate n 0#32)) (P' := region zeroExp (4 * n))
    (fun _ h => by simpa using vieta_array32_to_region (by simp; omega) h)
    (by framecalc using h3 : (array (t := i32) zeroExp (List.replicate n 0#32) ⋆ _) m)
  obtain ⟨a1, ha1, he1, m1⟩ :=
    vieta_retire_region (m := m) har (by omega : 8 * n ≤ 2 ^ 64) (by framecalc using h4)
  obtain ⟨a2, ha2, he2, m2⟩ :=
    vieta_retire_region (m := m) ha1 (by omega : 40 * n ≤ 2 ^ 64) (by framecalc using m1)
  obtain ⟨a3, ha3, he3, m3⟩ :=
    vieta_retire_region (m := m) ha2 (by omega : 8 * (n + 1) ≤ 2 ^ 64) (by framecalc using m2)
  obtain ⟨a4, ha4, he4, m4⟩ := vieta_retire_slot (m := m) ha3 (by framecalc using m3)
  obtain ⟨a5, ha5, he5, m5⟩ := vieta_mpolyArray_retire (m := m) ha4 (by framecalc using m4)
  obtain ⟨a6, ha6, he6, m6⟩ :=
    vieta_retire_region (m := m) ha5 (by omega : 40 ≤ 2 ^ 64) (by framecalc using m5)
  obtain ⟨a7, ha7, he7, m7⟩ :=
    vieta_retire_region (m := m) ha6 (by omega : 4 * n ≤ 2 ^ 64) (by framecalc using m6)
  obtain ⟨a8, ha8, he8, m8⟩ :=
    vieta_retire_region (m := m) ha7 (by omega : 4 * n ≤ 2 ^ 64) (by framecalc using m7)
  exact ⟨a8, ha8, ArenaState.Extends.trans he1 (ArenaState.Extends.trans he2
    (ArenaState.Extends.trans he3 (ArenaState.Extends.trans he4
      (ArenaState.Extends.trans he5
        (ArenaState.Extends.trans he6 (ArenaState.Extends.trans he7 he8)))))),
    hRe a8 FR m (by framecalc using m8)⟩

theorem vieta_mpolyArray_append {st : PoolState} {p : BitVec 64}
    {xs ys : List FmpzMpoly} {m : Mem 64} :
    FmpzMpolyArrayAt st p (xs ++ ys) m ↔
      (FmpzMpolyArrayAt st p xs ⋆ FmpzMpolyArrayAt st (p + BitVec.ofNat 64 (40 * xs.length)) ys)
        m := by
  induction xs generalizing p m with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, FmpzMpolyArrayAt]
    exact ⟨fun h => by framecalc using h, fun h => by framecalc using h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, FmpzMpolyArrayAt]
    have hAddr : p + 40#64 + BitVec.ofNat 64 (40 * rest.length) =
        p + BitVec.ofNat 64 (40 * (rest.length + 1)) := by
      rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
        ← BitVec.ofNat_add]
      congr 2; omega
    constructor
    · intro h
      have h1 := sep_mono (P := FmpzMpolyArrayAt st (p + 40#64) (rest ++ ys))
        (P' :=
          FmpzMpolyArrayAt st (p + 40#64) rest ⋆
            FmpzMpolyArrayAt st (p + 40#64 + BitVec.ofNat 64 (40 * rest.length)) ys)
        (fun _ => ih.mp)
          (by framecalc using h : (FmpzMpolyArrayAt st (p + 40#64) (rest ++ ys) ⋆ _) m)
      rw [hAddr] at h1; framecalc using h1
    · intro h
      have h1 : ((FmpzMpolyArrayAt st (p + 40#64) rest ⋆
          FmpzMpolyArrayAt st (p + 40#64 + BitVec.ofNat 64 (40 * rest.length)) ys) ⋆
            FmpzMpolyAt st p x) m := by
        rw [hAddr]; framecalc using h
      have h2 := sep_mono
        (P := FmpzMpolyArrayAt st (p + 40#64) rest ⋆
              FmpzMpolyArrayAt st (p + 40#64 + BitVec.ofNat 64 (40 * rest.length)) ys)
        (P' := FmpzMpolyArrayAt st (p + 40#64) (rest ++ ys))
        (fun _ => ih.mpr) h1
      framecalc using h2

theorem vieta_bi_mul_step {L : CaCtxLayout} {ctx a b : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {za zb : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : (BitVec 64 × Unit) → Mem 64 → Prop} {E : XPost}
    (hst : st.Wf) (ha : BigInt.Denotes st a za) (hb : BigInt.Denotes st b zb)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ R) m)
    (hCont : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' → (res = 0#64 ∨ BigInt.Denotes st' res (za * zb)) →
      (CaCtxFullAt L ctx st' ar cs ⋆ R) m' → Q (res, ()) m') :
    biMulOomSpec (L.poolPtr, a, b, ()) m Q E := by
  obtain ⟨FP, hSp, hMono, hRe⟩ := caCtxFullAt_split_pool hm
  refine ⟨st, za, zb, FP st ⋆ R, hst, ha, hb, by framecalc using hSp,
    fun res st' m' hst' hExt hRes hm' => ?_⟩
  have hM := sep_mono (P := FP st) (P' := FP st') (fun _ => hMono st st' _ hExt)
    (by framecalc using hm' : (FP st ⋆ _) m')
  exact hCont res st' m' hst' hExt hRes (hRe st' R m' (by framecalc using hM))

theorem vieta_one_ne_zero : (1#64 : BitVec 64) ≠ 0 := by
  intro h; have := congrArg BitVec.toNat h; simp at this

theorem vieta_rat_mul_comm_assoc (a b c : Rat) : a * b * c = a * c * b := by grind
theorem vieta_c_add_mul1 (a b c : CComplex) : a + b * ((1 : CComplex) * c) = a + c * b := by grind
theorem vieta_c_add_mul_one (a b c : CComplex) : a + b * (c * (1 : CComplex)) = a + c * b := by
  grind
theorem vieta_c_add_zero_mul (a b : CComplex) : a = a + (0 : CComplex) * b := by grind
theorem vieta_load_rcp_den {cpPtr cPtr dH extsPtr : BitVec 64} {n cap : Nat}
    {cpAll eXs : List (BitVec 64)} {R FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (vieta_rcp cpPtr cPtr dH extsPtr n cap cpAll eXs R ⋆ FR) m) :
    loadVal m i64 (cpPtr + 8#64) = some dH := by
  unfold vieta_rcp at hm; exact loadVal_cell64 (by framecalc using hm)

theorem vieta_c_zero_add_one_mul :
    CComplex.cAdd (0, 0) (CComplex.cMul (CReal.ofRat ((1 : Int) : Rat), 0) (1, 0)) = (1, 0) := by
  have h1 : (CReal.ofRat ((1 : Int) : Rat), (0 : CReal)) = (1 : CComplex) := by
    change (CReal.ofRat 1, (0 : CReal)) = (1, 0); simp [CReal.ofRat_one]
  rw [h1]; change (0 : CComplex) + 1 * 1 = 1; grind

theorem vieta_c_one_mul_add0 : (1 : CComplex) * 1 + 0 = 1 := by grind

theorem vieta_harr_step {st : PoolState} {hArr : BitVec 64} {n k : Nat}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyAt st (hArr + BitVec.ofNat 64 (40 * (k + 1))) ⟨n, []⟩ ⋆
      FmpzMpolyArrayAt st (hArr + 40#64) (List.replicate k ⟨n, []⟩) ⋆ FR) m) :
    (FmpzMpolyArrayAt st (hArr + 40#64) (List.replicate (k + 1) ⟨n, []⟩) ⋆ FR) m := by
  have hAddrApp : hArr + 40#64 + BitVec.ofNat 64 (40 * k) =
      hArr + BitVec.ofNat 64 (40 * (k + 1)) := by
    rw [BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
        ← BitVec.ofNat_add, show 40 + 40 * k = 40 * (k + 1) by omega]
  have hRepEq : List.replicate (k + 1) (⟨n, []⟩ : FmpzMpoly) =
      List.replicate k ⟨n, []⟩ ++ [⟨n, []⟩] := by
    rw [List.replicate_succ']
  have hApp := sep_mono
    (P := FmpzMpolyArrayAt st (hArr + 40#64) (List.replicate k ⟨n, []⟩) ⋆
          FmpzMpolyAt st (hArr + BitVec.ofNat 64 (40 * (k + 1))) ⟨n, []⟩)
    (P' := FmpzMpolyArrayAt st (hArr + 40#64) (List.replicate (k + 1) ⟨n, []⟩))
    (fun m0 h0 => by
      rw [hRepEq, vieta_mpolyArray_append, List.length_replicate, hAddrApp]
      dsimp only [FmpzMpolyArrayAt]; framecalc using h0)
    (by framecalc using hm : ((FmpzMpolyArrayAt st (hArr + 40#64) (List.replicate k ⟨n, []⟩) ⋆
          FmpzMpolyAt st (hArr + BitVec.ofNat 64 (40 * (k + 1))) ⟨n, []⟩) ⋆ FR) m)
  framecalc using hApp

theorem vieta_ctx_load_poly {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FR) m) : loadVal m i64 ctx = some L.polyPtr := by
  obtain ⟨_, h⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using h)

theorem vieta_ctx_load_fields {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FR) m) : loadVal m i64 (ctx + 48#64) = some L.fieldsPtr :=
      by
  obtain ⟨_, h⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using h)

theorem vieta_ctx_load_fieldLen {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FR) m) :
    loadVal m i64 (ctx + 56#64) = some (BitVec.ofNat 64 cs.fields.length) := by
  obtain ⟨_, h⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using h)

theorem vieta_ctx_load_fieldCap {L : CaCtxLayout} {ctx : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {FR : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ FR) m) :
    loadVal m i64 (ctx + 64#64) = some (BitVec.ofNat 64 L.fieldCap) := by
  obtain ⟨_, h⟩ := caCtxFullAt_unpack hm; exact loadVal_cell64 (by framecalc using h)

theorem vieta_bv_sub1_toNat (x : BitVec 64) (hx : 0 < x.toNat) :
    (x - 1).toNat = x.toNat - 1 := by
  rw [show (1 : BitVec 64) = 1#64 from rfl, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
  simp

theorem vieta_bv_sub_toNat (a b : BitVec 64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; exact h)

theorem vieta_loop4b_arith (n kv hsBLen jv : Nat)
    (hnLt : n < 2 ^ 24) (hkvPos : 0 < kv) (hkvLe : kv ≤ n) (hhsBLen : hsBLen = n + 1)
    (hjv1 : 1 ≤ jv) (hjvLeK : jv ≤ (kv - 1) + 1) :
    jv - 1 < hsBLen ∧ jv < hsBLen ∧ jv - 1 ≤ n ∧ jv ≤ n ∧ jv < 2 ^ 25 ∧
    jv - 1 < 2 ^ 25 ∧ jv + 1 < 2 ^ 64 ∧ 1 ≤ jv + 1 ∧ jv + 1 ≤ (kv - 1) + 2 ∧
    n - (kv - 1) = (n - kv) + 1 ∧ jv = (jv - 1) + 1 ∧
    n - 1 - (n - kv) = kv - 1 ∧ jv - 1 < jv ∧ jv ≤ (kv - 1) + 1 ∧ n < 2 ^ 64 := by
  omega

theorem vieta_loop4c_arith (n kv qhsLen hsBLen jv jvC : Nat)
    (hnLt : n < 2 ^ 24) (hkvPos : 0 < kv) (hkvLe : kv ≤ n)
    (hqhsLen : qhsLen = n + 1) (hhsBLen : hsBLen = n + 1)
    (hjvEq : jv = (kv - 1) + 2) (hjvCLeK : jvC ≤ (kv - 1) + 1) :
    let qIdx := n - ((kv - 1) + 1) + jvC
    qIdx < qhsLen ∧ qIdx ≤ n ∧ n - kv + jvC < 2 ^ 64 ∧ qIdx < 2 ^ 25 ∧
    jvC < hsBLen ∧ jvC ≤ n ∧ jvC < 2 ^ 25 ∧ jvC + 1 < 2 ^ 64 ∧
    jvC + 1 ≤ (kv - 1) + 2 ∧ jvC < jv ∧ kv - 1 ≤ n ∧ n < 2 ^ 64 ∧
    n - kv + jvC = qIdx := by
  dsimp only; omega

theorem vieta_mul40_step (k : Nat) (hk : 0 < k) : 40 * (k - 1) + 40 = 40 * k := by omega

theorem vieta_eq_k2 (k j : Nat) (hk : 0 < k) (h1 : j ≤ (k - 1) + 2) (h2 : ¬(j ≤ k)) :
    j = (k - 1) + 2 := by omega

theorem vieta_retire_l4c_oom {L : CaCtxLayout}
  {ctx eidxs gens qCoeffs hArr tmpPtr unitExp zeroExp : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {eXs qhs : List (BitVec 64)} {gs hs : List FmpzMpoly} {us : List (BitVec 32)} {n k : Nat}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hnLt : n < 2 ^ 24) (hk : 0 < k) (hkLe : k ≤ n)
    (heLen : eXs.length = n) (hqLen : qhs.length = n + 1) (huLen : us.length = n)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ array64 eidxs eXs ⋆
      region gens (40 * (k - 1)) ⋆ FmpzMpolySlot (gens + BitVec.ofNat 64 (40 * (k - 1))) ⋆
      FmpzMpolyArrayAt st (gens + BitVec.ofNat 64 (40 * k)) gs ⋆
      array64 qCoeffs qhs ⋆ FmpzMpolyArrayAt st hArr hs ⋆ FmpzMpolySlot tmpPtr ⋆
      array (t := i32) unitExp us ⋆ array (t := i32) zeroExp (List.replicate n 0#32) ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ FR) m := by
  obtain ⟨arS, harS, hES, hmS⟩ :=
    vieta_retire_scratch5 (m := m) (hPtr := hArr) (hs := hs) (qhs := qhs)
    (tmpPtr := tmpPtr) (us := us) (zs := List.replicate n 0#32) har (by omega) (by omega)
      (by simp; omega)
    (by framecalc using hm)
  obtain ⟨FA, hSp, hRe⟩ := caCtxFullAt_split_arena (by framecalc using hmS :
    (CaCtxFullAt L ctx st arS cs ⋆ (array64 eidxs eXs ⋆ region gens (40 * (k - 1)) ⋆
      FmpzMpolySlot (gens + BitVec.ofNat 64 (40 * (k - 1))) ⋆
      FmpzMpolyArrayAt st (gens + BitVec.ofNat 64 (40 * k)) gs ⋆ FR)) m)
  have hE := sep_mono (P := array64 eidxs eXs) (P' := region eidxs (8 * n))
    (fun _ h => by rw [← heLen]; exact vieta_array64_to_region (by omega) h)
    (by framecalc using hSp : (array64 eidxs eXs ⋆ _) m)
  obtain ⟨a1, ha1, he1, m1⟩ :=
    vieta_retire_region (m := m) harS (by omega : 8 * n ≤ 2 ^ 64) (by framecalc using hE)
  obtain ⟨a2, ha2, he2, m2⟩ :=
    vieta_retire_region (m := m) ha1 (by omega : 40 * (k - 1) ≤ 2 ^ 64) (by framecalc using m1)
  obtain ⟨a3, ha3, he3, m3⟩ := vieta_retire_slot (m := m) ha2 (by framecalc using m2)
  obtain ⟨a4, ha4, he4, m4⟩ := vieta_mpolyArray_retire (m := m) ha3 (by framecalc using m3)
  exact ⟨a4, ha4, ArenaState.Extends.trans hES (ArenaState.Extends.trans he1
    (ArenaState.Extends.trans he2 (ArenaState.Extends.trans he3 he4))),
    hRe a4 FR m (by framecalc using m4)⟩

theorem vieta_commit_field14 {L : CaCtxLayout} {ctx fidxOut wOld extPtr idealPtr hScale : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {eXs : List (BitVec 64)} {gs : List FmpzMpoly} {den : Nat} {qs : FmpzPoly}
    {FR : Mem 64 → Prop} {m : Mem 64}
    (hLenEq : gs.length = eXs.length) (hCapLt : eXs.length < 2 ^ 30)
    (hScaleDen : BigInt.Denotes st hScale (den : Int))
    (hfWf : CaFieldEntry.Wf cs.exts (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs))
    (hm : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆
      region (L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)) 96 ⋆
      array64 extPtr eXs ⋆ FmpzMpolyArrayAt st idealPtr gs ⋆ cell64 fidxOut wOld ⋆ FR) m) :
    let p := L.fieldsPtr + BitVec.ofNat 64 (96 * cs.fields.length)
    let nBv := BitVec.ofNat 64 eXs.length
    let m1 := storeMem m i64 p 2#64
    let m2 := storeMem m1 i64 (p + 8#64) nBv
    let m3 := storeMem m2 i64 (p + 16#64) extPtr
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) 3#64
    let m6 := storeMem m5 i64 (p + 40#64) 0#64
    let m7 := storeMem m6 i64 (p + 48#64) 0#64
    let m8 := storeMem m7 i64 (p + 56#64) idealPtr
    let m9 := storeMem m8 i64 (p + 64#64) nBv
    let m10 := storeMem m9 i64 (p + 72#64) nBv
    let m11 := storeMem m10 i64 (p + 80#64) 1#64
    let m12 := storeMem m11 i64 (p + 88#64) hScale
    let m13 := storeMem m12 i64 (ctx + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1))
    let m14 := storeMem m13 i64 fidxOut (BitVec.ofNat 64 cs.fields.length)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ storeOk m8 i64 (p + 64#64) ∧
    storeOk m9 i64 (p + 72#64) ∧ storeOk m10 i64 (p + 80#64) ∧ storeOk m11 i64 (p + 88#64) ∧
    storeOk m12 i64 (ctx + 56#64) ∧ storeOk m13 i64 fidxOut ∧
    (CaCtxFullAt L ctx st ar
      { cs with fields := cs.fields ++ [.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs] } ⋆
     cell64 fidxOut (BitVec.ofNat 64 cs.fields.length) ⋆ FR) m14 := by
  intro p nBv m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14
  have h12 := vieta_store_field12 (st := st) (p := p) (extPtr := extPtr) (idealPtr := idealPtr)
    (hScale := hScale) (eXs := eXs) (gs := gs) (den := den) (qs := qs)
    (FR := CaCtxCoreAt L ctx st ar cs 1 0 ⋆ cell64 fidxOut wOld ⋆ FR) (m := m)
    hLenEq hCapLt hScaleDen (by framecalc using hm)
  obtain ⟨ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, hm12⟩ := h12
  have hm12' : (CaFieldFullAt st p (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs) ⋆
      (CaCtxCoreAt L ctx st ar cs 1 0 ⋆ cell64 fidxOut wOld ⋆ FR)) m12 := hm12
  obtain ⟨hokFL, hmComm⟩ := caCtxCoreAt_10_commit_field hfWf (fun h => by cases h)
    (by framecalc using hm12' : (CaCtxCoreAt L ctx st ar cs 1 0 ⋆
      CaFieldFullAt st p (.mpoly (eXs.map BitVec.toNat) gs true (den : Int) qs) ⋆
      (cell64 fidxOut wOld ⋆ FR)) m12)
  rw [show storeMem m12 i64 (ctx + 56#64) (BitVec.ofNat 64 (cs.fields.length + 1)) = m13 from rfl]
    at hmComm
  obtain ⟨hokFO, hmDone⟩ := store_cell64 (BitVec.ofNat 64 cs.fields.length)
    (by framecalc using hmComm : (cell64 fidxOut wOld ⋆ _) m13)
  rw [show storeMem m13 i64 fidxOut (BitVec.ofNat 64 cs.fields.length) = m14 from rfl] at hmDone
  exact
    ⟨ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, hokFL, hokFO, by
        framecalc using hmDone⟩

theorem vieta_sep_rot {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (C ⋆ (A ⋆ B)) m := by framecalc using h

theorem vieta_retire_opaque {arenaPtr : BitVec 64} {ar : ArenaState}
    {P FR : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (FlintArenaAt arenaPtr ar ⋆ P ⋆ FR) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (FlintArenaAt arenaPtr ar' ⋆ FR) m := by
  obtain ⟨mP, mR, rfl, hd, _, hR⟩ := sep_iff.mp
    (by framecalc using hm : (P ⋆ (FlintArenaAt arenaPtr ar ⋆ FR)) m)
  have hDom : (MemDom (fun k => k ∈ mP) ⋆ (FlintArenaAt arenaPtr ar ⋆ FR)) (mP.union mR) :=
    sep_iff.mpr ⟨mP, mR, rfl, hd, fun _ => Iff.rfl, hR⟩
  exact ⟨ar.retire (fun k => k ∈ mP), ArenaState.Wf.retire har, ArenaState.Extends.retire _ _,
    arena_absorb_memDom (by framecalc using hDom :
      (FlintArenaAt arenaPtr ar ⋆ MemDom (fun k => k ∈ mP) ⋆ FR) (mP.union mR))⟩

theorem vieta_sub_succ (n k : Nat) (hk0 : 0 < k) (hk : k ≤ n) :
    n - k + 1 = n - (k - 1) := by omega

theorem vieta_loop4_idx (n k idx' : Nat) (hk0 : 0 < k) (hk : k ≤ n)
    (h : idx' + 1 < n - (k - 1)) : idx' < n - k ∧ (k - 1) + (idx' + 1) = k + idx' := by omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3000000 in

theorem vieta_entry_unpack {L : CaCtxLayout} {ctx fidxOut cpPtr extsPtr nBv wOld : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {P : FmpqPoly} {eXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hPlen : P.length = nBv.toNat + 1) (hPmon : qPolyIsMonic P)
    (hm0 : (CaCtxFullAt L ctx st ar cs ⋆ cell64 fidxOut wOld ⋆ FmpqPolyAt st cpPtr P ⋆
      array64 extsPtr eXs ⋆ R) m) :
    ∃ (cpZ : FmpzPoly) (den : Nat) (cPtr dH : BitVec 64) (cpHs cpTail : List (BitVec 64))
      (Rcp : Mem 64 → Prop),
      0 < den ∧ cpZ.length = nBv.toNat + 1 ∧ cpHs.length = cpZ.length ∧
      BigIntListDenotes st cpHs cpZ ∧ BigInt.Denotes st dH (den : Int) ∧
      (∀ i, i < nBv.toNat + 1 → (cpZ.getD i 0 : Rat) = (den : Rat) * P.getD i 0) ∧
      cpZ.getD nBv.toNat 0 = (den : Int) ∧ P.getD nBv.toNat 0 = 1 ∧
      Rcp =
        vieta_rcp cpPtr cPtr dH extsPtr nBv.toNat (cpHs.length + cpTail.length)
          (cpHs ++ cpTail) eXs R ∧
      (CaCtxFullAt L ctx st ar cs ⋆ (cell64 fidxOut wOld ⋆ Rcp)) m ∧
      (∀ (st' : PoolState) (FR' : Mem 64 → Prop) (m' : Mem 64),
        st.Extends st' → (Rcp ⋆ FR') m' →
          (FmpqPolyAt st' cpPtr P ⋆ array64 extsPtr eXs ⋆ R ⋆ FR') m') := by
  let n : Nat := nBv.toNat
  obtain ⟨mCp, mRest0, hm0Eq, hd0, hCpAt, hRest0⟩ := sep_iff.mp
    (by framecalc using hm0 : (FmpqPolyAt st cpPtr P ⋆ (CaCtxFullAt L ctx st ar cs ⋆
      cell64 fidxOut wOld ⋆ array64 extsPtr eXs ⋆ R)) m)
  obtain ⟨cpZ, den, hDenPos, hCpNorm, hCpNil, hCpGcd, hPeq,
    cPtr, dH, cpHs, cpTail, hDenNe0, hCpHsLen, hCpCapLt, hCpDenList, hDenDen, hCpCells⟩ := hCpAt
  have hdNe : (den : Rat) ≠ 0 := by
    intro h; have : den = 0 := by exact_mod_cast h
    omega
  have hPmap : P = cpZ.map (fun (c : Int) => (c : Rat) / (den : Rat)) := by
    rw [hPeq]; unfold qPolyOfZPoly
    have hnorm : ∀ (zs : List Int), zPolyIsNormal zs →
        qPolyNormalise (zs.map (fun (c : Int) => (c : Rat) / (den : Rat))) =
          zs.map (fun (c : Int) => (c : Rat) / (den : Rat)) := by
      intro zs; induction zs with
      | nil => intro _; rfl
      | cons z rest ih =>
        intro hz
        cases rest with
        | nil =>
          have hz0 : z ≠ 0 := by simpa [zPolyIsNormal, zPolyNormalise] using hz
          have hq0 : ((z : Rat) / (den : Rat)) ≠ 0 := by
            intro h
            have h1 : (z : Rat) = 0 := by
              have h2 := congrArg (· * (den : Rat)) h
              rw [Rat.div_mul_cancel hdNe, Rat.zero_mul] at h2; exact h2
            exact hz0 (by exact_mod_cast h1)
          simp [qPolyNormalise, hq0]
        | cons y ys =>
          have hrestNorm : zPolyIsNormal (y :: ys) := by
            unfold zPolyIsNormal zPolyNormalise at hz ⊢
            split at hz
            · by_cases hz0 : z = 0 <;> simp [hz0] at hz
            · exact (List.cons.inj hz).2
          have hih := ih hrestNorm
          change
            (match qPolyNormalise ((y :: ys).map (fun (c : Int) => (c : Rat) / (den : Rat))) with
            | [] => if (z : Rat) / (den : Rat) = 0 then [] else [(z : Rat) / (den : Rat)]
            | cs' => (z : Rat) / (den : Rat) :: cs') =
            (z : Rat) / (den : Rat) :: (y :: ys).map (fun (c : Int) => (c : Rat) / (den : Rat))
          rw [hih]; rfl
    exact hnorm cpZ hCpNorm
  have hCpLen : cpZ.length = n + 1 := by
    have hlen : P.length = cpZ.length := by rw [hPmap, List.length_map]
    omega
  have hCpCoeffEq : ∀ i, i < n + 1 → (cpZ.getD i 0 : Rat) = (den : Rat) * P.getD i 0 := by
    intro i hi
    have hPi : P.getD i 0 = (cpZ.getD i 0 : Rat) / (den : Rat) := by
      rw [hPmap]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < cpZ.length), Option.map_some, Option.getD_some]
    rw [hPi, Rat.mul_comm, Rat.div_mul_cancel hdNe]
  have hCpLeadEq : cpZ.getD n 0 = (den : Int) := by
    have hPn : P.getD n 0 = 1 := by
      have hlead := hPmon.2.2
      unfold qPolyLead at hlead; rw [← hPmon.1] at hlead
      have hpl : ∀ (xs : List Rat), polyLastD xs 0 = xs.getD (xs.length - 1) 0 := by
        intro xs; induction xs with
        | nil => rfl
        | cons x rest ih => cases rest with | nil => rfl | cons y ys => simpa [polyLastD] using ih
      rw [hpl P, hPlen, Nat.add_sub_cancel] at hlead; exact hlead
    have hq := hCpCoeffEq n (by omega)
    rw [hPn, Rat.mul_one] at hq
    exact_mod_cast hq
  obtain ⟨Rcp, hRcpDef⟩ : ∃ Rcp : Mem 64 → Prop,
      Rcp =
        vieta_rcp cpPtr cPtr dH extsPtr n (cpHs.length + cpTail.length) (cpHs ++ cpTail) eXs R :=
          ⟨_, rfl⟩
  have hmUnp : (CaCtxFullAt L ctx st ar cs ⋆ (cell64 fidxOut wOld ⋆ Rcp)) m := by
    rw [← hm0Eq]
    have htmp2 : ((cell64 cpPtr cPtr ⋆ cell64 (cpPtr + 8#64) dH ⋆
        cell64 (cpPtr + 16#64) (BitVec.ofNat 64 cpZ.length) ⋆
        cell64 (cpPtr + 24#64) (BitVec.ofNat 64 (cpHs.length + cpTail.length)) ⋆
        array64 cPtr (cpHs ++ cpTail)) ⋆ (CaCtxFullAt L ctx st ar cs ⋆ cell64 fidxOut wOld ⋆
        array64 extsPtr eXs ⋆ R)) (mCp.union mRest0) :=
          sep_iff.mpr ⟨mCp, mRest0, rfl, hd0, hCpCells, hRest0⟩
    rw [hCpLen] at htmp2
    have htmp3 : ((CaCtxFullAt L ctx st ar cs ⋆ cell64 fidxOut wOld) ⋆
        (cell64 cpPtr cPtr ⋆ cell64 (cpPtr + 8#64) dH ⋆
         cell64 (cpPtr + 16#64) (BitVec.ofNat 64 (n + 1)) ⋆
         cell64 (cpPtr + 24#64) (BitVec.ofNat 64 (cpHs.length + cpTail.length)) ⋆
         array64 cPtr (cpHs ++ cpTail) ⋆ array64 extsPtr eXs ⋆ R)) (mCp.union mRest0) := by
      framecalc using htmp2
    change ((CaCtxFullAt L ctx st ar cs ⋆ cell64 fidxOut wOld) ⋆
        vieta_rcp cpPtr cPtr dH extsPtr n (cpHs.length + cpTail.length) (cpHs ++ cpTail) eXs R)
      (mCp.union mRest0) at htmp3
    rw [← hRcpDef] at htmp3
    framecalc using htmp3
  have hRepackCp : ∀ (st' : PoolState) (FR' : Mem 64 → Prop) (m' : Mem 64),
      st.Extends st' → (Rcp ⋆ FR') m' →
        (FmpqPolyAt st' cpPtr P ⋆ array64 extsPtr eXs ⋆ R ⋆ FR') m' := by
    intro st' FR' m' hExt hm'
    have hsp : ((cell64 cpPtr cPtr ⋆ cell64 (cpPtr + 8#64) dH ⋆
        cell64 (cpPtr + 16#64) (BitVec.ofNat 64 cpZ.length) ⋆
        cell64 (cpPtr + 24#64) (BitVec.ofNat 64 (cpHs.length + cpTail.length)) ⋆
        array64 cPtr (cpHs ++ cpTail)) ⋆ (array64 extsPtr eXs ⋆ R ⋆ FR')) m' := by
      rw [hRcpDef, vieta_rcp] at hm'; rw [hCpLen]; framecalc using hm'
    obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hsp
    have hF : (FmpqPolyAt st' cpPtr P ⋆ (array64 extsPtr eXs ⋆ R ⋆ FR')) (mA.union mB) :=
      sep_iff.mpr ⟨mA, mB, rfl, hd,
        ⟨cpZ, den, hDenPos, hCpNorm, hCpNil, hCpGcd, hPeq, cPtr, dH, cpHs, cpTail, hDenNe0,
         hCpHsLen, hCpCapLt, BigIntListDenotes.mono hExt hCpDenList,
         BigInt.Denotes.mono hExt hDenDen, hA⟩, hB⟩
    framecalc using hF
  have hPn1 : P.getD n 0 = 1 := by
    have hlead := hPmon.2.2
    unfold qPolyLead at hlead; rw [← hPmon.1] at hlead
    have hpl : ∀ (xs : List Rat), polyLastD xs 0 = xs.getD (xs.length - 1) 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ih => cases rest with | nil => rfl | cons y ys => simpa [polyLastD] using ih
    rw [hpl P, hPlen, Nat.add_sub_cancel] at hlead; exact hlead
  exact ⟨cpZ, den, cPtr, dH, cpHs, cpTail, Rcp, hDenPos, hCpLen, hCpHsLen, hCpDenList, hDenDen,
    hCpCoeffEq, hCpLeadEq, hPn1, hRcpDef, hmUnp, hRepackCp⟩


end

end LeanQbe.T.Examples.Flint.Proofs
