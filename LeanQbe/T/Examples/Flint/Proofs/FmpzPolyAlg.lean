/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyResMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Proofs for FLINT `fmpz_poly` Algebraic Ops (`Flint/Proofs/FmpzPolyAlg.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `Flint/Src/FmpzPoly.lean` algebraic operations (`22`–`36`):
* Modular arithmetic & check-the-witness Brown modular GCD: `fmpz_poly_nmod_pow`,
  `fmpz_poly_is_prime31`, `fmpz_poly_bi_mod_p`, `fmpz_poly_nmod_gcd`, `fmpz_poly_gcd_modular`,
  `fmpz_poly_gcd`.
* Inflation, cyclotomics, evaluation, & resultant: `fmpz_poly_inflate`, `fmpz_poly_cyclotomic`,
  `fmpz_poly_evaluate_fmpq`, `fmpz_poly_resultant`.
* Pure-integer Newton–Girard & composed ops: `fmpz_poly_power_sums_naive`,
  `fmpz_poly_power_sums_to_poly`, `fmpz_poly_mulmod_monic`, `fmpz_poly_composed_pow_monic`,
  `fmpz_poly_composed_op_monic`.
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
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

/-! ## Private Modular & Array Helpers -/

private theorem int_sub_emod_a (a b m : Int) : (a - b).emod m = (a.emod m - b.emod m).emod m :=
  Int.sub_emod a b m
private theorem int_mul_emod_a (a b m : Int) : (a * b).emod m = (a.emod m * b.emod m).emod m :=
  Int.mul_emod a b m
private theorem int_emod_emod_a (a m : Int) : (a.emod m).emod m = a.emod m :=
  Int.emod_emod a m
private theorem int_zero_emod_a (m : Int) : (0 : Int).emod m = 0 := Int.zero_emod m
private theorem int_natCast_emod_a (a b : Nat) :
    ((a % b : Nat) : Int) = (a : Int).emod (b : Int) := Int.natCast_emod a b
private theorem int_emod_eq_of_lt_a {a b : Int} (h0 : 0 ≤ a) (h1 : a < b) : a.emod b = a :=
  Int.emod_eq_of_lt h0 h1
private theorem int_add_mul_emod_self_right_a (a b c : Int) :
    (a + b * c).emod c = a.emod c := Int.add_mul_emod_self_right a b c
private theorem int_emod_eq_zero_of_dvd_a {a b : Int} (h : b ∣ a) : a.emod b = 0 :=
  Int.emod_eq_zero_of_dvd h

private theorem mem_take_of_le {α : Type _} {l : List α} {m n : Nat} (h : m ≤ n) {x : α}
    (hx : x ∈ l.take m) : x ∈ l.take n := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.getElem_take]
  have h1 : i < (l.take n).length := by simp at hi ⊢; omega
  have h2 := List.getElem_mem h1
  simpa [List.getElem_take] using h2

private theorem mem_take_getElem {α : Type _} {l : List α} {n i : Nat}
    (hi : i < n) (hl : n ≤ l.length) : l[i]'(by omega) ∈ l.take n := by
  have h1 : i < (l.take n).length := by simp; omega
  simpa [List.getElem_take] using List.getElem_mem h1

private theorem bv64_sub1_toNat {x : BitVec 64} (h : 1 ≤ x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h)]; rfl

private theorem bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_ofNat_mod_lt {a : Nat} {p : BitVec 64} (hp : 0 < p.toNat) :
    (BitVec.ofNat 64 (a % p.toNat)).toNat < p.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hp) p.isLt)]
  exact Nat.mod_lt _ hp

private theorem bv64_mul_mod_lt32 {a b p : BitVec 64}
    (hp1 : 1 < p.toNat) (hp32 : p.toNat < 2 ^ 32)
    (ha : a.toNat < p.toNat) (hb : b.toNat < p.toNat) :
    ((a * b) % p).toNat = (a.toNat * b.toNat) % p.toNat := by
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have h1 : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) (by omega)
    simpa [show (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 by decide] using h1
  rw [BitVec.toNat_umod, BitVec.toNat_mul, Nat.mod_eq_of_lt hprod]

private theorem nmod_sub_eq_emod {old t p : BitVec 64}
    (hp1 : 1 < p.toNat) (hp32 : p.toNat < 2 ^ 32)
    (ho : old.toNat < p.toNat) (ht : t.toNat < p.toNat) :
    let res := if t ≤ old then old - t else old + p - t
    res.toNat < p.toNat ∧
    ((res.toNat : Int)) = ((old.toNat : Int) - (t.toNat : Int)).emod (p.toNat : Int) := by
  dsimp only
  by_cases hle : t ≤ old
  · have hleN : t.toNat ≤ old.toNat := BitVec.le_def.mp hle
    simp only [hle, ↓reduceIte]
    have hsub : (old - t).toNat = old.toNat - t.toNat := BitVec.toNat_sub_of_le hle
    refine ⟨by omega, ?_⟩
    rw [hsub, int_emod_eq_of_lt_a (by omega) (by omega)]; omega
  · have hltN : old.toNat < t.toNat := by
      have := mt BitVec.le_def.mpr hle; omega
    simp only [hle, ↓reduceIte]
    have hadd : (old + p).toNat = old.toNat + p.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hle2 : t ≤ old + p := by rw [BitVec.le_def, hadd]; omega
    have hsub : (old + p - t).toNat = old.toNat + p.toNat - t.toNat := by
      rw [BitVec.toNat_sub_of_le hle2, hadd]
    refine ⟨by omega, ?_⟩
    rw [hsub]
    have h1 : ((old.toNat : Int) - (t.toNat : Int)) =
        ((old.toNat + p.toNat - t.toNat : Nat) : Int) + (-1) * (p.toNat : Int) := by omega
    rw [h1, int_add_mul_emod_self_right_a, int_emod_eq_of_lt_a (by omega) (by omega)]

private theorem words_to_poly_getD {ws : List (BitVec 64)} {len i : Nat} (hlen : len ≤ ws.length) :
    ((ws.take len).map fun w => (w.toNat : Int)).getD i 0 =
      if h : i < len then ((ws[i]'(by omega)).toNat : Int) else 0 := by
  by_cases hi : i < len
  · simp only [hi, ↓reduceDIte]
    rw [list_getD_lt (by simp; omega), List.getElem_map, List.getElem_take]
  · simp only [hi, ↓reduceDIte]
    exact list_getD_eq_zero_of_le (by simp; omega)

private theorem nmod_gcd_sub_congr {p : BitVec 64} {A0 B0 Sc' Tc' Sn Tn : FmpzPoly}
    {curWs' curWsJ nxtWs : List (BitVec 64)} {la' lb cBv invLc : BitVec 64}
    (hp1 : 1 < p.toNat) (hp32 : p.toNat < 2 ^ 32)
    (hla'L : la'.toNat ≤ curWs'.length) (hJL : curWsJ.length = curWs'.length)
    (hlbL : lb.toNat ≤ nxtWs.length) (hlbPos : 0 < lb.toNat) (hge : lb.toNat ≤ la'.toNat)
    (htopLt : (curWs'[la'.toNat - 1]'(by omega)).toNat < p.toNat)
    (hinvLt : invLc.toNat < p.toNat)
    (hcEq : cBv = ((curWs'[la'.toNat - 1]'(by omega)) * invLc) % p)
    (hunitLc : ((nxtWs[lb.toNat - 1]'(by omega)).toNat * invLc.toNat) % p.toNat = 1)
    (hvalJ : ∀ idx (hi : idx < la'.toNat),
      ((curWsJ[idx]'(by omega)).toNat : Int) =
        if la'.toNat - lb.toNat ≤ idx ∧ idx < la'.toNat - lb.toNat + lb.toNat then
          ((curWs'[idx]'(by omega)).toNat -
            (cBv.toNat : Int) *
              (nxtWs[idx - (la'.toNat - lb.toNat)]'(by omega)).toNat).emod (p.toNat : Int)
        else ((curWs'[idx]'(by omega)).toNat : Int))
    (hcurC' : zPolyModCongr p.toNat ((curWs'.take la'.toNat).map fun w => (w.toNat : Int))
      (zPolyAdd (zPolyMul Sc' A0) (zPolyMul Tc' B0)))
    (hnxtC : zPolyModCongr p.toNat ((nxtWs.take lb.toNat).map fun w => (w.toNat : Int))
      (zPolyAdd (zPolyMul Sn A0) (zPolyMul Tn B0))) :
    let multP : FmpzPoly := zPolyShift (la'.toNat - lb.toNat) [(cBv.toNat : Int)]
    zPolyModCongr p.toNat ((curWsJ.take (la'.toNat - 1)).map fun w => (w.toNat : Int))
      (zPolyAdd (zPolyMul (zPolySub Sc' (zPolyMul multP Sn)) A0)
        (zPolyMul (zPolySub Tc' (zPolyMul multP Tn)) B0)) := by
  intro multP
  let topW := curWs'[la'.toNat - 1]'(by omega)
  let lc := nxtWs[lb.toNat - 1]'(by omega)
  let Sc2 := zPolySub Sc' (zPolyMul multP Sn)
  let Tc2 := zPolySub Tc' (zPolyMul multP Tn)
  have hstepC : zPolyModCongr p.toNat
      ((curWsJ.take (la'.toNat - 1)).map fun w => (w.toNat : Int))
      (zPolySub ((curWs'.take la'.toNat).map fun w => (w.toNat : Int))
        (zPolyMul multP ((nxtWs.take lb.toNat).map fun w => (w.toNat : Int)))) := by
    intro i
    rw [zPolySub_getD, zPolyMul_getD, words_to_poly_getD (by omega),
      words_to_poly_getD (by omega)]
    have hmult_i : intSum (fun r => multP.getD r 0 *
        ((nxtWs.take lb.toNat).map fun w => (w.toNat : Int)).getD (i - r) 0) (i + 1) =
        if h : la'.toNat - lb.toNat ≤ i ∧ i < la'.toNat then
          (cBv.toNat : Int) * (nxtWs[i - (la'.toNat - lb.toNat)]'(by omega)).toNat
        else 0 := by
      let sh := la'.toNat - lb.toNat
      have hmGet : ∀ r, multP.getD r 0 = if r = sh then (cBv.toNat : Int) else 0 := by
        intro r; dsimp only [multP]; rw [zPolyShift_getD]
        by_cases hr : r < sh
        · simp [show r < la'.toNat - lb.toNat from hr, show r ≠ sh by omega]
        · by_cases he : r = sh
          · subst he
            simp [show ¬ sh < la'.toNat - lb.toNat by omega,
              show sh - (la'.toNat - lb.toNat) = 0 by omega]
          · have hgt : 1 ≤ r - (la'.toNat - lb.toNat) := by omega
            have h0 := list_getD_eq_zero_of_le (l := [(cBv.toNat : Int)]) (d := 0)
              (i := r - (la'.toNat - lb.toNat)) (by simp; omega)
            simp only [show ¬ r < la'.toNat - lb.toNat by omega, he, ↓reduceIte]
            exact h0
      by_cases hshLe : sh ≤ i
      · rw [intSum_single _ (idx := sh) (by omega)
          (fun r _ hne => by rw [hmGet r]; simp [hne]), hmGet sh]
        simp only [↓reduceIte, words_to_poly_getD (by omega)]
        by_cases hlt' : i < la'.toNat
        · simp only [show la'.toNat - lb.toNat ≤ i from hshLe, hlt', and_self, ↓reduceDIte,
            show i - sh < lb.toNat by omega]; rfl
        · simp [show la'.toNat - lb.toNat ≤ i from hshLe, hlt', show ¬ i - sh < lb.toNat by omega]
      · rw [intSum_congr (g := fun _ => 0) (fun r hr => by
          rw [hmGet r]; simp [show r ≠ sh by omega]), intSum_zero]
        simp [show ¬ la'.toNat - lb.toNat ≤ i from hshLe]
    rw [hmult_i]
    by_cases hi1 : i < la'.toNat - 1
    · simp only [hi1, show i < la'.toNat by omega, ↓reduceDIte]
      rw [hvalJ i (by omega)]
      by_cases hrg : la'.toNat - lb.toNat ≤ i
      · simp only [hrg, show i < la'.toNat - lb.toNat + lb.toNat by omega,
          and_self, ↓reduceIte, ↓reduceDIte]
        exact int_emod_emod_a _ _
      · simp [hrg]
    · by_cases hiTop : i = la'.toNat - 1
      · subst hiTop
        simp only [Nat.lt_irrefl, ↓reduceDIte, show la'.toNat - 1 < la'.toNat by omega,
          show la'.toNat - lb.toNat ≤ la'.toNat - 1 by omega, and_self]
        rw [int_zero_emod_a]
        have hsubIdx : la'.toNat - 1 - (la'.toNat - lb.toNat) = lb.toNat - 1 := by omega
        have hlcEq : nxtWs[la'.toNat - 1 - (la'.toNat - lb.toNat)]'(by omega) = lc := by
          simp only [lc, hsubIdx]
        rw [hlcEq]
        have hmod0 : ((topW.toNat : Int) - (cBv.toNat : Int) * (lc.toNat : Int)).emod
            (p.toNat : Int) = 0 := by
          have hcN : cBv.toNat = (topW.toNat * invLc.toNat) % p.toNat := by
            rw [hcEq]; exact bv64_mul_mod_lt32 hp1 hp32 htopLt hinvLt
          have hunitI : ((lc.toNat * invLc.toNat : Nat) : Int).emod (p.toNat : Int) = 1 := by
            rw [← int_natCast_emod_a, show lc.toNat * invLc.toNat % p.toNat = 1 from hunitLc]; rfl
          rw [hcN, int_natCast_emod_a, Int.natCast_mul, int_sub_emod_a,
            int_mul_emod_a, int_emod_emod_a, ← int_mul_emod_a, Int.mul_assoc,
            int_mul_emod_a (topW.toNat : Int), Int.mul_comm (invLc.toNat : Int),
            ← Int.natCast_mul, hunitI, Int.mul_one, int_emod_emod_a,
            Int.sub_self, int_zero_emod_a]
        exact hmod0.symm
      · simp [hi1, show ¬ i < la'.toNat by omega]
  have hlin : zPolyModCongr p.toNat
      (zPolySub ((curWs'.take la'.toNat).map fun w => (w.toNat : Int))
        (zPolyMul multP ((nxtWs.take lb.toNat).map fun w => (w.toNat : Int))))
      (zPolyAdd (zPolyMul Sc2 A0) (zPolyMul Tc2 B0)) := by
    have hsub_c := zPolyModCongr_sub hcurC'
      (zPolyModCongr_mul (zPolyModCongr_refl p.toNat multP) hnxtC)
    have hring : zPolySub (zPolyAdd (zPolyMul Sc' A0) (zPolyMul Tc' B0))
        (zPolyMul multP (zPolyAdd (zPolyMul Sn A0) (zPolyMul Tn B0))) =
        zPolyAdd (zPolyMul Sc2 A0) (zPolyMul Tc2 B0) := by
      have h1 := zPolyNormalise_eq_of_eval_complex
        (a := zPolySub (zPolyAdd (zPolyMul Sc' A0) (zPolyMul Tc' B0))
          (zPolyMul multP (zPolyAdd (zPolyMul Sn A0) (zPolyMul Tn B0))))
        (b := zPolyAdd (zPolyMul Sc2 A0) (zPolyMul Tc2 B0)) fun z => by
          dsimp only [Sc2, Tc2]
          simp only [evalZPolyComplex_sub, evalZPolyComplex_add, evalZPolyComplex_mul]; grind
      simpa [zPolySub, zPolyAdd, zPolyNormalise_idemp] using h1
    rwa [hring] at hsub_c
  exact zPolyModCongr_trans hstepC hlin

private theorem nmod_gcd_zero_top_congr {p : BitVec 64} {curWs' : List (BitVec 64)}
    {la' invLc lc : BitVec 64}
    (hp1 : 1 < p.toNat) (hp32 : p.toNat < 2 ^ 32)
    (hla'Pos : 0 < la'.toNat) (hla'L : la'.toNat ≤ curWs'.length)
    (htopLt : (curWs'[la'.toNat - 1]'(by omega)).toNat < p.toNat)
    (hinvLt : invLc.toNat < p.toNat)
    (hc0 : ((curWs'[la'.toNat - 1]'(by omega)) * invLc) % p = 0#64)
    (hunitLc : (lc.toNat * invLc.toNat) % p.toNat = 1) :
    zPolyModCongr p.toNat ((curWs'.take (la'.toNat - 1)).map fun w => (w.toNat : Int))
      ((curWs'.take la'.toNat).map fun w => (w.toNat : Int)) := by
  let topW := curWs'[la'.toNat - 1]'(by omega)
  have htop0 : topW.toNat = 0 := by
    have hc0N : (topW.toNat * invLc.toNat) % p.toNat = 0 := by
      rw [← bv64_mul_mod_lt32 hp1 hp32 htopLt hinvLt, hc0]; rfl
    have h1 : (topW.toNat * (invLc.toNat * lc.toNat)) % p.toNat = topW.toNat % p.toNat := by
      rw [Nat.mul_mod, Nat.mul_comm invLc.toNat lc.toNat, hunitLc, Nat.mul_one, Nat.mod_mod]
    rw [← Nat.mul_assoc, Nat.mul_mod, hc0N, Nat.zero_mul, Nat.zero_mod] at h1
    rw [Nat.mod_eq_of_lt htopLt] at h1; exact h1.symm
  intro i
  rw [words_to_poly_getD (by omega), words_to_poly_getD (by omega)]
  by_cases hi1 : i < la'.toNat - 1
  · simp [hi1, show i < la'.toNat by omega]
  · by_cases hi2 : i = la'.toNat - 1
    · subst hi2; simp [topW, show la'.toNat - 1 < la'.toNat by omega, htop0]
    · simp [hi1, show ¬ i < la'.toNat by omega]

private theorem nmod_gcd_trim_congr {p : Nat} {ws : List (BitVec 64)} {n k : Nat}
    (hkn : k ≤ n) (hn : n ≤ ws.length)
    (hz : ∀ i, k ≤ i → (hi : i < n) → ws[i]'(by omega) = 0#64) :
    zPolyModCongr p ((ws.take k).map fun w => (w.toNat : Int))
      ((ws.take n).map fun w => (w.toNat : Int)) := by
  intro i
  rw [words_to_poly_getD (by omega), words_to_poly_getD hn]
  by_cases hi1 : i < k
  · simp [hi1, show i < n by omega]
  · by_cases hi2 : i < n
    · simp [hi1, hi2, hz i (by omega) hi2]
    · simp [hi1, hi2]

private theorem nmod_gcd_scaled_post {p : BitVec 64} {A0 B0 Sc Tc : FmpzPoly}
    {curWs aWsI : List (BitVec 64)} {la invLc : BitVec 64}
    (hp1 : 1 < p.toNat) (hlaPos : 0 < la.toNat)
    (hlaCur : la.toNat ≤ curWs.length) (hlaA : la.toNat ≤ aWsI.length)
    (hunitEnd : ((curWs[la.toNat - 1]'(by omega)).toNat * invLc.toNat) % p.toNat = 1)
    (hdone : ∀ k (hk : k < la.toNat),
      (aWsI[k]'(by omega)).toNat = ((curWs[k]'(by omega)).toNat * invLc.toNat) % p.toNat)
    (hcurC : zPolyModCongr p.toNat ((curWs.take la.toNat).map fun w => (w.toNat : Int))
      (zPolyAdd (zPolyMul Sc A0) (zPolyMul Tc B0))) :
    (∀ w ∈ aWsI.take la.toNat, w.toNat < p.toNat) ∧
    (aWsI.take la.toNat)[la.toNat - 1]! = 1#64 ∧
    ∃ S T : FmpzPoly, ∀ idx : Nat,
      (((aWsI.take la.toNat).map fun w => (w.toNat : Int)).getD idx 0).emod (p.toNat : Int) =
        ((zPolyAdd (zPolyMul S A0) (zPolyMul T B0)).getD idx 0).emod (p.toNat : Int) := by
  refine ⟨?_, ?_, zPolyScale (invLc.toNat : Int) Sc, zPolyScale (invLc.toNat : Int) Tc, ?_⟩
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rw [List.getElem_take]
    have hkL : k < la.toNat := by simp [hlaA] at hk; omega
    rw [hdone k hkL]; exact Nat.mod_lt _ (by omega)
  · have hlastL : la.toNat - 1 < (aWsI.take la.toNat).length := by simp [hlaA]; omega
    rw [getElem!_pos (aWsI.take la.toNat) (la.toNat - 1) hlastL, List.getElem_take]
    apply BitVec.eq_of_toNat_eq
    rw [hdone (la.toNat - 1) (by omega), hunitEnd]; rfl
  · intro idx
    rw [words_to_poly_getD hlaA]
    have hscaled : zPolyModCongr p.toNat
        (zPolyScale (invLc.toNat : Int) ((curWs.take la.toNat).map fun w => (w.toNat : Int)))
        (zPolyAdd (zPolyMul (zPolyScale (invLc.toNat : Int) Sc) A0)
          (zPolyMul (zPolyScale (invLc.toNat : Int) Tc) B0)) := by
      have h1 := zPolyModCongr_mul (zPolyModCongr_refl p.toNat [(invLc.toNat : Int)]) hcurC
      rw [← zPolyScale_eq_mul_const, ← zPolyScale_eq_mul_const,
        zPolyScale_add, zPolyScale_mul_left, zPolyScale_mul_left] at h1
      exact h1
    have hidx := hscaled idx
    rw [zPolyScale_getD, words_to_poly_getD hlaCur] at hidx
    rw [← hidx]
    by_cases hk : idx < la.toNat
    · simp only [hk, ↓reduceDIte]
      rw [hdone idx hk, int_natCast_emod_a, Int.natCast_mul, int_emod_emod_a, Int.mul_comm]
    · simp [hk]

private theorem nmod_gcd_trim_to_base {p : Nat} {ws : List (BitVec 64)} {l : BitVec 64}
    (hle : l.toNat ≤ ws.length)
    (hz : ∀ i, l.toNat ≤ i → (hi : i < ws.length) → ws[i]'hi = 0#64) :
    zPolyModCongr p ((ws.take l.toNat).map fun w => (w.toNat : Int))
      (zPolyNormalise (ws.map fun w => (w.toNat : Int))) := by
  have h1 := nmod_gcd_trim_congr (p := p) hle (Nat.le_refl _) hz
  rw [List.take_length] at h1
  exact zPolyModCongr_trans h1 (fun i => by rw [zPolyNormalise_getD])

private theorem nmod_gcd_sub_j_step {p : BitVec 64} {curWs' curWsJ nxtWs : List (BitVec 64)}
    {la' lb j cBv oldBv newW : BitVec 64} {idx : Nat}
    (hp1 : 1 < p.toNat) (hp32 : p.toNat < 2 ^ 32)
    (hla'L : la'.toNat ≤ curWs'.length) (hJL : curWsJ.length = curWs'.length)
    (hlbL : lb.toNat ≤ nxtWs.length) (hjN : j.toNat < lb.toNat) (hge : lb.toNat ≤ la'.toNat)
    (hcLt : cBv.toNat < p.toNat) (hnjLt : (nxtWs[j.toNat]'(by omega)).toNat < p.toNat)
    (hidx : idx < la'.toNat)
    (holdEq : oldBv = curWsJ[la'.toNat - lb.toNat + j.toNat]'(by omega))
    (hnewVal : (newW.toNat : Int) =
      ((oldBv.toNat : Int) - (((cBv * nxtWs[j.toNat]'(by omega)) % p).toNat : Int)).emod
        (p.toNat : Int))
    (hvalJ : ∀ k (hk : k < la'.toNat),
      ((curWsJ[k]'(by omega)).toNat : Int) =
        if la'.toNat - lb.toNat ≤ k ∧ k < la'.toNat - lb.toNat + j.toNat then
          ((curWs'[k]'(by omega)).toNat -
            (cBv.toNat : Int) *
              (nxtWs[k - (la'.toNat - lb.toNat)]'(by omega)).toNat).emod (p.toNat : Int)
        else ((curWs'[k]'(by omega)).toNat : Int)) :
    (((curWsJ.set (la'.toNat - lb.toNat + j.toNat) newW)[idx]'(by simp [hJL]; omega)).toNat : Int) =
      if la'.toNat - lb.toNat ≤ idx ∧ idx < la'.toNat - lb.toNat + (j.toNat + 1) then
        ((curWs'[idx]'(by omega)).toNat -
          (cBv.toNat : Int) *
            (nxtWs[idx - (la'.toNat - lb.toNat)]'(by omega)).toNat).emod (p.toNat : Int)
      else ((curWs'[idx]'(by omega)).toNat : Int) := by
  by_cases he : idx = la'.toNat - lb.toNat + j.toNat
  · subst he
    rw [List.getElem_set_self, hnewVal]
    simp only [Nat.le_add_right, true_and,
      show la'.toNat - lb.toNat + j.toNat < la'.toNat - lb.toNat + (j.toNat + 1) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    have h0 : (oldBv.toNat : Int) =
        ((curWs'[la'.toNat - lb.toNat + j.toNat]'(by omega)).toNat : Int) := by
      rw [holdEq]
      have := hvalJ (la'.toNat - lb.toNat + j.toNat) (by omega); simp at this; exact this
    rw [h0, bv64_mul_mod_lt32 hp1 hp32 hcLt hnjLt, int_natCast_emod_a, Int.natCast_mul,
      int_sub_emod_a, int_emod_emod_a, ← int_sub_emod_a]
  · rw [List.getElem_set_ne (Ne.symm he), hvalJ idx hidx]
    have hiff : (la'.toNat - lb.toNat ≤ idx ∧ idx < la'.toNat - lb.toNat + (j.toNat + 1)) ↔
        (la'.toNat - lb.toNat ≤ idx ∧ idx < la'.toNat - lb.toNat + j.toNat) := by omega
    simp only [hiff]

/-! ## 1. `fmpz_poly_nmod_pow_wp`, `fmpz_poly_is_prime31_wp`, `fmpz_poly_bi_mod_p_wp` -/

public section

/-- `fmpz_poly_nmod_pow(base, exp, p) -> base^exp mod p`. -/
theorem fmpz_poly_nmod_pow_wp (Γ : Env) :
    ∀ xs m Q X, fmpzPolyNmodPowSpec xs m Q X → Func.wp Γ fmpz_poly_nmod_pow.body xs m Q X := by
  rintro ⟨base, exp0, p, ⟨⟩⟩ m Q X ⟨hp1, hp32, hQ⟩
  have hpNe : p ≠ 0#64 := fun h => by rw [h] at hp1; simp at hp1
  dsimp only [Func.wp, fmpz_poly_nmod_pow, fmpz_poly_nmod_pow_body]
  refine wp_urem_of hpNe ?_
  fwhile_vars (μ := fun e _ _ => e.toNat)
    (inv := fun e acc b ml =>
      m = ml ∧ acc.toNat < p.toNat ∧ b.toNat < p.toNat ∧
      (acc.toNat * b.toNat ^ e.toNat) % p.toNat = (base.toNat ^ exp0.toNat) % p.toNat)
  · rintro ⟨rfl, haccLt, hbLt, hInv⟩
    fbranch heNz he0
    · have hePos : 0 < e.toNat := bv64_ne_zero_toNat_pos heNz
      have heShr : (e >>> 1#64).toNat = e.toNat / 2 := by
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
      fjoin_vars (inv := fun acc2 m2 =>
        m = m2 ∧ acc2.toNat < p.toNat ∧
        (acc2.toNat * ((b.toNat * b.toNat) % p.toNat) ^ (e.toNat / 2)) % p.toNat =
          (base.toNat ^ exp0.toNat) % p.toNat)
      · rintro ⟨rfl, hacc2Lt, hInv2⟩
        fsteps_straight
        fjoin_vars (inv := fun b2 m3 =>
          m = m3 ∧ b2.toNat < p.toNat ∧
          (acc2.toNat * b2.toNat ^ (e >>> 1#64).toNat) % p.toNat =
            (base.toNat ^ exp0.toNat) % p.toNat)
        · rintro ⟨rfl, hb2Lt, hInv3⟩
          fsteps_straight
          exact hBack (e >>> 1#64) acc2 b2 m (by omega) ⟨rfl, hacc2Lt, hb2Lt, hInv3⟩
        · fbranch hne0 heq0
          · fsteps_straight
            have hbb := bv64_mul_mod_lt32 hp1 hp32 hbLt hbLt
            refine hJ ((b * b) % p) m ⟨rfl, by rw [hbb]; exact Nat.mod_lt _ (by omega), ?_⟩
            rw [heShr, hbb]; exact hInv2
          · have hdiv0 : e.toNat / 2 = 0 := by
              have h0 := congrArg BitVec.toNat heq0
              change (e >>> 1#64).toNat = 0 at h0; rw [heShr] at h0; exact h0
            fsteps_straight; refine hJ b m ⟨rfl, hbLt, ?_⟩
            rw [heShr, hdiv0]; rw [hdiv0] at hInv2; simpa using hInv2
      · fbranch hodd heven
        · have hmod1 : e.toNat % 2 = 1 := by
            have hne : e.toNat % 2 ≠ 0 := fun h0 =>
              hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
            omega
          fsteps_straight
          have hab := bv64_mul_mod_lt32 hp1 hp32 haccLt hbLt
          refine hJ ((acc * b) % p) m ⟨rfl, by rw [hab]; exact Nat.mod_lt _ (by omega), ?_⟩
          rw [hab, ← hInv]
          have hpowMod : ((b.toNat * b.toNat) % p.toNat) ^ (e.toNat / 2) % p.toNat =
              (b.toNat * b.toNat) ^ (e.toNat / 2) % p.toNat := (Nat.pow_mod _ _ _).symm
          rw [Nat.mul_mod, Nat.mod_mod, hpowMod, ← Nat.mul_mod]
          have hsq : b.toNat * b.toNat = b.toNat ^ 2 := by simp [Nat.pow_succ]
          rw [hsq, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_succ',
            show (2 * (e.toNat / 2)).succ = e.toNat by omega]
        · have hmod0 : e.toNat % 2 = 0 := by
            have := congrArg BitVec.toNat heven; simpa [hbit] using this
          fsteps_straight; refine hJ acc m ⟨rfl, haccLt, ?_⟩
          rw [← hInv]
          have hpowMod : ((b.toNat * b.toNat) % p.toNat) ^ (e.toNat / 2) % p.toNat =
              (b.toNat * b.toNat) ^ (e.toNat / 2) % p.toNat := (Nat.pow_mod _ _ _).symm
          rw [Nat.mul_mod, hpowMod, ← Nat.mul_mod]
          have hsq : b.toNat * b.toNat = b.toNat ^ 2 := by simp [Nat.pow_succ]
          rw [hsq, ← Nat.pow_mul, show 2 * (e.toNat / 2) = e.toNat by omega]
    · have he0N : e.toNat = 0 := bv64_eq_zero_toNat he0
      rw [he0N, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt haccLt] at hInv
      have haccEq : acc = BitVec.ofNat 64 ((base.toNat ^ exp0.toNat) % p.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [hInv, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) p.isLt)]
      fsteps_straight; rw [haccEq]; exact hQ
  · fsteps_straight
    refine hJ exp0 1#64 (base % p) m ⟨rfl, by simpa using hp1,
      by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (by omega), ?_⟩
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_mul, BitVec.toNat_umod,
      Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-- `fmpz_poly_is_prime31(n) -> {0, 1}` (read-only memory safety & termination for `n < 2^32`). -/
theorem fmpz_poly_is_prime31_wp (Γ : Env)
    (hPow : Γ.Has "fmpz_poly_nmod_pow" fmpzPolyNmodPowSpec) :
    ∀ xs m Q X, fmpzPolyIsPrime31Spec xs m Q X → Func.wp Γ fmpz_poly_is_prime31.body xs m Q X := by
  rintro ⟨n, ⟨⟩⟩ m Q X ⟨hn32, hQ⟩
  dsimp only [Func.wp, fmpz_poly_is_prime31, fmpz_poly_is_prime31_body]
  refine wp_join_state0 (α := Unit) (Inv := fun _ m1 => m = m1) ?_ ?_
  · rintro _ _ _ rfl
    dsimp only [Blocks.get_here]
    fjoin_vars (inv := fun rv m2 => m = m2 ∧ (rv = 0#64 ∨ rv = 1#64))
    · rintro ⟨rfl, hrv⟩; fsteps_straight; exact hQ rv hrv
    · fbranch hn2 hnNe2
      · fsteps_straight; exact hJ 1#64 m ⟨rfl, Or.inr rfl⟩
      · fbranch hn3 hnNe3
        · fsteps_straight; exact hJ 1#64 m ⟨rfl, Or.inr rfl⟩
        · fsteps_straight; exact hJ 0#64 m ⟨rfl, Or.inl rfl⟩
  intro _ hJ0
  fbranch hsmall hge5
  · fsteps_straight; exact hJ0 () m rfl
  fbranch heven hodd
  · fsteps_straight; exact hJ0 () m rfl
  have hn5 : 5 ≤ n.toNat := hge5
  have hnNe : n ≠ 0#64 := fun h => by rw [h] at hn5; simp at hn5
  have hd0Pos : 0 < (n - 1#64).toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ n.toNat; omega)]
    change 0 < n.toNat - 1; omega
  fsteps_straight
  fwhile_vars (μ := fun d _ => d.toNat)
    (inv := fun d s ml => m = ml ∧ 0 < d.toNat ∧ d.toNat * 2 ^ s.toNat = n.toNat - 1)
  · rintro ⟨rfl, hdPos, hdsEq⟩
    have hsLt32 : s.toNat < 32 := by
      match Nat.lt_or_ge s.toNat 32 with
      | .inl h => exact h
      | .inr hge =>
        have hpow : 2 ^ 32 ≤ 2 ^ s.toNat := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 2 ^ 32 ≤ d.toNat * 2 ^ s.toNat :=
          Nat.le_trans (by omega) (Nat.mul_le_mul_right (2 ^ s.toNat) hdPos)
        omega
    fbranch hevD hoddD
    · have hshr : (d >>> 1#64).toNat = d.toNat / 2 := by
        rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hmod0 : d.toNat % 2 = 0 := by
        have hbit : (d &&& 1#64).toNat = d.toNat % 2 := by
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
        have h0 := congrArg BitVec.toNat hevD
        change (d &&& 1#64).toNat = 0 at h0; rwa [hbit] at h0
      have hs1 : (s + 1#64).toNat = s.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      fsteps_straight; refine hBack (d >>> 1#64) (s + 1#64) m (by omega) ⟨rfl, by omega, ?_⟩
      rw [hshr, hs1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (d.toNat / 2) (2 ^ s.toNat),
        Nat.mul_assoc, Nat.mul_comm (d.toNat / 2) 2, show 2 * (d.toNat / 2) = d.toNat by omega,
        Nat.mul_comm, hdsEq]
    · fwhile_vars (μ := fun k => 3 - k.toNat)
        (inv := fun k ml => m = ml ∧ k.toNat ≤ 3)
      · rintro ⟨rfl, hkLe⟩
        fbranch hkLt hkGe
        · have hk3 : k.toNat < 3 := hkLt
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          fjoin_vars (inv := fun a m1 => m = m1)
          · rintro rfl
            refine wp_join_state0 (α := Unit) (Inv := fun _ m1 => m = m1) ?_ ?_
            · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
              fsteps_straight; exact hBack (k + 1#64) m (by omega) ⟨rfl, by omega⟩
            intro _ hNextK
            fbranch haLt haGe
            · refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
              refine ⟨by omega, hn32, ?_⟩
              dsimp only
              let x0 := BitVec.ofNat 64 ((a.toNat ^ d.toNat) % n.toNat)
              have hx0Lt : x0.toNat < n.toNat := by
                rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by omega)) n.isLt)]
                exact Nat.mod_lt _ (by omega)
              fjoin_vars (inv := fun _ m1 => m = m1)
              · rintro rfl; exact hNextK () m rfl
              · fbranch hxNe1 hx1
                · fbranch hxNeN1 hxn1
                  · refine wp_while_break_state (brkTs := [i64, i64, i64]) (lpTs := [i64, i64])
                      (projBrk := fun (st : Val i64 × Val i64 × Val i64) =>
                        (st.1, st.2.1, st.2.2, ()))
                      (BrkPost := fun _ m' => m = m')
                      (projLp := fun (st : Val i64 × Val i64) => (st.1, st.2, ()))
                      (μ := fun st => s.toNat - st.2.toNat)
                      (Inv := fun st m' => m = m' ∧ st.1.toNat < n.toNat ∧ st.2.toNat ≤ s.toNat)
                      ?_ ?_ ?_
                    · rintro _ ⟨_, pass, _⟩ _ rfl; dsimp only [Blocks.get_here]
                      fbranch hp0 hpNe0
                      · fsteps_straight; exact hQ 0#64 (Or.inl rfl)
                      · exact hJ _ m rfl
                    · rintro _ _ ⟨x, r⟩ _ hB hL ⟨rfl, hxLt, hrLe⟩
                      dsimp only [Blocks.get_here]
                      fbranch hrLt hrGe
                      · fsteps_straight
                        have hxx := bv64_mul_mod_lt32 (by omega) hn32 hxLt hxLt
                        fbranch hhit hmiss
                        · fsteps_straight; exact hB ((x * x) % n, 1#64, r) m rfl
                        · have hr1 : (r + 1#64).toNat = r.toNat + 1 := by
                            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          fsteps_straight
                          exact hL ((x * x) % n, r + 1#64) m (by dsimp only; omega)
                            ⟨rfl, by dsimp only; rw [hxx]; exact Nat.mod_lt _ (by omega),
                             by dsimp only; omega⟩
                      · exact hB (x, 0#64, r) m rfl
                    · intro _ _ _ hL
                      exact hL (x0, 1#64) m ⟨rfl, hx0Lt, by
                        change 1 ≤ s.toNat
                        cases hs : s.toNat with
                        | zero =>
                          rw [hs, Nat.pow_zero, Nat.mul_one] at hdsEq
                          have hodd1 : d.toNat % 2 = 1 := by
                            have hbit : (d &&& 1#64).toNat = d.toNat % 2 := by
                              rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.and_one_is_mod]
                            have hne : d.toNat % 2 ≠ 0 := fun h0 =>
                              hoddD (BitVec.eq_of_toNat_eq (by
                                change (d &&& 1#64).toNat = 0; rw [hbit]; exact h0))
                            omega
                          have hoddN : n.toNat % 2 = 1 := by
                            have hbit : (n &&& 1#64).toNat = n.toNat % 2 := by
                              rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                Nat.and_one_is_mod]
                            have hne : n.toNat % 2 ≠ 0 := fun h0 =>
                              hodd (BitVec.eq_of_toNat_eq (by
                                change (n &&& 1#64).toNat = 0; rw [hbit]; exact h0))
                            omega
                          omega
                        | succ _ => omega⟩
                  · exact hJ x0 m rfl
                · exact hJ x0 m rfl
            · exact hNextK () m rfl
          · fbranch hk0 hkNe0
            · exact hJ 2#64 m rfl
            · fjoin_vars (inv := fun a2 m2 => m = m2)
              · rintro rfl; exact hJ a2 m rfl
              · fbranch hk1 hkNe1
                · exact hJ 7#64 m rfl
                · exact hJ 61#64 m rfl
        · fsteps_straight; exact hQ 1#64 (Or.inr rfl)
      · fsteps_straight; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩
  · fsteps_straight
    refine hJ (n - 1#64) 0#64 m ⟨rfl, hd0Pos, ?_⟩
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ n.toNat; omega)]
    simp

/-- `fmpz_poly_bi_mod_p(pool, rem_slot, z, p, p_bi) -> r` (`p` on OOM, else `zv mod p`). -/
theorem fmpz_poly_bi_mod_p_wp (Γ : Env)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpzPolyBiModPSpec xs m Q X → Func.wp Γ fmpz_poly_bi_mod_p.body xs m Q X := by
  rintro ⟨pool, remPtr, z, p, pBi, ⟨⟩⟩ m Q X
    ⟨st, zv, oldRem, R, hwf, hremNe, hp1, hp31, hdz, hdp, hm, hQ⟩
  have hpNe : p ≠ 0#64 := fun h => by rw [h] at hp1; simp at hp1
  dsimp only [Func.wp, fmpz_poly_bi_mod_p, fmpz_poly_bi_mod_p_body]
  fbranch hz1 hzNe1
  · have hzv0 : zv = 0 := (BigInt.Denotes.eq_one_iff hdz).mp hz1
    fsteps_straight
    exact hQ 0#64 oldRem st m hwf (PoolState.Extends.refl st)
      (Or.inr ⟨by simp; omega, by rw [hzv0, int_zero_emod_a]; rfl⟩) hm
  fbranch hodd hev
  · have hi : isInlineInt zv := (BigInt.Denotes.inline_iff hdz).mp hodd
    rcases hdz with ⟨_, rfl⟩ | ⟨hni, _⟩
    · have ⟨hshr, hmag⟩ := bv64_inline_mag hi
      fsteps_straight
      fjoin_vars (inv := fun mag m1 => m = m1 ∧ mag.toNat = zv.natAbs)
      · rintro ⟨rfl, hmagEq⟩
        fsteps_straight
        have hrNat : (mag % p).toNat = zv.natAbs % p.toNat := by
          rw [BitVec.toNat_umod, hmagEq]
        have hrLt : (mag % p).toNat < p.toNat := by rw [hrNat]; exact Nat.mod_lt _ (by omega)
        fjoin_vars (inv := fun rv m2 =>
          m = m2 ∧ rv.toNat < p.toNat ∧ (rv.toNat : Int) = zv.emod (p.toNat : Int))
        · rintro ⟨rfl, hrvLt, hrvEq⟩
          fsteps_straight
          exact hQ rv oldRem st m hwf (PoolState.Extends.refl st) (Or.inr ⟨hrvLt, hrvEq⟩) hm
        · fbranch hneg hnn
          · have hlt : zv < 0 := by
              by_cases h : zv < 0; · exact h
              · change encodeInline zv >>> 63#64 ≠ 0#64 at hneg
                rw [hshr] at hneg; simp [h] at hneg
            fbranch hrNz hr0
            · have hrPos : 0 < zv.natAbs % p.toNat := by
                rw [← hrNat]; exact bv64_ne_zero_toNat_pos hrNz
              have hsub : (p - mag % p).toNat = p.toNat - zv.natAbs % p.toNat := by
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hrLt)), hrNat]
              fsteps_straight; refine hJ (p - mag % p) m ⟨rfl, by omega, ?_⟩
              rw [hsub]
              have hzEq : zv = -(zv.natAbs : Int) := by omega
              have hdiv := Nat.div_add_mod zv.natAbs p.toNat
              have h1 : zv =
                  ((p.toNat - zv.natAbs % p.toNat : Nat) : Int) +
                    (-((zv.natAbs / p.toNat + 1 : Nat) : Int)) * (p.toNat : Int) := by
                have hmul : ((zv.natAbs / p.toNat + 1 : Nat) : Int) * (p.toNat : Int) =
                    ((p.toNat * (zv.natAbs / p.toNat) + p.toNat : Nat) : Int) := by
                  rw [← Int.natCast_mul, Nat.add_one_mul, Nat.mul_comm]
                rw [Int.neg_mul]; omega
              conv => rhs; rw [h1, int_add_mul_emod_self_right_a,
                int_emod_eq_of_lt_a (by omega) (by omega)]
            · have hr0N : zv.natAbs % p.toNat = 0 := by
                rw [← hrNat]; exact bv64_eq_zero_toNat hr0
              fsteps_straight; refine hJ (mag % p) m ⟨rfl, hrLt, ?_⟩
              rw [hrNat, hr0N]
              have hzEq : zv = -(zv.natAbs : Int) := by omega
              have hdvd : (p.toNat : Int) ∣ zv := by
                rw [hzEq]
                exact Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hr0N))
              rw [int_emod_eq_zero_of_dvd_a hdvd]; rfl
          · have hnnZ : 0 ≤ zv := by
              by_cases h : zv < 0
              · change encodeInline zv >>> 63#64 = 0#64 at hnn
                rw [hshr] at hnn; simp [h] at hnn
              · omega
            fsteps_straight; refine hJ (mag % p) m ⟨rfl, hrLt, ?_⟩
            rw [hrNat, int_natCast_emod_a]
            have hzn : (zv.natAbs : Int) = zv := by omega
            rw [hzn]
      · fbranch hnegM hnnM
        · have hlt : zv < 0 := by
            by_cases h : zv < 0; · exact h
            · change encodeInline zv >>> 63#64 ≠ 0#64 at hnegM
              rw [hshr] at hnegM; simp [h] at hnegM
          fsteps_straight
          exact hJ _ m ⟨rfl, by simp only [hlt, ↓reduceIte, biSignBit] at hmag; exact hmag⟩
        · have hnn : ¬ zv < 0 := fun h => by
            change encodeInline zv >>> 63#64 = 0#64 at hnnM
            rw [hshr] at hnnM; simp [h] at hnnM
          fsteps_straight
          exact hJ _ m ⟨rfl, by simp only [hnn, ↓reduceIte, biSignBit] at hmag; exact hmag⟩
    · exact absurd hi hni
  · refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, zv, (p.toNat : Int), oldRem, R, hwf, hdz, hdp,
      by unfold optCell64; simp only [hremNe, ↓reduceIte]; exact hm, ?_⟩
    dsimp only; intro qh rh st' m' hwf' hExt hres hm'
    unfold optCell64 at hm'; simp only [hremNe, ↓reduceIte] at hm'
    fbranch hq0 hqNe
    · fsteps_straight; exact hQ p rh st' m' hwf' hExt (Or.inl rfl) hm'
    · have hrhDen : BigInt.Denotes st' rh (zv.emod (p.toNat : Int)) := by
        rcases hres with h | ⟨_, _, hrem⟩
        · exact absurd h hqNe
        · exact (hrem hremNe).2
      have hremBnd : 0 ≤ zv.emod (p.toNat : Int) ∧ zv.emod (p.toNat : Int) < (p.toNat : Int) :=
        ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      have hiR : isInlineInt (zv.emod (p.toNat : Int)) := by unfold isInlineInt; omega
      have hrhEq : rh = encodeInline (zv.emod (p.toNat : Int)) := by
        rcases hrhDen with ⟨_, rfl⟩ | ⟨hni, _⟩
        · rfl
        · exact absurd hiR hni
      have hshrR : (rh >>> 1#64).toNat = (zv.emod (p.toNat : Int)).toNat := by
        rw [hrhEq, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
          encodeInline_toNat hiR, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.shiftRight_eq_div_pow, Nat.pow_one]
        simp only [hremBnd.1, ↓reduceIte]; omega
      have hldRem : loadVal m' i64 remPtr = some rh := loadVal_cell64 (fperm% hm')
      fsteps_straight; refine wp_ld hldRem ?_; fsteps_straight
      refine hQ (rh >>> 1#64) rh st' m' hwf' hExt (Or.inr ⟨by omega, ?_⟩) hm'
      rw [hshrR]; omega

/-! ## 2. `fmpz_poly_nmod_gcd_wp` (Ring-Theoretic Linear Combination Invariant) -/

/-- `fmpz_poly_nmod_gcd(a, la, b, lb, p) -> glen`: monic linear combination `g ≡ S*A + T*B (mod p)`
with zero primality assumption on `p`. -/
theorem fmpz_poly_nmod_gcd_wp (Γ : Env)
    (hPow : Γ.Has "fmpz_poly_nmod_pow" fmpzPolyNmodPowSpec) :
    ∀ xs m Q X, fmpzPolyNmodGcdSpec xs m Q X → Func.wp Γ fmpz_poly_nmod_gcd.body xs m Q X := by
  rintro ⟨aPtr, la0, bPtr, lb0, p, ⟨⟩⟩ m Q X
    ⟨aWs0, bWs0, R, hp1, hp32, hla0, hlb0, hba, hla58, haLt0, hbLt0, hm, hQ⟩
  have hpNe : p ≠ 0#64 := fun h => by rw [h] at hp1; simp at hp1
  let A0 : FmpzPoly := aWs0.map fun w => (w.toNat : Int)
  let B0 : FmpzPoly := bWs0.map fun w => (w.toNat : Int)
  dsimp only [Func.wp, fmpz_poly_nmod_gcd, fmpz_poly_nmod_gcd_body]
  -- Trim `la`, then trim `lb`, then main Euclid loop
  fwhile_vars (μ := fun la => la.toNat)
    (inv := fun la ml => m = ml ∧ la.toNat ≤ aWs0.length ∧
      ∀ i, la.toNat ≤ i → (hi : i < aWs0.length) → aWs0[i]'hi = 0#64)
  · rintro ⟨rfl, hlaLe, haz⟩
    refine wp_join_state0 (α := Unit)
      (Inv := fun _ ml => m = ml ∧ ((hpos : 0 < la.toNat) → aWs0[la.toNat - 1]'(by omega) ≠ 0#64))
      ?_ ?_; rotate_left
    · intro _ hExitA
      fbranch hlaGt hlaEq0
      · have hlaPos : 0 < la.toNat := hlaGt
        have hidx := bv64_sub1_toNat (x := la) (by omega)
        have hld : loadVal m i64 (aPtr + (la - 1#64) * 8#64) =
            some (aWs0[(la - 1#64).toNat]'(by omega)) :=
          array64_load_idx (by omega) (fperm% hm)
        refine ⟨_, hld, ?_⟩
        fbranch hz hnz
        · fsteps_straight
          refine hBack (la - 1#64) m (by omega) ⟨rfl, by omega, fun i hi1 hi2 => ?_⟩
          by_cases he : i = la.toNat - 1
          · subst he; simpa [hidx] using hz
          · exact haz i (by omega) hi2
        · exact hExitA () m ⟨rfl, fun _ => by simpa [hidx] using hnz⟩
      · exact hExitA () m ⟨rfl, fun h => by change la.toNat ≤ 0 at hlaEq0; omega⟩
    rintro _ _ _ ⟨rfl, haTopNz⟩; dsimp only [Blocks.get_here]
    fwhile_vars (μ := fun lb => lb.toNat)
      (inv := fun lb ml => m = ml ∧ lb.toNat ≤ bWs0.length ∧
        ∀ i, lb.toNat ≤ i → (hi : i < bWs0.length) → bWs0[i]'hi = 0#64)
    · rintro ⟨rfl, hlbLe, hbz⟩
      refine wp_join_state0 (α := Unit)
        (Inv := fun _ ml => m = ml ∧
          ((hpos : 0 < lb.toNat) → bWs0[lb.toNat - 1]'(by omega) ≠ 0#64)) ?_ ?_; rotate_left
      · intro _ hExitB
        fbranch hlbGt hlbEq0
        · have hlbPos : 0 < lb.toNat := hlbGt
          have hidxB := bv64_sub1_toNat (x := lb) (by omega)
          have hldB : loadVal m i64 (bPtr + (lb - 1#64) * 8#64) =
              some (bWs0[(lb - 1#64).toNat]'(by omega)) :=
            array64_load_idx (by omega) (fperm% hm)
          refine ⟨_, hldB, ?_⟩
          fbranch hzB hnzB
          · fsteps_straight
            refine hBack (lb - 1#64) m (by omega) ⟨rfl, by omega, fun i hi1 hi2 => ?_⟩
            by_cases he : i = lb.toNat - 1
            · subst he; simpa [hidxB] using hzB
            · exact hbz i (by omega) hi2
          · exact hExitB () m ⟨rfl, fun _ => by simpa [hidxB] using hnzB⟩
        · exact hExitB () m ⟨rfl, fun h => by change lb.toNat ≤ 0 at hlbEq0; omega⟩
      rintro _ _ _ ⟨rfl, hbTopNz⟩; dsimp only [Blocks.get_here]
      have hinv_b : lb.toNat = bWs0.length ∨ bWs0[bWs0.length - 1]! = 0#64 := by
        by_cases hfull : lb.toNat = bWs0.length
        · exact Or.inl hfull
        · right; have hlt : bWs0.length - 1 < bWs0.length := by omega
          rw [getElem!_pos bWs0 (bWs0.length - 1) hlt]; exact hbz _ (by omega) hlt
      fwhile_vars (μ := fun _ lb _ _ => lb.toNat)
        (inv := fun la lb cur nxt ml =>
          ∃ (swapped : Bool) (aWs bWs : List (BitVec 64)) (Sc Tc Sn Tn : FmpzPoly),
            aWs.length = aWs0.length ∧ bWs.length = bWs0.length ∧
            (cur = if swapped then bPtr else aPtr) ∧
            (nxt = if swapped then aPtr else bPtr) ∧
            let curWs := if swapped then bWs else aWs
            let nxtWs := if swapped then aWs else bWs
            ∃ (hlaL : la.toNat ≤ curWs.length) (hlbL : lb.toNat ≤ nxtWs.length),
            (0 < bWs0.length → bWs0[bWs0.length - 1]! ≠ 0#64 →
              lb.toNat ≤ bWs0.length ∧ (lb.toNat = 0 → la.toNat ≤ bWs0.length)) ∧
            (∀ w ∈ curWs.take la.toNat, w.toNat < p.toNat) ∧
            (∀ w ∈ nxtWs.take lb.toNat, w.toNat < p.toNat) ∧
            ((hpos : 0 < la.toNat) → (curWs[la.toNat - 1]'(by omega)) ≠ 0#64) ∧
            ((hpos : 0 < lb.toNat) → (nxtWs[lb.toNat - 1]'(by omega)) ≠ 0#64) ∧
            zPolyModCongr p.toNat ((curWs.take la.toNat).map fun w => (w.toNat : Int))
              (zPolyAdd (zPolyMul Sc A0) (zPolyMul Tc B0)) ∧
            zPolyModCongr p.toNat ((nxtWs.take lb.toNat).map fun w => (w.toNat : Int))
              (zPolyAdd (zPolyMul Sn A0) (zPolyMul Tn B0)) ∧
            (array64 aPtr aWs ⋆ array64 bPtr bWs ⋆ R) ml)
      · rintro ⟨swapped, aWs, bWs, Sc, Tc, Sn, Tn, haL, hbL, rfl, rfl,
          hlaL, hlbL, hlenB, hcurLt, hnxtLt, hcurNz, hnxtNz, hcurC, hnxtC, hml⟩
        have hOuterBack := hBack
        let curWs := if swapped then bWs else aWs
        let nxtWs := if swapped then aWs else bWs
        have hlaL' : la.toNat ≤ curWs.length := hlaL
        have hlbL' : lb.toNat ≤ nxtWs.length := hlbL
        have hcurLen : curWs.length ≤ aWs0.length := by cases swapped <;> simp [curWs] <;> omega
        have hnxtLen : nxtWs.length ≤ aWs0.length := by cases swapped <;> simp [nxtWs] <;> omega
        have hsplit_arr : (array64 (if swapped then bPtr else aPtr) curWs ⋆
            array64 (if swapped then aPtr else bPtr) nxtWs ⋆ R) ml := by
          cases swapped <;> simp only [curWs, nxtWs, ↓reduceIte] <;> fperm hml
        fbranch hlbPos0 hlbZero0
        · have hlbPos : 0 < lb.toNat := hlbPos0
          have hlbIdx := bv64_sub1_toNat (x := lb) (by omega)
          have hldLc : loadVal ml i64 ((if swapped then aPtr else bPtr) + (lb - 1#64) * 8#64) =
              some (nxtWs[lb.toNat - 1]'(by omega)) := by
            have h := array64_load_idx (by omega : (lb - 1#64).toNat < nxtWs.length)
              (fperm% hsplit_arr :
                (array64 (if swapped then aPtr else bPtr) nxtWs ⋆ _) ml)
            simpa [hlbIdx] using h
          let lc := nxtWs[lb.toNat - 1]'(by omega)
          have hlcLt : lc.toNat < p.toNat := hnxtLt lc (mem_take_getElem (by omega) hlbL')
          fsteps_straight; refine wp_ld hldLc ?_; fsteps_straight
          refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
          refine ⟨hp1, hp32, ?_⟩; dsimp only
          let invLc := BitVec.ofNat 64 ((lc.toNat ^ (p - 2#64).toNat) % p.toNat)
          have hinvLt : invLc.toNat < p.toNat := bv64_ofNat_mod_lt (by omega)
          fsteps_straight
          fbranch hbadInv hgoodInv
          · fsteps_straight
            exact hQ 0#64 aWs bWs ml haL hbL (Nat.zero_le _)
              (fun _ _ => Nat.zero_le _) (fun h => absurd h (Nat.lt_irrefl 0)) hml
          · have hunitLc : (lc.toNat * invLc.toNat) % p.toNat = 1 := by
              have h1 := bv64_mul_mod_lt32 hp1 hp32 hlcLt hinvLt
              change lc * invLc % p = 1#64 at hgoodInv
              rw [← h1, hgoodInv]; rfl
            fwhile_vars (μ := fun la' => la'.toNat)
              (inv := fun la' m' =>
                ∃ (curWs' : List (BitVec 64)) (Sc' Tc' : FmpzPoly),
                  ∃ (hcL' : curWs'.length = curWs.length) (hla'L : la'.toNat ≤ curWs.length),
                  (∀ w ∈ curWs'.take la'.toNat, w.toNat < p.toNat) ∧
                  ((hpos : 0 < la'.toNat) → (curWs'[la'.toNat - 1]'(by omega)) ≠ 0#64) ∧
                  zPolyModCongr p.toNat
                    ((curWs'.take la'.toNat).map fun w => (w.toNat : Int))
                    (zPolyAdd (zPolyMul Sc' A0) (zPolyMul Tc' B0)) ∧
                  (array64 (if swapped then bPtr else aPtr) curWs' ⋆
                   array64 (if swapped then aPtr else bPtr) nxtWs ⋆ R) m')
            · rintro ⟨curWs', Sc', Tc', hcL', hla'L, hcurLt', hcurNz', hcurC', hm'⟩
              have hLaBack := hBack
              fbranch hge hlt
              · have hla'Pos : 0 < la'.toNat := by omega
                have hla'Idx := bv64_sub1_toNat (x := la') (by omega)
                have hldTop : loadVal m' i64
                    ((if swapped then bPtr else aPtr) + (la' - 1#64) * 8#64) =
                    some (curWs'[la'.toNat - 1]'(by omega)) := by
                  have h := array64_load_idx (by omega : (la' - 1#64).toNat < curWs'.length)
                    (fperm% hm' :
                      (array64 (if swapped then bPtr else aPtr) curWs' ⋆ _) m')
                  simpa [hla'Idx] using h
                let topW := curWs'[la'.toNat - 1]'(by omega)
                have htopLt : topW.toNat < p.toNat :=
                  hcurLt' topW (mem_take_getElem (by omega) (by omega))
                fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
                let cBv := (topW * invLc) % p
                have hcLt : cBv.toNat < p.toNat := by
                  rw [bv64_mul_mod_lt32 hp1 hp32 htopLt hinvLt]; exact Nat.mod_lt _ (by omega)
                have hshNat : (la' - lb).toNat = la'.toNat - lb.toNat :=
                  BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)
                refine wp_join_state0 (α := Unit) (Inv := fun _ mSub =>
                  ∃ (curWs2 : List (BitVec 64)) (Sc2 Tc2 : FmpzPoly),
                    curWs2.length = curWs.length ∧
                    (∀ w ∈ curWs2.take (la'.toNat - 1), w.toNat < p.toNat) ∧
                    zPolyModCongr p.toNat
                      ((curWs2.take (la'.toNat - 1)).map fun w => (w.toNat : Int))
                      (zPolyAdd (zPolyMul Sc2 A0) (zPolyMul Tc2 B0)) ∧
                    (array64 (if swapped then bPtr else aPtr) curWs2 ⋆
                     array64 (if swapped then aPtr else bPtr) nxtWs ⋆ R) mSub) ?_ ?_
                · rintro _ _ mSub ⟨curWs2, Sc2, Tc2, hcL2, hcurLt2, hcurC2, hmSub⟩
                  dsimp only [Blocks.get_here]
                  fsteps_straight
                  fwhile_vars (μ := fun lx => lx.toNat)
                    (inv := fun lx mT => mSub = mT ∧ lx.toNat ≤ la'.toNat - 1 ∧
                      ∀ i, lx.toNat ≤ i → (hi : i < la'.toNat - 1) →
                        (curWs2[i]'(by omega)) = 0#64)
                  · rintro ⟨rfl, hlxLe, htz⟩
                    fbranch hlxPos hlx0
                    · have hlxP : 0 < lx.toNat := hlxPos
                      have hlxIdx := bv64_sub1_toNat (x := lx) (by omega)
                      have hldX : loadVal mSub i64
                          ((if swapped then bPtr else aPtr) + (lx - 1#64) * 8#64) =
                          some (curWs2[lx.toNat - 1]'(by omega)) := by
                        have h := array64_load_idx (by omega : (lx - 1#64).toNat < curWs2.length)
                          (fperm% hmSub :
                            (array64 (if swapped then bPtr else aPtr) curWs2 ⋆ _) mSub)
                        simpa [hlxIdx] using h
                      refine ⟨_, hldX, ?_⟩
                      fbranch hx0 hxNe
                      · fsteps_straight
                        refine hBack (lx - 1#64) mSub (by omega) ⟨rfl, by omega, fun i h1 h2 => ?_⟩
                        by_cases he : i = lx.toNat - 1
                        · subst he; exact hx0
                        · exact htz i (by omega) h2
                      · have htrimCongr := nmod_gcd_trim_congr (p := p.toNat) hlxLe (by omega) htz
                        exact hLaBack lx mSub (by omega)
                          ⟨curWs2, Sc2, Tc2, hcL2, by omega,
                           fun w hw => hcurLt2 w (mem_take_of_le (by omega) hw),
                           fun _ => hxNe, zPolyModCongr_trans htrimCongr hcurC2, hmSub⟩
                    · have htrimCongr := nmod_gcd_trim_congr (p := p.toNat) hlxLe (by omega) htz
                      exact hLaBack lx mSub (by omega)
                        ⟨curWs2, Sc2, Tc2, hcL2, by omega,
                         fun w hw => hcurLt2 w (mem_take_of_le (by omega) hw),
                         fun h => by change lx.toNat ≤ 0 at hlx0; omega,
                         zPolyModCongr_trans htrimCongr hcurC2, hmSub⟩
                  · fsteps_straight
                    exact hJ (la' - 1#64) mSub ⟨rfl, by omega, fun _ h1 h2 => by omega⟩
                · intro _ hJSub
                  fbranch hcNe hc0
                  · let multP : FmpzPoly := zPolyShift (la'.toNat - lb.toNat) [(cBv.toNat : Int)]
                    let Sc2 := zPolySub Sc' (zPolyMul multP Sn)
                    let Tc2 := zPolySub Tc' (zPolyMul multP Tn)
                    fwhile_vars (μ := fun j => lb.toNat - j.toNat)
                      (inv := fun j mJ =>
                        ∃ curWsJ : List (BitVec 64),
                          ∃ (hcLJ : curWsJ.length = curWs.length) (hjLe : j.toNat ≤ lb.toNat),
                          (∀ idx (hi : idx < la'.toNat), (curWsJ[idx]'(by omega)).toNat < p.toNat) ∧
                          (∀ idx (hi : idx < la'.toNat),
                            ((curWsJ[idx]'(by omega)).toNat : Int) =
                              if la'.toNat - lb.toNat ≤ idx ∧
                                  idx < la'.toNat - lb.toNat + j.toNat then
                                ((curWs'[idx]'(by omega)).toNat -
                                  (cBv.toNat : Int) *
                                    (nxtWs[idx - (la'.toNat - lb.toNat)]'(by omega)).toNat).emod
                                  (p.toNat : Int)
                              else ((curWs'[idx]'(by omega)).toNat : Int)) ∧
                          (array64 (if swapped then bPtr else aPtr) curWsJ ⋆
                           array64 (if swapped then aPtr else bPtr) nxtWs ⋆ R) mJ)
                    · rintro ⟨curWsJ, hcLJ, hjLe, hltJ, hvalJ, hmJ⟩
                      fbranch hjLt hjGe
                      · have hjN : j.toNat < lb.toNat := hjLt
                        have hldNj : loadVal mJ i64
                            ((if swapped then aPtr else bPtr) + j * 8#64) =
                            some (nxtWs[j.toNat]'(by omega)) :=
                          array64_load_idx (by omega)
                            (fperm% hmJ :
                              (array64 (if swapped then aPtr else bPtr) nxtWs ⋆ _) mJ)
                        let nj := nxtWs[j.toNat]'(by omega)
                        have hnjLt : nj.toNat < p.toNat :=
                          hnxtLt nj (mem_take_getElem hjN hlbL')
                        have hposIdx : (la' - lb + j).toNat = la'.toNat - lb.toNat + j.toNat := by
                          rw [BitVec.toNat_add, hshNat, Nat.mod_eq_of_lt (by omega)]
                        have hldOld : loadVal mJ i64
                            ((if swapped then bPtr else aPtr) + (la' - lb + j) * 8#64) =
                            some (curWsJ[la'.toNat - lb.toNat + j.toNat]'(by omega)) := by
                          have h := array64_load_idx
                            (by omega : (la' - lb + j).toNat < curWsJ.length)
                            (fperm% hmJ :
                              (array64 (if swapped then bPtr else aPtr) curWsJ ⋆ _) mJ)
                          simpa [hposIdx] using h
                        fsteps_straight; refine wp_ld hldNj ?_; fsteps_straight
                        refine wp_ld hldOld ?_; fsteps_straight
                        let tBv := (cBv * nj) % p
                        let oldBv := curWsJ[la'.toNat - lb.toNat + j.toNat]'(by omega)
                        have htLt : tBv.toNat < p.toNat := by
                          rw [bv64_mul_mod_lt32 hp1 hp32 hcLt hnjLt]; exact Nat.mod_lt _ (by omega)
                        have holdLt : oldBv.toNat < p.toNat := hltJ _ (by omega)
                        have hsubRes := nmod_sub_eq_emod hp1 hp32 holdLt htLt
                        dsimp only at hsubRes
                        let newW := if tBv ≤ oldBv then oldBv - tBv else oldBv + p - tBv
                        fjoin_vars (inv := fun w m1 => mJ = m1 ∧ w = newW)
                        · rintro ⟨rfl, rfl⟩
                          obtain ⟨hokS, hmJ1⟩ := array64_store_idx (v := newW)
                            (by omega : (la' - lb + j).toNat < curWsJ.length)
                            (fperm% hmJ :
                              (array64 (if swapped then bPtr else aPtr) curWsJ ⋆ _) mJ)
                          have hj1 := bv64_add1_toNat (x := j) (by omega)
                          fsteps_straight; refine wp_st hokS ?_; fsteps_straight
                          refine hBack (j + 1#64) _ (by omega)
                            ⟨curWsJ.set (la'.toNat - lb.toNat + j.toNat) newW,
                             by simp [hcLJ], by omega, ?_, ?_, ?_⟩
                          · intro idx hi
                            by_cases he : idx = la'.toNat - lb.toNat + j.toNat
                            · subst he; rw [List.getElem_set_self]; exact hsubRes.1
                            · rw [List.getElem_set_ne (Ne.symm he)]; exact hltJ idx hi
                          · intro idx hi; rw [hj1]
                            exact nmod_gcd_sub_j_step hp1 hp32 (by omega) (by rw [hcLJ, ← hcL'])
                              hlbL' hjN hge hcLt hnjLt hi rfl hsubRes.2 hvalJ
                          · rw [hposIdx] at hmJ1; fperm hmJ1
                        · fbranch hgeT hltT
                          · have hleT : tBv ≤ oldBv := BitVec.le_def.mpr hgeT
                            fsteps_straight; exact hJ (oldBv - tBv) mJ ⟨rfl, by simp [newW, hleT]⟩
                          · have hnleT : ¬ tBv ≤ oldBv := fun h => by
                              have hle := BitVec.le_def.mp h
                              change oldBv.toNat < tBv.toNat at hltT; omega
                            fsteps_straight
                            exact hJ (oldBv + p - tBv) mJ ⟨rfl, by simp [newW, hnleT]⟩
                      · have hjEq : j.toNat = lb.toNat := by omega
                        have hcongr2 := nmod_gcd_sub_congr hp1 hp32 (by omega)
                          (by rw [hcLJ, ← hcL']) hlbL' hlbPos hge htopLt hinvLt rfl hunitLc
                          (by rw [hjEq] at hvalJ; exact hvalJ) hcurC' hnxtC
                        fsteps_straight
                        refine hJSub () mJ ⟨curWsJ, Sc2, Tc2, hcLJ, fun w hw => ?_, hcongr2, hmJ⟩
                        obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hw
                        rw [List.getElem_take]; exact hltJ idx (by simp [hcLJ] at hi; omega)
                    · fsteps_straight; refine hJ 0#64 m' ⟨curWs', hcL', Nat.zero_le _,
                        fun idx hi => hcurLt' _ (mem_take_getElem hi (by omega)),
                        fun idx hi => by
                          simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
                            show ¬ (la'.toNat - lb.toNat ≤ idx ∧ idx < la'.toNat - lb.toNat) by
                              omega,
                            ↓reduceIte], hm'⟩
                  · have hdropTop := nmod_gcd_zero_top_congr hp1 hp32 hla'Pos (by omega)
                      htopLt hinvLt hc0 hunitLc
                    fsteps_straight
                    exact hJSub () m' ⟨curWs', Sc', Tc', hcL',
                      fun w hw => hcurLt' w (mem_take_of_le (by omega) hw),
                      zPolyModCongr_trans hdropTop hcurC', hm'⟩
              · fsteps_straight
                refine hOuterBack lb la' (if swapped then aPtr else bPtr)
                  (if swapped then bPtr else aPtr) m' hlt ?_
                cases swapped with
                | false =>
                  have hcL0 : curWs'.length = aWs0.length := by simp [curWs] at hcL'; omega
                  refine ⟨true, curWs', bWs, Sn, Tn, Sc', Tc', hcL0,
                    hbL, rfl, rfl, hlbL', by simp only [↓reduceIte]; omega,
                    fun hbp hbnz => by
                      have hB := (hlenB hbp hbnz).1
                      exact ⟨by omega, fun _ => by omega⟩,
                    hnxtLt, hcurLt', hnxtNz, hcurNz', hnxtC, hcurC', fperm% hm'⟩
                | true =>
                  have hcL0 : curWs'.length = bWs0.length := by simp [curWs] at hcL'; omega
                  refine ⟨false, aWs, curWs', Sn, Tn, Sc', Tc', haL,
                    hcL0, rfl, rfl, hlbL', by simp only [Bool.false_eq_true, ↓reduceIte]; omega,
                    fun hbp hbnz => by
                      have hB := (hlenB hbp hbnz).1
                      exact ⟨by omega, fun _ => by omega⟩,
                    hnxtLt, hcurLt', hnxtNz, hcurNz', hnxtC, hcurC', fperm% hm'⟩
            · fsteps_straight
              exact hJ la ml ⟨curWs, Sc, Tc, rfl, hlaL, hcurLt, hcurNz, hcurC, hsplit_arr⟩
        · have hlbEq0 : lb.toNat = 0 := by change lb.toNat ≤ 0 at hlbZero0; omega
          refine wp_join_state0 (α := Unit) (Inv := fun _ mEnd => Q (la, ()) mEnd) ?_ ?_
          · rintro _ _ mEnd hQEnd; dsimp only [Blocks.get_here]; fsteps_straight; exact hQEnd
          intro _ hRetLa
          fbranch hlaPos0 hlaEq0_end
          · have hlaPos : 0 < la.toNat := hlaPos0
            have hlaIdx := bv64_sub1_toNat (x := la) (by omega)
            have hldLc : loadVal ml i64 ((if swapped then bPtr else aPtr) + (la - 1#64) * 8#64) =
                some (curWs[la.toNat - 1]'(by omega)) := by
              have h := array64_load_idx (by omega : (la - 1#64).toNat < curWs.length)
                (fperm% hsplit_arr :
                  (array64 (if swapped then bPtr else aPtr) curWs ⋆ _) ml)
              simpa [hlaIdx] using h
            let lc := curWs[la.toNat - 1]'(by omega)
            have hlcLt : lc.toNat < p.toNat := hcurLt lc (mem_take_getElem (by omega) hlaL')
            fsteps_straight; refine wp_ld hldLc ?_; fsteps_straight
            refine wp_call_spec hPow ?_; dsimp only [vals, Arg.val]
            refine ⟨hp1, hp32, ?_⟩; dsimp only
            let invLc := BitVec.ofNat 64 ((lc.toNat ^ (p - 2#64).toNat) % p.toNat)
            have hinvLt : invLc.toNat < p.toNat := bv64_ofNat_mod_lt (by omega)
            fsteps_straight
            fbranch hbadEnd hgoodEnd
            · fsteps_straight
              exact hQ 0#64 aWs bWs ml haL hbL (Nat.zero_le _)
                (fun _ _ => Nat.zero_le _) (fun h => absurd h (Nat.lt_irrefl 0)) hml
            · have hunitEnd : (lc.toNat * invLc.toNat) % p.toNat = 1 := by
                have h1 := bv64_mul_mod_lt32 hp1 hp32 hlcLt hinvLt
                change lc * invLc % p = 1#64 at hgoodEnd
                rw [← h1, hgoodEnd]; rfl
              fwhile_vars (μ := fun i => la.toNat - i.toNat)
                (inv := fun i mI =>
                  ∃ aWsI : List (BitVec 64),
                    ∃ (haLI : aWsI.length = aWs0.length) (hiLe : i.toNat ≤ la.toNat),
                    (∀ k (hk : k < i.toNat),
                      (aWsI[k]'(by omega)).toNat =
                        ((curWs[k]'(by omega)).toNat * invLc.toNat) % p.toNat) ∧
                    (∀ k (hk : i.toNat ≤ k) (hk2 : k < la.toNat),
                      !swapped = true → aWsI[k]'(by omega) = curWs[k]'(by omega)) ∧
                    (array64 aPtr aWsI ⋆ array64 bPtr bWs ⋆ R) mI)
              · rintro ⟨aWsI, haLI, hiLe, hdone, hrest, hmI⟩
                fbranch hiLt hiGe
                · have hiN : i.toNat < la.toNat := hiLt
                  have hldCi : loadVal mI i64 ((if swapped then bPtr else aPtr) + i * 8#64) =
                      some (curWs[i.toNat]'(by omega)) := by
                    cases swapped with
                    | false =>
                      have h := array64_load_idx (by omega : i.toNat < aWsI.length)
                        (fperm% hmI : (array64 aPtr aWsI ⋆ _) mI)
                      simpa [hrest i.toNat (Nat.le_refl _) hiN rfl] using h
                    | true =>
                      have hbLen : la.toNat ≤ bWs.length := by simpa [curWs] using hlaL'
                      exact array64_load_idx (by omega : i.toNat < bWs.length)
                        (fperm% hmI : (array64 bPtr bWs ⋆ _) mI)
                  let ci := curWs[i.toNat]'(by omega)
                  have hciLt : ci.toNat < p.toNat := hcurLt ci (mem_take_getElem hiN hlaL')
                  fsteps_straight; refine wp_ld hldCi ?_; fsteps_straight
                  obtain ⟨hokA, hmI1⟩ := array64_store_idx (v := (ci * invLc) % p)
                    (by omega : i.toNat < aWsI.length)
                    (fperm% hmI : (array64 aPtr aWsI ⋆ _) mI)
                  have hi1 := bv64_add1_toNat (x := i) (by omega)
                  fsteps_straight; refine wp_st hokA ?_; fsteps_straight
                  refine hBack (i + 1#64) _ (by omega)
                    ⟨aWsI.set i.toNat ((ci * invLc) % p), by simp [haLI], by omega,
                     ?_, ?_, fperm% hmI1⟩
                  · intro k hk
                    by_cases hke : k = i.toNat
                    · subst hke; rw [List.getElem_set_self]
                      exact bv64_mul_mod_lt32 hp1 hp32 hciLt hinvLt
                    · rw [List.getElem_set_ne (Ne.symm hke)]; exact hdone k (by omega)
                  · intro k hk1 hk2 hns
                    rw [List.getElem_set_ne (by omega)]
                    exact hrest k (by omega) hk2 hns
                · exact hRetLa () mI (hQ la aWsI bWs mI haLI hbL (by omega)
                    (fun hbp hbnz => (hlenB hbp hbnz).2 hlbEq0)
                    (fun _ => nmod_gcd_scaled_post hp1 hlaPos hlaL' (by omega) hunitEnd
                      (fun k hk => hdone k (by omega)) hcurC) hmI)
              · fsteps_straight
                exact hJ 0#64 ml ⟨aWs, haL, Nat.zero_le _,
                  fun _ h => absurd h (Nat.not_lt_zero _),
                  fun k _ _ hns => by cases swapped <;> simp [curWs] at hns ⊢, hml⟩
          · exact hRetLa () ml (hQ la aWs bWs ml haL hbL (by omega)
              (fun _ _ => by change la.toNat ≤ 0 at hlaEq0_end; omega)
              (fun h => by change la.toNat ≤ 0 at hlaEq0_end; omega) hml)
      · fsteps_straight
        exact hJ la lb aPtr bPtr m
          ⟨false, aWs0, bWs0, zPolyOne, [], [], zPolyOne, rfl, rfl, rfl, rfl,
           hlaLe, hlbLe,
           fun hbp hbnz => ⟨hlbLe, fun h0 => by
             rcases hinv_b with hfull | hbz0
             · omega
             · exact absurd hbz0 hbnz⟩,
           fun w hw => haLt0 w (List.mem_of_mem_take hw),
           fun w hw => hbLt0 w (List.mem_of_mem_take hw),
           haTopNz, hbTopNz,
           by rw [zPolyOne_mul, zPolyZero_mul, zPolyAdd_zero, zPolyNormalise_idemp]
              exact nmod_gcd_trim_to_base hlaLe haz,
           by rw [zPolyZero_mul, zPolyOne_mul, zPolyZero_add, zPolyNormalise_idemp]
              exact nmod_gcd_trim_to_base hlbLe hbz,
           hm⟩
    · fsteps_straight; exact hJ lb0 m ⟨rfl, by omega, fun _ h1 h2 => by omega⟩
  · fsteps_straight; exact hJ la0 m ⟨rfl, by omega, fun _ h1 h2 => by omega⟩

/-! ## 3. `fmpz_poly_evaluate_fmpq_wp`, `power_sums_naive_wp`, `power_sums_to_poly_wp` -/

/-- `fmpz_poly_evaluate_fmpq(pool, res, p, x) -> {0, 1}`: exact homogeneous Horner evaluation. -/
theorem fmpz_poly_evaluate_fmpq_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, fmpzPolyEvaluateFmpqSpec xs m Q X →
      Func.wp Γ fmpz_poly_evaluate_fmpq.body xs m Q X := by
  rintro ⟨pool, resPtr, pPtr, xPtr, ⟨⟩⟩ m Q X ⟨st, P, x, R, hwf, hm, hQ⟩
  obtain ⟨cPtr, hs, tail, _, hlen, hlt, hden, hfP⟩ := fmpzPolyAt_unpack
    (fperm% hm :
      (FmpzPolyAt st pPtr P ⋆
        (BiPool.At pool st ⋆ BigRat.Slot resPtr ⋆ BigRat.AtRat st xPtr x ⋆ R)) m)
  obtain ⟨xNumH, xDenH, ⟨hdxn, hdxd⟩, hldXn, hldXd, hfPX⟩ := Pair64At.load_pair
    (Inv := fun hn hd (q : BigRat) =>
      BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int))
    (by
      have h : (BigRat.AtRat st xPtr x ⋆ (cell64 pPtr cPtr ⋆
          cell64 (pPtr + 8#64) (BitVec.ofNat 64 P.length) ⋆
          cell64 (pPtr + 16#64) (BitVec.ofNat 64 (hs.length + tail.length)) ⋆
          array64 cPtr (hs ++ tail) ⋆ BiPool.At pool st ⋆ BigRat.Slot resPtr ⋆ R)) m := fperm% hfP
      unfold BigRat.AtRat BigRat.At at h
      exact sep_mono (fun _ ⟨hn, hd, hc, h1, h2⟩ => ⟨hn, hd, ⟨h1, h2⟩, hc⟩) h)
  have hldLen : loadVal m i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (fperm% hfP)
  have hldPtr : loadVal m i64 pPtr = some cPtr := loadVal_cell64 (fperm% hfP)
  have hPNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hxdPos : 0 < (x.den : Int) := by have := Nat.pos_of_ne_zero x.den_nz; omega
  have hxEq : (x.num : Rat) / (x.den : Rat) = x := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  dsimp only [Func.wp, fmpz_poly_evaluate_fmpq, fmpz_poly_evaluate_fmpq_body]
  fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
  fbranch hlen0 hlenNe0
  · have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hlen0; rwa [hPNat] at this)
    subst hP0
    have hslot : (Pair64Slot resPtr ⋆
        (BiPool.At pool st ⋆ FmpzPolyAt st pPtr [] ⋆ BigRat.AtRat st xPtr x ⋆ R)) m := by
      change (BigRat.Slot resPtr ⋆ _) m; fperm hm
    obtain ⟨hok0, hok1, hm2⟩ := Pair64Slot.store_cells (w0 := 1#64) (w1 := 3#64) hslot
    fsteps_straight; refine wp_st_imm hok0 ?_; fsteps_straight; refine wp_st_imm hok1 ?_
    fsteps_straight
    refine (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl ?_
    rw [evalZPoly]
    have hpack : ((cell64 resPtr 1#64 ⋆ cell64 (resPtr + 8#64) 3#64) ⋆
        (BiPool.At pool st ⋆ FmpzPolyAt st pPtr [] ⋆ BigRat.AtRat st xPtr x ⋆ R))
        (storeMem (storeMem m i64 resPtr 1#64) i64 (resPtr + 8#64) 3#64) := fperm% hm2
    rcases sep_iff.mp hpack with ⟨ma, mb, hu, hd, hma, hmb⟩
    have hbr : (BigRat.AtRat st resPtr 0 ⋆ _)
        (storeMem (storeMem m i64 resPtr 1#64) i64 (resPtr + 8#64) 3#64) :=
      sep_iff.mpr ⟨ma, mb, hu, hd, ⟨1#64, 3#64, hma, BigInt.Denotes.zero st, BigInt.Denotes.one st⟩,
        hmb⟩
    fperm hbr
  · have hPpos : 0 < P.length := Nat.pos_of_ne_zero fun h0 => hlenNe0 (by rw [h0]; rfl)
    have hldC0 : loadVal m i64 cPtr = some (hs[0]'(by omega)) := by
      have h := loadVal_array64 (i := 0) (by simp [hlen]; omega) (fperm% hfP :
        (array64 cPtr (hs ++ tail) ⋆ _) m)
      simpa [List.getElem_append_left (by omega : 0 < hs.length)] using h
    refine wp_join_state0 (α := Unit)
      (Inv := fun _ m1 => m = m1 ∧ evalZPoly P x = (P[0]'hPpos : Rat)) ?_ ?_
    · rintro _ _ _ ⟨rfl, heval⟩
      dsimp only [Blocks.get_here]
      have hslot : (Pair64Slot resPtr ⋆
          (BiPool.At pool st ⋆ FmpzPolyAt st pPtr P ⋆ BigRat.AtRat st xPtr x ⋆ R)) m := by
        change (BigRat.Slot resPtr ⋆ _) m; fperm hm
      obtain ⟨hok0, hok1, hm2⟩ := Pair64Slot.store_cells (w0 := hs[0]'(by omega)) (w1 := 3#64) hslot
      fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight
      refine wp_ld (by simpa using hldC0) ?_; fsteps_straight
      refine wp_st hok0 ?_; fsteps_straight; refine wp_st_imm hok1 ?_; fsteps_straight
      refine (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl ?_
      rw [heval]
      have hpack : ((cell64 resPtr (hs[0]'(by omega)) ⋆ cell64 (resPtr + 8#64) 3#64) ⋆
          (BiPool.At pool st ⋆ FmpzPolyAt st pPtr P ⋆ BigRat.AtRat st xPtr x ⋆ R))
          (storeMem (storeMem m i64 resPtr (hs[0]'(by omega))) i64 (resPtr + 8#64) 3#64) :=
        fperm% hm2
      rcases sep_iff.mp hpack with ⟨ma, mb, hu, hd, hma, hmb⟩
      have hbr : (BigRat.AtRat st resPtr (P[0]'hPpos : Rat) ⋆ _)
          (storeMem (storeMem m i64 resPtr (hs[0]'(by omega))) i64 (resPtr + 8#64) 3#64) :=
        sep_iff.mpr ⟨ma, mb, hu, hd, ⟨hs[0]'(by omega), 3#64, hma,
          BigIntListDenotes.getElem hden 0 (by omega) hPpos, BigInt.Denotes.one st⟩, hmb⟩
      fperm hbr
    intro _ hJ0
    fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
    fbranch hlen1 hlenNe1
    · have hP1 : P.length = 1 := by have := congrArg BitVec.toNat hlen1; rwa [hPNat] at this
      have heval : evalZPoly P x = (P[0]'hPpos : Rat) := by
        match P, hP1, hPpos with
        | [c0], _, _ => simp [evalZPoly, Rat.add_zero]
      exact hJ0 () m ⟨rfl, heval⟩
    · fsteps_straight; refine wp_ld hldXn ?_; fsteps_straight
      fbranch hx0 hxNe0
      · have hxnum0 : x.num = 0 := (BigInt.Denotes.eq_one_iff hdxn).mp hx0
        have hxVal0 : x = 0 := by rw [← hxEq, hxnum0]; grind
        have heval : evalZPoly P x = (P[0]'hPpos : Rat) := by
          match P, hPpos with
          | c0 :: cs, _ => simp [evalZPoly, hxVal0, Rat.add_zero]
        exact hJ0 () m ⟨rfl, heval⟩
      · have hldLast : loadVal m i64 (cPtr + (BitVec.ofNat 64 P.length - 1#64) * 8#64) =
            some (hs[P.length - 1]'(by omega)) := by
          have hidx : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPNat]; change 1 ≤ P.length; omega),
              hPNat]; rfl
          have h := array64_load_idx (by simp [hlen]; omega :
            (BitVec.ofNat 64 P.length - 1#64).toNat < (hs ++ tail).length)
            (fperm% hfP : (array64 cPtr (hs ++ tail) ⋆ _) m)
          simpa [hidx, List.getElem_append_left (by omega : P.length - 1 < hs.length)] using h
        have hMonoPX : ∀ {stA stB : PoolState} {S : Mem 64 → Prop} {mA : Mem 64},
            stA.Extends stB →
            (BiPool.At pool stB ⋆ S ⋆ FmpzPolyAt stA pPtr P ⋆ BigRat.AtRat stA xPtr x ⋆ R) mA →
            (BiPool.At pool stB ⋆ S ⋆ FmpzPolyAt stB pPtr P ⋆ BigRat.AtRat stB xPtr x ⋆ R) mA := by
          intro stA stB S mA hExt hmA
          have h1 := FmpzPolyAt.mono_sep hExt
            (fperm% hmA : (FmpzPolyAt stA pPtr P ⋆ _) mA)
          have h3 : (BigRat.AtRat stA xPtr x ⋆
              (BiPool.At pool stB ⋆ S ⋆ FmpzPolyAt stB pPtr P ⋆ R)) mA := fperm% h1
          have h4 := sep_mono (P' := BigRat.AtRat stB xPtr x)
            (fun _ => BigRat.AtRat.mono hExt) h3
          fperm h4
        fsteps_straight; refine wp_ld hldXn ?_; fsteps_straight; refine wp_ld hldXd ?_
        fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight; refine wp_ld hldLen ?_
        fsteps_straight; refine wp_ld hldLast ?_; fsteps_straight; refine wp_ld hldLen ?_
        fsteps_straight
        fwhile_vars (μ := fun _ _ i => i.toNat)
          (inv := fun numH qpowH i ml =>
            ∃ (stl : PoolState) (zn zq : Int),
              stl.Wf ∧ st.Extends stl ∧ i.toNat < P.length ∧ 0 < zq ∧
              BigInt.Denotes stl numH zn ∧ BigInt.Denotes stl qpowH zq ∧
              (zn : Rat) / (zq : Rat) = evalZPoly (P.drop i.toNat) x ∧
              (BiPool.At pool stl ⋆ BigRat.Slot resPtr ⋆
               FmpzPolyAt stl pPtr P ⋆ BigRat.AtRat stl xPtr x ⋆ R) ml)
        · rintro ⟨stl, zn, zq, hwfL, hExtL, hiltP, hzqPos, hdnL, hdqL, hInv, hml⟩
          fbranch hiGt hi0
          · have hiPos : 0 < i.toNat := hiGt
            have hiSub : (i - 1#64).toNat = i.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ i.toNat; omega)]; rfl
            refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, zn, x.num, BigRat.Slot resPtr ⋆ FmpzPolyAt stl pPtr P ⋆
              BigRat.AtRat stl xPtr x ⋆ R, hwfL, hdnL, BigInt.Denotes.mono hExtL hdxn,
              fperm% hml, ?_⟩
            dsimp only; intro num1 st1 m1 hwf1 hExtL1 hnum1Res hm1
            have hExt01 := PoolState.Extends.trans hExtL hExtL1
            have hm1Mono := hMonoPX (S := BigRat.Slot resPtr) (mA := m1) hExtL1
              (fperm% hm1)
            fbranch hn10 hn1Ne
            · fsteps_straight; exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt01).2 rfl hm1Mono
            have hnum1D : BigInt.Denotes st1 num1 (zn * x.num) := hnum1Res.resolve_left hn1Ne
            refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, zq, (x.den : Int), BigRat.Slot resPtr ⋆ FmpzPolyAt st1 pPtr P ⋆
              BigRat.AtRat st1 xPtr x ⋆ R, hwf1, BigInt.Denotes.mono hExtL1 hdqL,
              BigInt.Denotes.mono hExt01 hdxd, fperm% hm1Mono, ?_⟩
            dsimp only; intro qpow1 st2 m2 hwf2 hExt12 hqpow1Res hm2
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            have hm2Mono := hMonoPX (S := BigRat.Slot resPtr) (mA := m2) hExt12
              (fperm% hm2)
            fbranch hq10 hq1Ne
            · fsteps_straight; exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl hm2Mono
            have hqpow1D : BigInt.Denotes st2 qpow1 (zq * (x.den : Int)) :=
              hqpow1Res.resolve_left hq1Ne
            obtain ⟨cPtr2, hs2, tail2, _, hlen2, hlt2, hden2, hfP2⟩ := fmpzPolyAt_unpack
              (fperm% hm2Mono : (FmpzPolyAt st2 pPtr P ⋆ _) m2)
            have hldPtr2 : loadVal m2 i64 pPtr = some cPtr2 :=
              loadVal_cell64 (fperm% hfP2)
            have hldCi : loadVal m2 i64 (cPtr2 + (i - 1#64) * 8#64) =
                some (hs2[i.toNat - 1]'(by omega)) := by
              have h := array64_load_idx (by simp [hlen2]; omega :
                (i - 1#64).toNat < (hs2 ++ tail2).length)
                (fperm% hfP2 : (array64 cPtr2 (hs2 ++ tail2) ⋆ _) m2)
              simpa [hiSub, List.getElem_append_left (by omega : i.toNat - 1 < hs2.length)] using h
            have hdci :
                BigInt.Denotes st2 (hs2[i.toNat - 1]'(by omega)) (P[i.toNat - 1]'(by omega)) :=
              BigIntListDenotes.getElem hden2 (i.toNat - 1) (by omega) (by omega)
            have hzq1Pos : 0 < zq * (x.den : Int) := Int.mul_pos hzqPos hxdPos
            have hhorner :
                ((zn * x.num + P[i.toNat - 1]'(by omega) * (zq * (x.den : Int)) : Int) : Rat) /
                ((zq * (x.den : Int) : Int) : Rat) = evalZPoly (P.drop (i.toNat - 1)) x := by
              rw [evalZPoly_drop_step (by omega), show i.toNat - 1 + 1 = i.toNat by omega, ← hInv,
                ← hxEq, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul,
                Rat.intCast_natCast]
              have hzqNe : (zq : Rat) ≠ 0 := by
                intro h0; exact (by omega : zq ≠ 0) (Rat.intCast_inj.mp h0)
              have hxdNe : (x.den : Rat) ≠ 0 :=
                Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero x.den_nz))
              grind
            fsteps_straight; refine wp_ld hldPtr2 ?_; fsteps_straight
            refine wp_ld hldCi ?_; fsteps_straight
            fjoin_vars (inv := fun num2 m3 =>
              ∃ st3 : PoolState, st3.Wf ∧ st.Extends st3 ∧
                BigInt.Denotes st3 num2
                  (zn * x.num + P[i.toNat - 1]'(by omega) * (zq * (x.den : Int))) ∧
                BigInt.Denotes st3 qpow1 (zq * (x.den : Int)) ∧
                (BiPool.At pool st3 ⋆ BigRat.Slot resPtr ⋆
                 FmpzPolyAt st3 pPtr P ⋆ BigRat.AtRat st3 xPtr x ⋆ R) m3)
            · rintro ⟨st3, hwf3, hExt03, hdn3, hdq3, hm3⟩
              fsteps_straight
              exact hBack num2 qpow1 (i - 1#64) m3 (by omega)
                ⟨st3, zn * x.num + P[i.toNat - 1]'(by omega) * (zq * (x.den : Int)),
                 zq * (x.den : Int), hwf3, hExt03, by omega, hzq1Pos, hdn3, hdq3,
                 by rw [hiSub]; exact hhorner, hm3⟩
            · fbranch hciNe hci0
              · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                refine ⟨st2, P[i.toNat - 1]'(by omega), zq * (x.den : Int),
                  BigRat.Slot resPtr ⋆ FmpzPolyAt st2 pPtr P ⋆ BigRat.AtRat st2 xPtr x ⋆ R,
                  hwf2, hdci, hqpow1D, fperm% hm2Mono, ?_⟩
                dsimp only; intro term st3 m3 hwf3 hExt23 htermRes hm3
                have hExt03 := PoolState.Extends.trans hExt02 hExt23
                have hm3Mono := hMonoPX (S := BigRat.Slot resPtr) (mA := m3) hExt23
                  (fperm% hm3)
                fbranch ht0 htNe
                · fsteps_straight; exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl hm3Mono
                have htermD : BigInt.Denotes st3 term
                    (P[i.toNat - 1]'(by omega) * (zq * (x.den : Int))) :=
                  htermRes.resolve_left htNe
                refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                refine ⟨st3, zn * x.num, P[i.toNat - 1]'(by omega) * (zq * (x.den : Int)),
                  BigRat.Slot resPtr ⋆ FmpzPolyAt st3 pPtr P ⋆ BigRat.AtRat st3 xPtr x ⋆ R,
                  hwf3, BigInt.Denotes.mono (PoolState.Extends.trans hExt12 hExt23) hnum1D,
                  htermD, fperm% hm3Mono, ?_⟩
                dsimp only; intro num2 st4 m4 hwf4 hExt34 hnum2Res hm4
                have hExt04 := PoolState.Extends.trans hExt03 hExt34
                have hm4Mono := hMonoPX (S := BigRat.Slot resPtr) (mA := m4) hExt34
                  (fperm% hm4)
                fbranch hn20 hn2Ne
                · fsteps_straight; exact (hQ 0#64 st4 m4 (Or.inl rfl) hwf4 hExt04).2 rfl hm4Mono
                have hnum2D : BigInt.Denotes st4 num2
                    (zn * x.num + P[i.toNat - 1]'(by omega) * (zq * (x.den : Int))) :=
                  hnum2Res.resolve_left hn2Ne
                fsteps_straight
                exact hJ num2 m4 ⟨st4, hwf4, hExt04, hnum2D,
                  BigInt.Denotes.mono (PoolState.Extends.trans hExt23 hExt34) hqpow1D, hm4Mono⟩
              · have hc0 : P[i.toNat - 1]'(by omega) = 0 := (BigInt.Denotes.eq_one_iff hdci).mp hci0
                fsteps_straight
                exact hJ num1 m2 ⟨st2, hwf2, hExt02,
                  by rw [hc0, Int.zero_mul, Int.add_zero]; exact BigInt.Denotes.mono hExt12 hnum1D,
                  hqpow1D, hm2Mono⟩
          · have hiEq0 : i.toNat = 0 := by change i.toNat ≤ 0 at hi0; omega
            rw [hiEq0, List.drop_zero] at hInv
            refine wp_call_spec hNormOom ?_; dsimp only [vals, Arg.val]
            refine ⟨stl, zn, zq, FmpzPolyAt stl pPtr P ⋆ BigRat.AtRat stl xPtr x ⋆ R,
              hwfL, hdnL, hdqL, fperm% hml, ?_⟩
            dsimp only; intro rc st' m' hrc01 hwf' hExtL'
            have hExt0' := PoolState.Extends.trans hExtL hExtL'
            constructor
            · intro hrc1 hzqNe hm'
              have hmkEq : BigRat.mkNorm zn zq hzqNe = BigRat.ofRat (evalZPoly P x) := by
                have h1 : (BigRat.mkNorm zn zq hzqNe).toRat = (zn : Rat) / (zq : Rat) := by
                  rw [BigRat.toRat_mkNorm, Rat.divInt_eq_div]
                have h2 := congrArg BigRat.ofRat h1
                simpa [BigRat.ofRat_toRat, hInv] using h2
              have hm'Mono : (BiPool.At pool st' ⋆ BigRat.AtRat st' resPtr (evalZPoly P x) ⋆
                  FmpzPolyAt st' pPtr P ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' := by
                unfold BigRat.AtRat; rw [← hmkEq]
                exact hMonoPX hExtL' (fperm% hm')
              fsteps_straight; exact (hQ 1#64 st' m' (Or.inr rfl) hwf' hExt0').1 rfl hm'Mono
            · intro hrc0 hm'
              have hm'Mono := hMonoPX (S := BigRat.Slot resPtr) (mA := m') hExtL'
                (fperm% hm')
              fsteps_straight; exact (hQ 0#64 st' m' (Or.inl rfl) hwf' hExt0').2 rfl hm'Mono
        · fsteps_straight
          have hidx0 : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPNat]; change 1 ≤ P.length; omega),
              hPNat]; rfl
          refine hJ (hs[P.length - 1]'(by omega)) 3#64 (BitVec.ofNat 64 P.length - 1#64) m
            ⟨st, P[P.length - 1]'(by omega), 1, hwf, PoolState.Extends.refl st, by omega, by omega,
             BigIntListDenotes.getElem hden (P.length - 1) (by omega) (by omega),
             BigInt.Denotes.one st, ?_, hm⟩
          rw [hidx0, List.drop_eq_getElem_cons (by omega),
            List.drop_eq_nil_of_le (by omega), evalZPoly, evalZPoly]; grind

#assert_std3 fmpz_poly_nmod_pow_wp
#assert_std3 fmpz_poly_is_prime31_wp
#assert_std3 fmpz_poly_bi_mod_p_wp
#assert_std3 fmpz_poly_nmod_gcd_wp
#assert_std3 fmpz_poly_evaluate_fmpq_wp

end

end LeanQbe.T.Examples.Flint.Proofs
