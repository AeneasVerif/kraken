/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyNewtonMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyAlg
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
# FrameCalc WP Proofs for FLINT `fmpz_poly` Newton–Girard Ops & Closed `ModuleOk`

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `fmpz_poly_power_sums_naive`, `fmpz_poly_power_sums_to_poly`, `fmpz_poly_mulmod_monic`,
`fmpz_poly_composed_pow_monic`, `fmpz_poly_composed_op_monic`, plus closed `flintFmpzPolyMod_ok`.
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

public section

private theorem zPolyIntSumSpec_congr {f g : Nat → Int} {n : Nat}
    (h : ∀ k, k < n → f k = g k) : zPolyIntSumSpec f n = zPolyIntSumSpec g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [zPolyIntSumSpec]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem zPolyPowerSumSpecAux_ge (p : FmpzPoly) :
    ∀ fuel₁ fuel₂ k, k ≤ fuel₁ → k ≤ fuel₂ →
      zPolyPowerSumSpecAux p fuel₁ k = zPolyPowerSumSpecAux p fuel₂ k
  | 0, _, 0, _, _ => by cases ‹Nat› <;> rfl
  | _ + 1, 0, 0, _, _ => rfl
  | _ + 1, _ + 1, 0, _, _ => rfl
  | 0, _, _ + 1, h1, _ => absurd h1 (by omega)
  | _ + 1, 0, _ + 1, _, h2 => absurd h2 (by omega)
  | fuel₁ + 1, fuel₂ + 1, k + 1, h1, h2 => by
    simp only [zPolyPowerSumSpecAux]
    congr 2
    apply zPolyIntSumSpec_congr; intro j _
    rw [zPolyPowerSumSpecAux_ge p fuel₁ fuel₂ (k - j) (by omega) (by omega)]

theorem zPolyPowerSumSpec_zero (p : FmpzPoly) :
    zPolyPowerSumSpec p 0 = ((p.length - 1 : Nat) : Int) := rfl

theorem zPolyPowerSumSpec_succ (p : FmpzPoly) (k : Nat) :
    zPolyPowerSumSpec p (k + 1) =
      let d := p.length - 1
      let jLim := min k d
      let s := zPolyIntSumSpec
        (fun j => p.getD (d - (j + 1)) 0 * zPolyPowerSumSpec p (k - j)) jLim
      let extra : Int := if k + 1 ≤ d then ((k + 1 : Nat) : Int) * p.getD (d - (k + 1)) 0 else 0
      Int.neg (s + extra) := by
  simp only [zPolyPowerSumSpec, zPolyPowerSumSpecAux]
  congr 2
  apply zPolyIntSumSpec_congr; intro j _
  rw [zPolyPowerSumSpecAux_ge p k (k - j) (k - j) (Nat.sub_le k j) (Nat.le_refl _)]

/-- `fmpz_poly_power_sums_naive(pool, ps, monic, max_k) -> {0, 1}`: exact pure-integer
Newton–Girard power sums `zPolyPowerSumSpec M k`. -/
theorem fmpz_poly_power_sums_naive_wp (Γ : Env)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec) :
    ∀ xs m Q X, fmpzPolyPowerSumsNaiveSpec xs m Q X →
      Func.wp Γ fmpz_poly_power_sums_naive.body xs m Q X := by
  rintro ⟨pool, psPtr, mPtr, maxK, ⟨⟩⟩ m Q X ⟨st, M, psWs0, R, hwf, hpsLen, hps58, hm, hQ⟩
  obtain ⟨cM, hM, tM, _, hlM, hltM, hdM, hfM⟩ := fmpzPolyAt_unpack
    (fperm% hm :
      (FmpzPolyAt st mPtr M ⋆ (BiPool.At pool st ⋆ array64 psPtr psWs0 ⋆ R)) m)
  have hldLen : loadVal m i64 (mPtr + 8#64) = some (BitVec.ofNat 64 M.length) :=
    loadVal_cell64 (fperm% hfM)
  have hMNat : (BitVec.ofNat 64 M.length).toNat = M.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_power_sums_naive, fmpz_poly_power_sums_naive_body]
  fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
  fbranch hle1 hgt1
  · fsteps_straight
    exact (hQ 0#64 st psWs0 m (Or.inl rfl) hwf (PoolState.Extends.refl st) rfl).2 rfl hm
  rw [hMNat] at hgt1
  have hM2 : 2 ≤ M.length := by change 1 < M.length at hgt1; omega
  let d := M.length - 1
  have hdBv : (BitVec.ofNat 64 M.length - 1).toNat = d := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hMNat]; change 1 ≤ M.length; omega), hMNat]
    rfl
  have hdToInt : (BitVec.ofNat 64 M.length - 1).toInt = (d : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, hdBv]; simp [show 2 * d < 2 ^ 64 by omega]
  fsteps_straight; refine wp_ld hldLen ?_; fsteps_straight
  refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, array64 psPtr psWs0 ⋆ FmpzPolyAt st mPtr M ⋆ R, hwf, fperm% hm, ?_⟩
  dsimp only; intro p0 st0 m0 hwf0 hExt0 hp0Res hm0
  have hm0M : (BiPool.At pool st0 ⋆ array64 psPtr psWs0 ⋆ FmpzPolyAt st0 mPtr M ⋆ R) m0 :=
    FmpzPolyAt.mono_sep hExt0 (fperm% hm0 : (FmpzPolyAt st mPtr M ⋆ _) m0) |>
      fun h => by fperm h
  fbranch hp00 hp0Ne
  · fsteps_straight; exact (hQ 0#64 st0 psWs0 m0 (Or.inl rfl) hwf0 hExt0 rfl).2 rfl hm0M
  have hp0D : BigInt.Denotes st0 p0 (d : Int) := by
    have h := hp0Res.resolve_left hp0Ne; rwa [hdToInt] at h
  obtain ⟨hok0, hm1⟩ := store_array64 p0 (i := 0) (by omega : 0 < psWs0.length)
    (fperm% hm0M : (array64 psPtr psWs0 ⋆ _) m0)
  fsteps_straight; refine wp_st (by simpa using hok0) ?_; fsteps_straight
  fwhile_vars (μ := fun k => maxK.toNat + 1 - k.toNat)
    (inv := fun k ml =>
      ∃ (stl : PoolState) (psWs : List (BitVec 64)) (psZs : List Int),
        stl.Wf ∧ st.Extends stl ∧ psWs.length = psWs0.length ∧
        1 ≤ k.toNat ∧ k.toNat ≤ maxK.toNat + 1 ∧ psZs.length = k.toNat ∧
        BigIntListDenotes stl (psWs.take k.toNat) psZs ∧
        (∀ r, r < k.toNat → psZs.getD r 0 = zPolyPowerSumSpec M r) ∧
        (BiPool.At pool stl ⋆ array64 psPtr psWs ⋆ FmpzPolyAt stl mPtr M ⋆ R) ml)
  · rintro ⟨stl, psWs, psZs, hwfL, hExtL, hpsL, hk1, hkLe, hzL, hdenL, hpsVal, hml⟩
    have hOuterBack := hBack
    fbranch hkLeMax hkGtMax
    · have hkN : k.toNat ≤ maxK.toNat := hkLeMax
      fjoin_vars (inv := fun jLim m1 => ml = m1 ∧ jLim.toNat = min (k.toNat - 1) d)
      · rintro ⟨rfl, hjLimEq⟩
        -- Inner sum loop `j = 1 .. j_lim`
        fwhile_vars (μ := fun _ j => jLim.toNat + 1 - j.toNat)
          (inv := fun acc j mJ =>
            ∃ (stJ : PoolState) (zacc : Int),
              stJ.Wf ∧ stl.Extends stJ ∧ 1 ≤ j.toNat ∧ j.toNat ≤ jLim.toNat + 1 ∧
              BigInt.Denotes stJ acc zacc ∧
              zacc = zPolyIntSumSpec (fun r =>
                M.getD (d - (r + 1)) 0 * zPolyPowerSumSpec M (k.toNat - 1 - r)) (j.toNat - 1) ∧
              (BiPool.At pool stJ ⋆ array64 psPtr psWs ⋆ FmpzPolyAt stJ mPtr M ⋆ R) mJ)
        · rintro ⟨stJ, zacc, hwfJ, hExtLJ, hj1, hjLe, hdacc, hzacc, hmJ⟩
          have hExtJ := PoolState.Extends.trans hExtL hExtLJ
          fbranch hjLeLim hjGtLim
          · have hjN : j.toNat ≤ jLim.toNat := hjLeLim
            obtain ⟨cMJ, hMJ, tMJ, _, hlMJ, _, hdMJ, hfMJ⟩ := fmpzPolyAt_unpack
              (fperm% hmJ : (FmpzPolyAt stJ mPtr M ⋆ _) mJ)
            have hldMJ : loadVal mJ i64 mPtr = some cMJ := loadVal_cell64 (fperm% hfMJ)
            have hdjSub : ((BitVec.ofNat 64 M.length - 1) - j).toNat = d - j.toNat := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdBv]; omega), hdBv]
            have hkjSub : (k - j).toNat = k.toNat - j.toNat :=
              BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
            have hldAj : loadVal mJ i64 (cMJ + ((BitVec.ofNat 64 M.length - 1) - j) * 8#64) =
                some (hMJ[d - j.toNat]'(by omega)) := by
              have h := array64_load_idx (by simp [hlMJ]; omega :
                ((BitVec.ofNat 64 M.length - 1) - j).toNat < (hMJ ++ tMJ).length)
                (fperm% hfMJ : (array64 cMJ (hMJ ++ tMJ) ⋆ _) mJ)
              rw [List.getElem_append_left (by omega :
                ((BitVec.ofNat 64 M.length - 1) - j).toNat < hMJ.length)] at h
              simp only [hdjSub] at h; exact h
            have hldPj : loadVal mJ i64 (psPtr + (k - j) * 8#64) =
                some (psWs[k.toNat - j.toNat]'(by omega)) := by
              have h := array64_load_idx (by omega : (k - j).toNat < psWs.length)
                (fperm% hmJ : (array64 psPtr psWs ⋆ _) mJ)
              simpa [hkjSub] using h
            have hdAj :
                BigInt.Denotes stJ (hMJ[d - j.toNat]'(by omega)) (M.getD (d - j.toNat) 0) := by
              rw [list_getD_lt (by omega)]
              exact BigIntListDenotes.getElem hdMJ (d - j.toNat) (by omega) (by omega)
            have hdPj : BigInt.Denotes stJ (psWs[k.toNat - j.toNat]'(by omega))
                (zPolyPowerSumSpec M (k.toNat - j.toNat)) := by
              have h1 := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtLJ hdenL)
                (k.toNat - j.toNat) (by simp [hpsL]; omega) (by omega)
              rw [List.getElem_take] at h1
              rw [← hpsVal (k.toNat - j.toNat) (by omega), list_getD_lt (by omega)]
              exact h1
            have hj1Nat : (j + 1#64).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hstepVal :
                zacc + M.getD (d - j.toNat) 0 * zPolyPowerSumSpec M (k.toNat - j.toNat) =
                zPolyIntSumSpec (fun r =>
                  M.getD (d - (r + 1)) 0 * zPolyPowerSumSpec M (k.toNat - 1 - r)) j.toNat := by
              have hje : j.toNat = (j.toNat - 1) + 1 := by omega
              conv => rhs; rw [hje]
              simp only [zPolyIntSumSpec, ← hzacc,
                show j.toNat - 1 + 1 = j.toNat by omega,
                show k.toNat - 1 - (j.toNat - 1) = k.toNat - j.toNat by omega]
            fsteps_straight; refine wp_ld hldMJ ?_; fsteps_straight
            refine wp_ld hldAj ?_; fsteps_straight; refine wp_ld hldPj ?_; fsteps_straight
            -- Join after `if (aj != 1 && pj != 1)`
            fjoin_vars (inv := fun acc2 m2 =>
              ∃ st2 : PoolState, st2.Wf ∧ stl.Extends st2 ∧
                BigInt.Denotes st2 acc2
                  (zPolyIntSumSpec (fun r =>
                    M.getD (d - (r + 1)) 0 * zPolyPowerSumSpec M (k.toNat - 1 - r)) j.toNat) ∧
                (BiPool.At pool st2 ⋆ array64 psPtr psWs ⋆ FmpzPolyAt st2 mPtr M ⋆ R) m2)
            · rintro ⟨st2, hwf2, hExtL2, hdacc2, hm2⟩
              fsteps_straight; exact hBack acc2 (j + 1#64) m2 (by omega)
                ⟨st2, _, hwf2, hExtL2, by omega, by omega, hdacc2,
                 by rw [hj1Nat, Nat.add_sub_cancel], hm2⟩
            · fbranch hajNe haj0
              · fbranch hpjNe hpj0
                · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                  refine ⟨stJ, M.getD (d - j.toNat) 0, zPolyPowerSumSpec M (k.toNat - j.toNat),
                    array64 psPtr psWs ⋆ FmpzPolyAt stJ mPtr M ⋆ R, hwfJ, hdAj, hdPj,
                    fperm% hmJ, ?_⟩
                  dsimp only; intro t st1 m1 hwf1 hExtJ1 htRes hm1
                  have hExt01 := PoolState.Extends.trans hExtJ hExtJ1
                  have hm1M : (BiPool.At pool st1 ⋆ array64 psPtr psWs ⋆
                      FmpzPolyAt st1 mPtr M ⋆ R) m1 :=
                    FmpzPolyAt.mono_sep hExtJ1
                      (fperm% hm1 : (FmpzPolyAt stJ mPtr M ⋆ _) m1) |>
                      fun h => by fperm h
                  have hOuterJ := hJ
                  fjoin_vars (inv := fun acc2 m2 =>
                    ∃ st2 : PoolState, st2.Wf ∧ stl.Extends st2 ∧
                      (acc2 = 0#64 ∨ BigInt.Denotes st2 acc2
                        (zPolyIntSumSpec (fun r =>
                          M.getD (d - (r + 1)) 0 * zPolyPowerSumSpec M (k.toNat - 1 - r))
                          j.toNat)) ∧
                      (BiPool.At pool st2 ⋆ array64 psPtr psWs ⋆ FmpzPolyAt st2 mPtr M ⋆ R) m2)
                  · rintro ⟨st2, hwf2, hExtL2, hacc2Res, hm2⟩
                    have hExt02 := PoolState.Extends.trans hExtL hExtL2
                    fbranch hacc20 hacc2Ne
                    · fsteps_straight
                      exact (hQ 0#64 st2 psWs m2 (Or.inl rfl) hwf2 hExt02 hpsL).2 rfl hm2
                    · exact hOuterJ acc2 m2 ⟨st2, hwf2, hExtL2, hacc2Res.resolve_left hacc2Ne, hm2⟩
                  · fbranch ht0 htNe
                    · exact hJ 0#64 m1 ⟨st1, hwf1, PoolState.Extends.trans hExtLJ hExtJ1,
                        Or.inl rfl, hm1M⟩
                    · have htD : BigInt.Denotes st1 t
                          (M.getD (d - j.toNat) 0 * zPolyPowerSumSpec M (k.toNat - j.toNat)) :=
                        htRes.resolve_left htNe
                      refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                      refine ⟨st1, zacc,
                        M.getD (d - j.toNat) 0 * zPolyPowerSumSpec M (k.toNat - j.toNat),
                        array64 psPtr psWs ⋆ FmpzPolyAt st1 mPtr M ⋆ R,
                        hwf1, BigInt.Denotes.mono hExtJ1 hdacc, htD, fperm% hm1M, ?_⟩
                      dsimp only; intro acc2 st2 m2 hwf2 hExt12 hacc2Res hm2
                      have hm2M : (BiPool.At pool st2 ⋆ array64 psPtr psWs ⋆
                          FmpzPolyAt st2 mPtr M ⋆ R) m2 :=
                        FmpzPolyAt.mono_sep hExt12
                          (fperm% hm2 : (FmpzPolyAt st1 mPtr M ⋆ _) m2) |>
                          fun h => by fperm h
                      exact hJ acc2 m2 ⟨st2, hwf2,
                        PoolState.Extends.trans hExtLJ (PoolState.Extends.trans hExtJ1 hExt12),
                        hacc2Res.imp_right (fun h => hstepVal ▸ h), hm2M⟩
                · have hpjZ : zPolyPowerSumSpec M (k.toNat - j.toNat) = 0 :=
                    (BigInt.Denotes.eq_one_iff hdPj).mp hpj0
                  rw [hpjZ, Int.mul_zero, Int.add_zero] at hstepVal
                  exact hJ acc mJ ⟨stJ, hwfJ, hExtLJ, hstepVal ▸ hdacc, hmJ⟩
              · have hajZ : M.getD (d - j.toNat) 0 = 0 := (BigInt.Denotes.eq_one_iff hdAj).mp haj0
                rw [hajZ, Int.zero_mul, Int.add_zero] at hstepVal
                exact hJ acc mJ ⟨stJ, hwfJ, hExtLJ, hstepVal ▸ hdacc, hmJ⟩
          · -- Inner `j` loop finished (`j = jLim + 1`): add `k * a_k` if `k ≤ d`, then negate!
            have hjEq : j.toNat - 1 = min (k.toNat - 1) d := by omega
            rw [hjEq] at hzacc
            fjoin_vars (inv := fun accF mF =>
              ∃ stF : PoolState, stF.Wf ∧ stl.Extends stF ∧
                BigInt.Denotes stF accF (-(zPolyPowerSumSpec M k.toNat)) ∧
                (BiPool.At pool stF ⋆ array64 psPtr psWs ⋆ FmpzPolyAt stF mPtr M ⋆ R) mF)
            · rintro ⟨stF, hwfF, hExtLF, hdaccF, hmF⟩
              have hExtF := PoolState.Extends.trans hExtL hExtLF
              fjoin_vars (inv := fun pk mP =>
                ∃ stP : PoolState, stP.Wf ∧ stl.Extends stP ∧
                  (pk = 0#64 ∨ BigInt.Denotes stP pk (zPolyPowerSumSpec M k.toNat)) ∧
                  (BiPool.At pool stP ⋆ array64 psPtr psWs ⋆ FmpzPolyAt stP mPtr M ⋆ R) mP)
              · rintro ⟨stP, hwfP, hExtLP, hpkRes, hmP⟩
                have hExtP := PoolState.Extends.trans hExtL hExtLP
                fbranch hpk0 hpkNe
                · fsteps_straight
                  exact (hQ 0#64 stP psWs mP (Or.inl rfl) hwfP hExtP hpsL).2 rfl hmP
                · have hdpk : BigInt.Denotes stP pk (zPolyPowerSumSpec M k.toNat) :=
                    hpkRes.resolve_left hpkNe
                  obtain ⟨hokK, hmP1⟩ := array64_store_idx (v := pk)
                    (by omega : k.toNat < psWs.length)
                    (fperm% hmP : (array64 psPtr psWs ⋆ _) mP)
                  have hk1Nat : (k + 1#64).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  fsteps_straight; refine wp_st hokK ?_; fsteps_straight
                  refine hOuterBack (k + 1#64) _ (by omega)
                    ⟨stP, psWs.set k.toNat pk, psZs ++ [zPolyPowerSumSpec M k.toNat],
                     hwfP, hExtP, by simp [hpsL], by omega, by omega,
                     by rw [hk1Nat]; simp [hzL], ?_, ?_, fperm% hmP1⟩
                  · rw [hk1Nat, List.take_succ_eq_append_getElem (by simp [hpsL]; omega)]
                    rw [List.getElem_set_self]
                    have htkEq : (psWs.set k.toNat pk).take k.toNat = psWs.take k.toNat := by
                      apply List.ext_getElem (by simp [hpsL])
                      intro r hr1 hr2
                      have hrk : r < k.toNat := by simp [hpsL] at hr1; omega
                      simp only [List.getElem_take, List.getElem_set_ne (by omega : k.toNat ≠ r)]
                    rw [htkEq]
                    exact BigIntListDenotes.append (BigIntListDenotes.mono hExtLP hdenL)
                      ⟨hdpk, trivial⟩
                  · intro r hr; rw [hk1Nat] at hr
                    by_cases hrk : r < k.toNat
                    · rw [list_getD_lt (by simp [hzL]; omega), List.getElem_append_left (by omega),
                        ← list_getD_lt (by omega)]
                      exact hpsVal r hrk
                    · have hreq : r = k.toNat := by omega
                      subst hreq
                      rw [list_getD_lt (by simp [hzL]), List.getElem_append_right (by omega)]
                      simp [hzL]
              · fbranch hacc0 haccNe
                · have hz0 : zPolyPowerSumSpec M k.toNat = 0 := by
                    have := (BigInt.Denotes.eq_one_iff hdaccF).mp hacc0; omega
                  exact hJ 1#64 mF ⟨stF, hwfF, hExtLF,
                    Or.inr (by rw [hz0]; exact BigInt.Denotes.zero stF), hmF⟩
                · refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
                  refine ⟨stF, -(zPolyPowerSumSpec M k.toNat),
                    array64 psPtr psWs ⋆ FmpzPolyAt stF mPtr M ⋆ R, hwfF, hdaccF, fperm% hmF, ?_⟩
                  dsimp only; intro pk stP mP hwfP hExtFP hpkRes hmP
                  have hmPM : (BiPool.At pool stP ⋆ array64 psPtr psWs ⋆
                      FmpzPolyAt stP mPtr M ⋆ R) mP :=
                    FmpzPolyAt.mono_sep hExtFP
                      (fperm% hmP : (FmpzPolyAt stF mPtr M ⋆ _) mP) |>
                      fun h => by fperm h
                  exact hJ pk mP ⟨stP, hwfP, PoolState.Extends.trans hExtLF hExtFP,
                    hpkRes.imp_right (fun h => by simpa [Int.neg_neg] using h), hmPM⟩
            · -- `if (k <= d)` extra term `k * a_k`
              have hkEq : k.toNat = (k.toNat - 1) + 1 := by omega
              have hdef : -(zPolyPowerSumSpec M k.toNat) =
                  zacc + if k.toNat ≤ d then (k.toNat : Int) * M.getD (d - k.toNat) 0 else 0 := by
                conv => lhs; rw [hkEq, zPolyPowerSumSpec_succ]
                rw [show ∀ x : Int, x.neg = -x from fun _ => rfl, Int.neg_neg]
                simp only [← hkEq, hzacc, d]
              have hOuterJF := hJ
              fbranch hkLed hkGtd
              · rw [hdBv] at hkLed
                obtain ⟨cMF, hMF, tMF, _, hlMF, _, hdMF, hfMF⟩ := fmpzPolyAt_unpack
                  (fperm% hmJ : (FmpzPolyAt stJ mPtr M ⋆ _) mJ)
                have hldMF : loadVal mJ i64 mPtr = some cMF :=
                  loadVal_cell64 (fperm% hfMF)
                have hdkSub : ((BitVec.ofNat 64 M.length - 1) - k).toNat = d - k.toNat := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdBv]; omega), hdBv]
                have hldAk : loadVal mJ i64 (cMF + ((BitVec.ofNat 64 M.length - 1) - k) * 8#64) =
                    some (hMF[d - k.toNat]'(by omega)) := by
                  have h := array64_load_idx (by simp [hlMF]; omega :
                    ((BitVec.ofNat 64 M.length - 1) - k).toNat < (hMF ++ tMF).length)
                    (fperm% hfMF : (array64 cMF (hMF ++ tMF) ⋆ _) mJ)
                  rw [List.getElem_append_left (by omega :
                    ((BitVec.ofNat 64 M.length - 1) - k).toNat < hMF.length)] at h
                  simp only [hdkSub] at h; exact h
                have hdAk :
                    BigInt.Denotes stJ (hMF[d - k.toNat]'(by omega)) (M.getD (d - k.toNat) 0) := by
                  rw [list_getD_lt (by omega)]
                  exact BigIntListDenotes.getElem hdMF (d - k.toNat) (by omega) (by omega)
                fsteps_straight; refine wp_ld hldMF ?_; fsteps_straight
                refine wp_ld hldAk ?_; fsteps_straight
                fjoin_vars (inv := fun accF mF =>
                  ∃ stF : PoolState, stF.Wf ∧ stl.Extends stF ∧
                    BigInt.Denotes stF accF (-(zPolyPowerSumSpec M k.toNat)) ∧
                    (BiPool.At pool stF ⋆ array64 psPtr psWs ⋆ FmpzPolyAt stF mPtr M ⋆ R) mF)
                · rintro ⟨stF, hwfF, hExtLF, hdaccF, hmF⟩
                  exact hOuterJF accF mF ⟨stF, hwfF, hExtLF, hdaccF, hmF⟩
                · have hMidJF := hJ
                  fbranch hakNe hak0
                  · refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨stJ, array64 psPtr psWs ⋆ FmpzPolyAt stJ mPtr M ⋆ R, hwfJ,
                      fperm% hmJ, ?_⟩
                    dsimp only; intro kb st1 m1 hwf1 hExtJ1 hkbRes hm1
                    have hm1M : (BiPool.At pool st1 ⋆ array64 psPtr psWs ⋆
                        FmpzPolyAt st1 mPtr M ⋆ R) m1 :=
                      FmpzPolyAt.mono_sep hExtJ1
                        (fperm% hm1 : (FmpzPolyAt stJ mPtr M ⋆ _) m1) |>
                        fun h => by fperm h
                    have hkToInt : k.toInt = (k.toNat : Int) := by
                      rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * k.toNat < 2 ^ 64 by omega]
                    fjoin_vars (inv := fun t m2 =>
                      ∃ st2 : PoolState, st2.Wf ∧ stJ.Extends st2 ∧
                        (t = 0#64 ∨ BigInt.Denotes st2 t
                          ((k.toNat : Int) * M.getD (d - k.toNat) 0)) ∧
                        (BiPool.At pool st2 ⋆ array64 psPtr psWs ⋆ FmpzPolyAt st2 mPtr M ⋆ R) m2)
                    · rintro ⟨st2, hwf2, hExtJ2, htRes, hm2⟩
                      fjoin_vars (inv := fun accF m3 =>
                        ∃ st3 : PoolState, st3.Wf ∧ stJ.Extends st3 ∧
                          (accF = 0#64 ∨ BigInt.Denotes st3 accF
                            (-(zPolyPowerSumSpec M k.toNat))) ∧
                          (BiPool.At pool st3 ⋆ array64 psPtr psWs ⋆ FmpzPolyAt st3 mPtr M ⋆ R) m3)
                      · rintro ⟨st3, hwf3, hExtJ3, haccFRes, hm3⟩
                        have hExt03 := PoolState.Extends.trans hExtJ hExtJ3
                        fbranch haccF0 haccFNe
                        · fsteps_straight
                          exact (hQ 0#64 st3 psWs m3 (Or.inl rfl) hwf3 hExt03 hpsL).2 rfl hm3
                        · exact hMidJF accF m3 ⟨st3, hwf3, PoolState.Extends.trans hExtLJ hExtJ3,
                            haccFRes.resolve_left haccFNe, hm3⟩
                      · fbranch ht0 htNe
                        · exact hJ 0#64 m2 ⟨st2, hwf2, hExtJ2, Or.inl rfl, hm2⟩
                        · have htD := htRes.resolve_left htNe
                          refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                          refine ⟨st2, zacc, (k.toNat : Int) * M.getD (d - k.toNat) 0,
                            array64 psPtr psWs ⋆ FmpzPolyAt st2 mPtr M ⋆ R,
                            hwf2, BigInt.Denotes.mono hExtJ2 hdacc, htD, fperm% hm2, ?_⟩
                          dsimp only; intro accF st3 m3 hwf3 hExt23 haccFRes hm3
                          have hm3M : (BiPool.At pool st3 ⋆ array64 psPtr psWs ⋆
                              FmpzPolyAt st3 mPtr M ⋆ R) m3 :=
                            FmpzPolyAt.mono_sep hExt23
                              (fperm% hm3 : (FmpzPolyAt st2 mPtr M ⋆ _) m3) |>
                              fun h => by fperm h
                          exact hJ accF m3 ⟨st3, hwf3, PoolState.Extends.trans hExtJ2 hExt23,
                            haccFRes.imp_right (fun h => by
                              rw [hdef]; simp only [hkLed, ↓reduceIte]; exact h), hm3M⟩
                    · fbranch hkb0 hkbNe
                      · exact hJ 0#64 m1 ⟨st1, hwf1, hExtJ1, Or.inl rfl, hm1M⟩
                      · have hkbD : BigInt.Denotes st1 kb (k.toNat : Int) := by
                          have h := hkbRes.resolve_left hkbNe; rwa [hkToInt] at h
                        refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                        refine ⟨st1, (k.toNat : Int), M.getD (d - k.toNat) 0,
                          array64 psPtr psWs ⋆ FmpzPolyAt st1 mPtr M ⋆ R,
                          hwf1, hkbD, BigInt.Denotes.mono hExtJ1 hdAk, fperm% hm1M, ?_⟩
                        dsimp only; intro t st2 m2 hwf2 hExt12 htRes hm2
                        have hm2M : (BiPool.At pool st2 ⋆ array64 psPtr psWs ⋆
                            FmpzPolyAt st2 mPtr M ⋆ R) m2 :=
                          FmpzPolyAt.mono_sep hExt12
                            (fperm% hm2 : (FmpzPolyAt st1 mPtr M ⋆ _) m2) |>
                            fun h => by fperm h
                        exact hJ t m2 ⟨st2, hwf2, PoolState.Extends.trans hExtJ1 hExt12,
                          htRes, hm2M⟩
                  · have hakZ : M.getD (d - k.toNat) 0 = 0 :=
                      (BigInt.Denotes.eq_one_iff hdAk).mp hak0
                    exact hMidJF acc mJ ⟨stJ, hwfJ, hExtLJ,
                      by rw [hdef]; simp only [hkLed, ↓reduceIte]
                         rw [hakZ, Int.mul_zero, Int.add_zero]; exact hdacc, hmJ⟩
              · rw [hdBv] at hkGtd
                exact hOuterJF acc mJ ⟨stJ, hwfJ, hExtLJ,
                  by rw [hdef]; simp [show ¬ k.toNat ≤ d by omega]; exact hdacc, hmJ⟩
        · fsteps_straight
          exact hJ 1#64 1#64 ml ⟨stl, 0, hwfL, PoolState.Extends.refl stl, by decide,
            by change 1 ≤ jLim.toNat + 1; omega, BigInt.Denotes.zero stl, rfl, hml⟩
      · fbranch hkLed hkGtd
        · rw [hdBv] at hkLed
          have hkm1 : (k - 1#64).toNat = k.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)]; rfl
          fsteps_straight; exact hJ (k - 1#64) ml
            ⟨rfl, by rw [hkm1]; exact (Nat.min_eq_left (by omega)).symm⟩
        · rw [hdBv] at hkGtd
          exact hJ (BitVec.ofNat 64 M.length - 1) ml
            ⟨rfl, by rw [hdBv]; exact (Nat.min_eq_right (by omega)).symm⟩
    · have hkEq : k.toNat = maxK.toNat + 1 := by omega
      rw [hkEq] at hzL hdenL hpsVal
      fsteps_straight
      exact (hQ 1#64 stl psWs ml (Or.inr rfl) hwfL hExtL hpsL).1 rfl hM2 psZs hzL hdenL
        (fun r hr => hpsVal r (by omega)) hml
  · fsteps_straight
    refine hJ 1#64 _ ⟨st0, psWs0.set 0 p0, [(d : Int)], hwf0, hExt0, by simp, by decide,
      by change 1 ≤ maxK.toNat + 1; omega, rfl, ?_, fun r hr => by
        have hr0 : r = 0 := by change r < 1 at hr; omega
        subst hr0; simp [zPolyPowerSumSpec_zero, d],
        by rw [show BitVec.ofNat 64 (8 * 0) = 0 * 8 by decide] at hm1; fperm hm1⟩
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl,
      List.take_succ_eq_append_getElem (by simp; omega),
      List.take_zero, List.nil_append, List.getElem_set_self]
    exact ⟨hp0D, trivial⟩

/-- `fmpz_poly_power_sums_to_poly(pool, out, ps, deg) -> {0, 1}`: exact inverse Newton–Girard. -/
theorem fmpz_poly_power_sums_to_poly_wp (Γ : Env)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hDivOom : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, fmpzPolyPowerSumsToPolySpec xs m Q X →
      Func.wp Γ fmpz_poly_power_sums_to_poly.body xs m Q X := by
  rintro ⟨pool, outPtr, psPtr, deg, ⟨⟩⟩ m Q X
    ⟨st, psHs, psZs, cap, R, hwf, hdeg1, hpsLen, hps58, hpsZL, hpsDen, hm, hQ⟩
  obtain ⟨cPtr, n0, ws0, hn0le, hwsL, hcap58, hflat⟩ := fmpzPolySlotCap_unpack
    (fperm% hm : (FmpzPolySlotCap outPtr cap ⋆ _) m)
  let len0 : BitVec 64 := BitVec.ofNat 64 n0
  have hldAlloc : loadVal m i64 (outPtr + 16#64) = some (BitVec.ofNat 64 cap) :=
    loadVal_cell64 (fperm% hflat)
  have hldPtr : loadVal m i64 outPtr = some cPtr := loadVal_cell64 (fperm% hflat)
  have hcapNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_power_sums_to_poly, fmpz_poly_power_sums_to_poly_body]
  fsteps_straight; refine wp_ld hldAlloc ?_; fsteps_straight
  fbranch hleDeg hgtDeg
  · fsteps_straight; exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  rw [hcapNat] at hgtDeg
  obtain ⟨hokD, hm1⟩ := array64_store_idx (v := 3#64) (by omega : deg.toNat < ws0.length)
    (fperm% hflat : (array64 cPtr ws0 ⋆ _) m)
  fsteps_straight; refine wp_ld hldPtr ?_; fsteps_straight; refine wp_st_imm hokD ?_
  fsteps_straight
  fwhile_vars (μ := fun k => deg.toNat + 1 - k.toNat)
    (inv := fun k ml =>
      ∃ (stl : PoolState) (ws : List (BitVec 64)) (tailZs : List Int),
        stl.Wf ∧ st.Extends stl ∧ ws.length = cap ∧
        1 ≤ k.toNat ∧ k.toNat ≤ deg.toNat + 1 ∧ tailZs.length = k.toNat ∧
        BigIntListDenotes stl ((ws.drop (deg.toNat + 1 - k.toNat)).take k.toNat) tailZs ∧
        tailZs.getD (k.toNat - 1) 0 = 1 ∧
        (∀ r, 1 ≤ r → r < k.toNat →
          let acc := psZs.getD r 0 + zPolyIntSumSpec (fun j =>
            tailZs.getD (k.toNat - 1 - (j + 1)) 0 * psZs.getD (r - (j + 1)) 0) (r - 1)
          tailZs.getD (k.toNat - 1 - r) 0 = (-acc).ediv (r : Int)) ∧
        (BiPool.At pool stl ⋆ cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
         cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
         array64 psPtr psHs ⋆ R) ml)
  · rintro ⟨stl, ws, tailZs, hwfL, hExtL, hwsLen, hk1, hkLe, htzL, htzDen, hlead1, hrecPrev, hml⟩
    have hOuterBack := hBack
    fbranch hkLed hkGtd
    · have hkN : k.toNat ≤ deg.toNat := hkLed
      have hldPsk : loadVal ml i64 (psPtr + k * 8#64) = some (psHs[k.toNat]'(by omega)) :=
        array64_load_idx (by omega) (fperm% hml : (array64 psPtr psHs ⋆ _) ml)
      have hdPsk : BigInt.Denotes stl (psHs[k.toNat]'(by omega)) (psZs.getD k.toNat 0) := by
        have h1 := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hpsDen) k.toNat
          (by simp; omega) (by omega)
        rw [List.getElem_take] at h1
        rw [list_getD_lt (by omega : k.toNat < psZs.length)]; exact h1
      fsteps_straight; refine wp_ld hldPsk ?_; fsteps_straight
      -- Inner sum loop `j = 1 .. k - 1`
      fwhile_vars (μ := fun _ j => k.toNat - j.toNat)
        (inv := fun acc j mJ =>
          ∃ (stJ : PoolState) (zacc : Int),
            stJ.Wf ∧ stl.Extends stJ ∧ 1 ≤ j.toNat ∧ j.toNat ≤ k.toNat ∧
            BigInt.Denotes stJ acc zacc ∧
            zacc = psZs.getD k.toNat 0 + zPolyIntSumSpec (fun r =>
              tailZs.getD (k.toNat - 1 - (r + 1)) 0 * psZs.getD (k.toNat - (r + 1)) 0)
              (j.toNat - 1) ∧
            (BiPool.At pool stJ ⋆ cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
             cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
             array64 psPtr psHs ⋆ R) mJ)
      · rintro ⟨stJ, zacc, hwfJ, hExtLJ, hj1, hjLe, hdacc, hzacc, hmJ⟩
        have hExt0J := PoolState.Extends.trans hExtL hExtLJ
        fbranch hjLt hjGe
        · have hjN : j.toNat < k.toNat := hjLt
          have hdjSub : (deg - j).toNat = deg.toNat - j.toNat :=
            BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
          have hkjSub : (k - j).toNat = k.toNat - j.toNat :=
            BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
          have hldPtrJ : loadVal mJ i64 outPtr = some cPtr :=
            loadVal_cell64 (fperm% hmJ)
          have hldCj : loadVal mJ i64 (cPtr + (deg - j) * 8#64) =
              some (ws[deg.toNat - j.toNat]'(by omega)) := by
            have h := array64_load_idx (by omega : (deg - j).toNat < ws.length)
              (fperm% hmJ : (array64 cPtr ws ⋆ _) mJ)
            simpa [hdjSub] using h
          have hldPj : loadVal mJ i64 (psPtr + (k - j) * 8#64) =
              some (psHs[k.toNat - j.toNat]'(by omega)) := by
            have h := array64_load_idx (by omega : (k - j).toNat < psHs.length)
              (fperm% hmJ : (array64 psPtr psHs ⋆ _) mJ)
            simpa [hkjSub] using h
          have hdCj : BigInt.Denotes stJ (ws[deg.toNat - j.toNat]'(by omega))
              (tailZs.getD (k.toNat - 1 - j.toNat) 0) := by
            have h1 := BigIntListDenotes.getElem (BigIntListDenotes.mono hExtLJ htzDen)
              (k.toNat - 1 - j.toNat) (by simp [hwsLen]; omega) (by omega)
            rw [List.getElem_take, List.getElem_drop] at h1
            rw [list_getD_lt (by omega)]
            have hidxEq : deg.toNat + 1 - k.toNat + (k.toNat - 1 - j.toNat) =
                deg.toNat - j.toNat := by omega
            simp only [hidxEq] at h1; exact h1
          have hdPj : BigInt.Denotes stJ (psHs[k.toNat - j.toNat]'(by omega))
              (psZs.getD (k.toNat - j.toNat) 0) := by
            have h1 := BigIntListDenotes.getElem (BigIntListDenotes.mono hExt0J hpsDen)
              (k.toNat - j.toNat) (by simp; omega) (by omega)
            rw [List.getElem_take] at h1
            rw [list_getD_lt (by omega : k.toNat - j.toNat < psZs.length)]; exact h1
          have hj1Nat : (j + 1#64).toNat = j.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hstepVal : zacc + tailZs.getD (k.toNat - 1 - j.toNat) 0 *
                psZs.getD (k.toNat - j.toNat) 0 =
              psZs.getD k.toNat 0 + zPolyIntSumSpec (fun r =>
                tailZs.getD (k.toNat - 1 - (r + 1)) 0 *
                  psZs.getD (k.toNat - (r + 1)) 0) j.toNat := by
            have hje : j.toNat = (j.toNat - 1) + 1 := by omega
            conv => rhs; rw [hje]
            simp only [zPolyIntSumSpec, hzacc, Int.add_assoc,
              show j.toNat - 1 + 1 = j.toNat by omega]
          fsteps_straight; refine wp_ld hldPtrJ ?_; fsteps_straight
          refine wp_ld hldCj ?_; fsteps_straight; refine wp_ld hldPj ?_; fsteps_straight
          fjoin_vars (inv := fun acc2 m2 =>
            ∃ st2 : PoolState, st2.Wf ∧ stl.Extends st2 ∧
              BigInt.Denotes st2 acc2 (psZs.getD k.toNat 0 + zPolyIntSumSpec (fun r =>
                tailZs.getD (k.toNat - 1 - (r + 1)) 0 * psZs.getD (k.toNat - (r + 1)) 0) j.toNat) ∧
              (BiPool.At pool st2 ⋆ cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
               cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
               array64 psPtr psHs ⋆ R) m2)
          · rintro ⟨st2, hwf2, hExtL2, hdacc2, hm2⟩
            fsteps_straight; exact hBack acc2 (j + 1#64) m2 (by omega)
              ⟨st2, _, hwf2, hExtL2, by omega, by omega, hdacc2,
               by rw [hj1Nat, Nat.add_sub_cancel], hm2⟩
          · fbranch hcjNe hcj0
            · fbranch hpjNe hpj0
              · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                refine ⟨stJ, tailZs.getD (k.toNat - 1 - j.toNat) 0,
                  psZs.getD (k.toNat - j.toNat) 0,
                  cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                  cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                  array64 psPtr psHs ⋆ R, hwfJ, hdCj, hdPj, fperm% hmJ, ?_⟩
                dsimp only; intro t st1 m1 hwf1 hExtJ1 htRes hm1
                have hOuterJ := hJ
                fjoin_vars (inv := fun acc2 m2 =>
                  ∃ st2 : PoolState, st2.Wf ∧ stl.Extends st2 ∧
                    (acc2 = 0#64 ∨ BigInt.Denotes st2 acc2
                      (psZs.getD k.toNat 0 + zPolyIntSumSpec (fun r =>
                        tailZs.getD (k.toNat - 1 - (r + 1)) 0 *
                          psZs.getD (k.toNat - (r + 1)) 0) j.toNat)) ∧
                    (BiPool.At pool st2 ⋆ cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                     cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                     array64 psPtr psHs ⋆ R) m2)
                · rintro ⟨st2, hwf2, hExtL2, hacc2Res, hm2⟩
                  have hExt02 := PoolState.Extends.trans hExtL hExtL2
                  fbranch hacc20 hacc2Ne
                  · fsteps_straight; exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl
                      (fmpzPolySlotCap_pack hn0le hwsLen hcap58
                        (fperm% hm2 : (cell64 outPtr cPtr ⋆
                          cell64 (outPtr + 8#64) len0 ⋆
                          cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆
                          array64 cPtr ws ⋆ _) m2) |> fun h =>
                        fperm% h)
                  · exact hOuterJ acc2 m2 ⟨st2, hwf2, hExtL2, hacc2Res.resolve_left hacc2Ne, hm2⟩
                · fbranch ht0 htNe
                  · exact hJ 0#64 m1 ⟨st1, hwf1, PoolState.Extends.trans hExtLJ hExtJ1,
                      Or.inl rfl, fperm% hm1⟩
                  · have htD : BigInt.Denotes st1 t
                        (tailZs.getD (k.toNat - 1 - j.toNat) 0 *
                          psZs.getD (k.toNat - j.toNat) 0) := htRes.resolve_left htNe
                    refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨st1, zacc,
                      tailZs.getD (k.toNat - 1 - j.toNat) 0 * psZs.getD (k.toNat - j.toNat) 0,
                      cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                      cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                      array64 psPtr psHs ⋆ R, hwf1, BigInt.Denotes.mono hExtJ1 hdacc, htD,
                      fperm% hm1, ?_⟩
                    dsimp only; intro acc2 st2 m2 hwf2 hExt12 hacc2Res hm2
                    exact hJ acc2 m2 ⟨st2, hwf2,
                      PoolState.Extends.trans hExtLJ (PoolState.Extends.trans hExtJ1 hExt12),
                      hacc2Res.imp_right (fun h => hstepVal ▸ h), fperm% hm2⟩
              · have hpjZ : psZs.getD (k.toNat - j.toNat) 0 = 0 :=
                  (BigInt.Denotes.eq_one_iff hdPj).mp hpj0
                rw [hpjZ, Int.mul_zero, Int.add_zero] at hstepVal
                exact hJ acc mJ ⟨stJ, hwfJ, hExtLJ, hstepVal ▸ hdacc, hmJ⟩
            · have hcjZ : tailZs.getD (k.toNat - 1 - j.toNat) 0 = 0 :=
                (BigInt.Denotes.eq_one_iff hdCj).mp hcj0
              rw [hcjZ, Int.zero_mul, Int.add_zero] at hstepVal
              exact hJ acc mJ ⟨stJ, hwfJ, hExtLJ, hstepVal ▸ hdacc, hmJ⟩
        · -- Inner `j` loop finished (`j = k`): compute `ck = (-zacc).ediv k` and store!
          have hjEq : j.toNat - 1 = k.toNat - 1 := by omega
          rw [hjEq] at hzacc
          let ckVal : Int := (-zacc).ediv (k.toNat : Int)
          have hdkSub : (deg - k).toNat = deg.toNat - k.toNat :=
            BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
          have hk1Nat : (k + 1#64).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine wp_join_state0 (α := Unit) (Inv := fun _ mK =>
            ∃ (stK : PoolState) (ckH : BitVec 64),
              stK.Wf ∧ stl.Extends stK ∧ BigInt.Denotes stK ckH ckVal ∧
              (BiPool.At pool stK ⋆ cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
               cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆
               array64 cPtr (ws.set (deg.toNat - k.toNat) ckH) ⋆
               array64 psPtr psHs ⋆ R) mK) ?_ ?_
          · rintro _ _ mK ⟨stK, ckH, hwfK, hExtLK, hdck, hmK⟩
            dsimp only [Blocks.get_here]
            have hExt0K := PoolState.Extends.trans hExtL hExtLK
            fsteps_straight
            refine hOuterBack (k + 1#64) mK (by omega)
              ⟨stK, ws.set (deg.toNat - k.toNat) ckH, ckVal :: tailZs,
               hwfK, hExt0K, by simp [hwsLen], by omega, by omega, by rw [hk1Nat]; simp [htzL],
               ?_, ?_, ?_, hmK⟩
            · rw [hk1Nat, show deg.toNat + 1 - (k.toNat + 1) = deg.toNat - k.toNat by omega]
              have hdropCons :
                  (((ws.set (deg.toNat - k.toNat) ckH).drop (deg.toNat - k.toNat)).take
                    (k.toNat + 1)) =
                  ckH :: ((ws.drop (deg.toNat + 1 - k.toNat)).take k.toNat) := by
                rw [List.drop_eq_getElem_cons (by simp [hwsLen]; omega), List.take_succ_cons,
                  List.getElem_set_self]
                congr 1
                apply List.ext_getElem (by simp [hwsLen]; omega)
                intro r hr1 hr2
                simp only [List.getElem_take, List.getElem_drop,
                  show deg.toNat - k.toNat + 1 + r = deg.toNat + 1 - k.toNat + r by omega]
                rw [List.getElem_set_ne (by omega)]
              rw [hdropCons]
              exact ⟨hdck, BigIntListDenotes.mono hExtLK htzDen⟩
            · rw [hk1Nat, show k.toNat + 1 - 1 = (k.toNat - 1) + 1 by omega, List.getD_cons_succ]
              exact hlead1
            · intro r hr1 hrLt; rw [hk1Nat] at hrLt ⊢
              by_cases hrk : r < k.toNat
              · have hget_tail : ∀ idx, idx ≤ k.toNat - 1 →
                    (ckVal :: tailZs).getD (k.toNat + 1 - 1 - idx) 0 =
                      tailZs.getD (k.toNat - 1 - idx) 0 := fun idx hidx => by
                  rw [show k.toNat + 1 - 1 - idx = (k.toNat - 1 - idx) + 1 by omega,
                    List.getD_cons_succ]
                rw [hget_tail r (by omega)]
                have hsumC : zPolyIntSumSpec (fun j' =>
                    (ckVal :: tailZs).getD (k.toNat + 1 - 1 - (j' + 1)) 0 *
                      psZs.getD (r - (j' + 1)) 0) (r - 1) =
                    zPolyIntSumSpec (fun j' =>
                      tailZs.getD (k.toNat - 1 - (j' + 1)) 0 *
                        psZs.getD (r - (j' + 1)) 0) (r - 1) := by
                  have hcon : ∀ (f g : Nat → Int) (n : Nat),
                      (∀ t, t < n → f t = g t) → zPolyIntSumSpec f n = zPolyIntSumSpec g n := by
                    intro f g n h; induction n with
                    | zero => rfl
                    | succ u ihu =>
                      simp only [zPolyIntSumSpec, ihu (fun t ht => h t (by omega)), h u (by omega)]
                  exact hcon _ _ _ fun t ht => by rw [hget_tail (t + 1) (by omega)]
                rw [hsumC]; exact hrecPrev r hr1 hrk
              · have hrEq : r = k.toNat := by omega
                subst hrEq
                rw [show k.toNat + 1 - 1 - k.toNat = 0 by omega, List.getD_cons_zero]
                have hsumC : zPolyIntSumSpec (fun j' =>
                    (ckVal :: tailZs).getD (k.toNat + 1 - 1 - (j' + 1)) 0 *
                      psZs.getD (k.toNat - (j' + 1)) 0) (k.toNat - 1) =
                    zPolyIntSumSpec (fun j' =>
                      tailZs.getD (k.toNat - 1 - (j' + 1)) 0 *
                        psZs.getD (k.toNat - (j' + 1)) 0) (k.toNat - 1) := by
                  have hcon : ∀ (f g : Nat → Int) (n : Nat),
                      (∀ t, t < n → f t = g t) → zPolyIntSumSpec f n = zPolyIntSumSpec g n := by
                    intro f g n h; induction n with
                    | zero => rfl
                    | succ u ihu =>
                      simp only [zPolyIntSumSpec, ihu (fun t ht => h t (by omega)), h u (by omega)]
                  exact hcon _ _ _ fun t ht => by
                    rw [show k.toNat + 1 - 1 - (t + 1) = (k.toNat - 1 - (t + 1)) + 1 by omega,
                      List.getD_cons_succ]
                rw [hsumC, ← hzacc]
          · intro _ hJK
            fbranch hacc0 haccNe
            · have hz0 : zacc = 0 := (BigInt.Denotes.eq_one_iff hdacc).mp hacc0
              have hck0 : ckVal = 0 := by dsimp only [ckVal]; rw [hz0]; exact Int.zero_ediv _
              have hldPtr0 : loadVal mJ i64 outPtr = some cPtr :=
                loadVal_cell64 (fperm% hmJ)
              obtain ⟨hokZ, hmJ1⟩ := array64_store_idx (v := 1#64)
                (by omega : (deg - k).toNat < ws.length)
                (fperm% hmJ : (array64 cPtr ws ⋆ _) mJ)
              fsteps_straight; refine wp_ld hldPtr0 ?_; fsteps_straight
              refine wp_st_imm hokZ ?_; fsteps_straight
              exact hJK () _
                ⟨stJ, 1#64, hwfJ, hExtLJ, by rw [hck0]; exact BigInt.Denotes.zero stJ,
                 by rw [hdkSub] at hmJ1; fperm hmJ1⟩
            · refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
              refine ⟨stJ, zacc, cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                array64 psPtr psHs ⋆ R, hwfJ, hdacc, fperm% hmJ, ?_⟩
              dsimp only; intro negH st1 m1 hwf1 hExtJ1 hnegRes hm1
              have hkToInt : k.toInt = (k.toNat : Int) := by
                rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * k.toNat < 2 ^ 64 by omega]
              fjoin_vars (inv := fun kbH m2 =>
                ∃ st2 : PoolState, st2.Wf ∧ stJ.Extends st2 ∧
                  (kbH = 0#64 ∨ (BigInt.Denotes st2 negH (-zacc) ∧
                    BigInt.Denotes st2 kbH (k.toNat : Int))) ∧
                  (BiPool.At pool st2 ⋆ cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                   cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                   array64 psPtr psHs ⋆ R) m2)
              · rintro ⟨st2, hwf2, hExtJ2, hkbRes, hm2⟩
                fjoin_vars (inv := fun qH m3 =>
                  ∃ st3 : PoolState, st3.Wf ∧ stJ.Extends st3 ∧
                    (qH = 0#64 ∨ BigInt.Denotes st3 qH ckVal) ∧
                    (BiPool.At pool st3 ⋆ cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                     cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                     array64 psPtr psHs ⋆ R) m3)
                · rintro ⟨st3, hwf3, hExtJ3, hqRes, hm3⟩
                  have hExt03 := PoolState.Extends.trans hExt0J hExtJ3
                  fbranch hq0 hqNe
                  · fsteps_straight; exact (hQ 0#64 st3 m3 (Or.inl rfl) hwf3 hExt03).2 rfl
                      (fmpzPolySlotCap_pack hn0le hwsLen hcap58
                        (fperm% hm3 : (cell64 outPtr cPtr ⋆
                          cell64 (outPtr + 8#64) len0 ⋆
                          cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆
                          array64 cPtr ws ⋆ _) m3) |> fun h =>
                        fperm% h)
                  · have hqD : BigInt.Denotes st3 qH ckVal := hqRes.resolve_left hqNe
                    have hldPtr3 : loadVal m3 i64 outPtr = some cPtr :=
                      loadVal_cell64 (fperm% hm3)
                    obtain ⟨hokQ, hm4⟩ := array64_store_idx (v := qH)
                      (by omega : (deg - k).toNat < ws.length)
                      (fperm% hm3 : (array64 cPtr ws ⋆ _) m3)
                    fsteps_straight; refine wp_ld hldPtr3 ?_; fsteps_straight
                    refine wp_st hokQ ?_; fsteps_straight
                    exact hJK () _
                      ⟨st3, qH, hwf3, PoolState.Extends.trans hExtLJ hExtJ3,
                       hqD, by rw [hdkSub] at hm4; fperm hm4⟩
                · fbranch hkb0 hkbNe
                  · exact hJ 0#64 m2 ⟨st2, hwf2, hExtJ2, Or.inl rfl, hm2⟩
                  · have ⟨hnegD, hkbD⟩ := hkbRes.resolve_left hkbNe
                    refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, -zacc, (k.toNat : Int), 0#64,
                      cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                      cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                      array64 psPtr psHs ⋆ R, hwf2, hnegD, hkbD,
                      by unfold optCell64
                         simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte]
                         fperm hm2, ?_⟩
                    dsimp only; intro qH _ st3 m3 hwf3 hExt23 hqRes hm3
                    unfold optCell64 at hm3
                    simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte] at hm3
                    exact hJ qH m3 ⟨st3, hwf3, PoolState.Extends.trans hExtJ2 hExt23,
                      hqRes.imp_right (fun h => h.2.1), fperm% hm3⟩
              · fbranch hneg0 hnegNe
                · exact hJ 0#64 m1 ⟨st1, hwf1, hExtJ1, Or.inl rfl, fperm% hm1⟩
                · have hnegD := hnegRes.resolve_left hnegNe
                  refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
                  refine ⟨st1, cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) len0 ⋆
                    cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
                    array64 psPtr psHs ⋆ R, hwf1, fperm% hm1, ?_⟩
                  dsimp only; intro kbH st2 m2 hwf2 hExt12 hkbRes hm2
                  exact hJ kbH m2 ⟨st2, hwf2, PoolState.Extends.trans hExtJ1 hExt12,
                    hkbRes.imp_right (fun h =>
                      ⟨BigInt.Denotes.mono hExt12 hnegD, by rwa [hkToInt] at h⟩), fperm% hm2⟩
      · fsteps_straight; exact hJ (psHs[k.toNat]'(by omega)) 1#64 ml
          ⟨stl, psZs.getD k.toNat 0, hwfL, PoolState.Extends.refl stl, by decide, hk1,
           hdPsk, by simp [zPolyIntSumSpec], hml⟩
    · -- Outer loop finished (`k = deg + 1`): set `out->length = deg + 1` and pack `FmpzPolyAtCap`!
      have hkEq : k.toNat = deg.toNat + 1 := by omega
      rw [hkEq] at htzL htzDen hlead1 hrecPrev
      rw [Nat.sub_self, List.drop_zero] at htzDen
      rw [Nat.add_sub_cancel] at hlead1 hrecPrev
      have hdeg1Bv : deg + 1#64 = BitVec.ofNat 64 tailZs.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, htzL,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨hokLen, hmEnd⟩ := store_cell64 (deg + 1#64) (fperm% hml :
        (cell64 (outPtr + 8#64) len0 ⋆ _) ml)
      have hnormT : zPolyIsNormal tailZs := zPolyIsNormal_of_last_ne_zero (Or.inr (by
        rw [htzL, Nat.add_sub_cancel, hlead1]; decide))
      fsteps_straight; refine wp_st hokLen ?_; fsteps_straight
      refine (hQ 1#64 stl _ (Or.inr rfl) hwfL hExtL).1 rfl tailZs htzL hlead1
        (fun r hr1 hrd => hrecPrev r hr1 (by omega)) ?_
      have hpack := fmpzPolyAtCap_pack (hs := ws.take (deg.toNat + 1))
        (tail := ws.drop (deg.toNat + 1)) hnormT
        (by rw [List.length_take_of_le (by omega), htzL])
        (by rw [List.length_take_of_le (by omega), List.length_drop]; omega)
        hcap58 htzDen (by
          rw [List.take_append_drop]
          have hmEnd' : (cell64 outPtr cPtr ⋆
              cell64 (outPtr + 8#64) (BitVec.ofNat 64 tailZs.length) ⋆
              cell64 (outPtr + 16#64) (BitVec.ofNat 64 cap) ⋆ array64 cPtr ws ⋆
              (BiPool.At pool stl ⋆ array64 psPtr psHs ⋆ R))
              (storeMem ml i64 (outPtr + 8#64) (deg + 1#64)) := by
            rw [← hdeg1Bv]; fperm hmEnd
          exact hmEnd')
      fperm hpack
  · fsteps_straight
    refine hJ 1#64 _ ⟨st, ws0.set deg.toNat 3#64, [1], hwf, PoolState.Extends.refl st,
      by simp [hwsL], by decide, by change 1 ≤ deg.toNat + 1; omega, rfl, ?_, rfl,
      fun _ h1 h2 => by change _ < 1 at h2; omega, fperm% hm1⟩
    rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.add_sub_cancel,
      List.drop_eq_getElem_cons (by simp [hwsL]; omega), List.take_succ_cons, List.take_zero,
      List.getElem_set_self]
    exact ⟨BigInt.Denotes.one st, trivial⟩

#assert_std3 fmpz_poly_power_sums_naive_wp
#assert_std3 fmpz_poly_power_sums_to_poly_wp

end

end LeanQbe.T.Examples.Flint.Proofs
