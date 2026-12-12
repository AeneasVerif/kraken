/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyMath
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
# FrameCalc WP Proofs for FLINT `qqbar` Layer 6 Scaling & Radical Helpers (`55`–`59`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `55`–`59` of `Flint/Src/Qqbar.lean`:
* `qqbar_bi_strip`: exact `q`-valuation stripping (`zx = zrx * q^e`, `¬ q ∣ zrx`).
* `qqbar_poly_smart_scale`: minimal integer scale `c ≠ 0` such that `lc(P) ∣ P[d-k] * c^k`.
* `qqbar_poly_make_monic_scaled`: exact monic scaled polynomial `Out(c * z) = 0 ↔ P(z) = 0`.
* `qqbar_poly_unscale`: aliasing-safe primitive unscaling `Out(z) = 0 ↔ F(c * z) = 0`.
* `qqbar_rz_to_rad`: squarefree radical `Rad = prim(Rz / gcd(Rz, Rz'))` with zero realloc.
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
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

@[expose] public section

/-- Relaxed `qqbar_alloc_zp` contract (`cap.toNat < 2 ^ 60` instead of `2 ^ 54`) matching
`FmpzPolyRawAt`'s `P.length < 2 ^ 58` (and `2 * P.length < 2 ^ 59` in `qqbar_sqrt`).
Identical to `qqbarAllocZpSpec` once `Spec/Qqbar.lean:89` relaxes `2 ^ 54` to `2 ^ 60`. -/
def qqbarAllocZpWideSpec : Spec [i64, i64] [i64] := fun (arenaPtr, cap, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧ cap.toNat < 2 ^ 60 ∧ (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    let c := if cap.toNat = 0 then 1 else cap.toNat
    ∀ (ret : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      ((ret = 0#64 ∧ ar.Conserves ar' (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar' ⋆ R) m') ∨
       (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧
        ar' = ar.bump (24 + 8 * c) ∧
        ∃ ws : List (BitVec 64), ws.length = c ∧
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzPolyBufAt ret 0 ws) (inRange ret (24 + 8 * c)) ⋆ R) m')) →
      Q (ret, ()) m'

/-- OOM-tolerant `qqbar_bi_strip(pool, rem_slot, x, qh) -> (rx, e)` allowing `x = BI_OOM`
(in which case it immediately returns `(BI_OOM, 0)`), required by `qqbar_poly_smart_scale`. -/
def qqbarBiStripOomSpec : Spec [i64, i64, i64, i64] [i64, i64] :=
  fun (poolPtr, remPtr, xH, qH, ()) m Q _ =>
    ∃ (st : PoolState) (zq : Int) (oldRem : BitVec 64) (R : Mem 64 → Prop),
      st.Wf ∧ remPtr ≠ 0#64 ∧ 2 ≤ zq ∧ BigInt.Denotes st qH zq ∧
      (xH = biOom ∨ ∃ zx : Int, 1 ≤ zx ∧ BigInt.Denotes st xH zx) ∧
      (BiPool.At poolPtr st ⋆ cell64 remPtr oldRem ⋆ R) m ∧
      ∀ (rxH eBv newRem : BitVec 64) (st' : PoolState) (m' : Mem 64),
        st'.Wf → st.Extends st' →
        (rxH = biOom ∨
          ∃ zx zrx : Int, 1 ≤ zx ∧ BigInt.Denotes st xH zx ∧
            1 ≤ zrx ∧ BigInt.Denotes st' rxH zrx ∧
            zx = zrx * polyIntPow zq eBv.toNat ∧ ¬ (zq ∣ zrx)) →
        (BiPool.At poolPtr st' ⋆ cell64 remPtr newRem ⋆ R) m' → Q (rxH, eBv, ()) m'

end

public section

theorem q_allocZp_to_opt {arenaPtr ret : BitVec 64} {c : Nat} {ar ar' : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hres : (ret = 0#64 ∧ ar.Conserves ar' (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar' ⋆ R) m) ∨
      (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧
        ar' = ar.bump (24 + 8 * c) ∧
        ∃ ws : List (BitVec 64), ws.length = c ∧
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzPolyBufAt ret 0 ws) (inRange ret (24 + 8 * c)) ⋆ R) m)) :
    ∃ (d : BitVec 64 → Prop) (P : Mem 64 → Prop),
      ar.Conserves ar' (fun _ => False) d ∧
      (ret ≠ 0#64 → ∃ ws : List (BitVec 64), ws.length = c ∧
        P = WithDom (FmpzPolyBufAt ret 0 ws) d) ∧
      (∀ m', P m' → MemDom d m') ∧
      (FlintArenaAt arenaPtr ar' ⋆ P ⋆ R) m := by
  rcases hres with ⟨rfl, hCons, hm⟩ | ⟨hEq, hNe, harEq, ws, hws, hm⟩
  · refine ⟨fun _ => False, MemDom (fun _ => False), hCons, fun h => absurd rfl h,
      fun _ h => h, ?_⟩
    rw [memDom_empty]; framecalc using hm
  · have hCons : ar.Conserves ar' (fun _ => False) (inRange ret (24 + 8 * c)) := by
      intro k
      simp only [harEq, ArenaState.bump, ArenaState.Delta, false_or,
        Nat.add_sub_cancel_left, hEq]
      grind
    exact ⟨inRange ret (24 + 8 * c),
      WithDom (FmpzPolyBufAt ret 0 ws) (inRange ret (24 + 8 * c)),
      hCons, fun _ => ⟨ws, hws, rfl⟩, fun _ h => h.2, by framecalc using hm⟩

/-! ## 0. Pure Number-Theory & Separation-Logic Helpers -/

private theorem q_list_getD_eq_getElem {α : Type _} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem q_pow2_le_polyIntPow {zq : Int} (hzq : 2 ≤ zq) (e : Nat) :
    2 ^ e ≤ (polyIntPow zq e).natAbs := by
  induction e with
  | zero => simp [polyIntPow]
  | succ k ih =>
    simp only [polyIntPow, Int.natAbs_mul, Nat.pow_succ]
    have hq2 : 2 ≤ zq.natAbs := by omega
    calc 2 ^ k * 2 ≤ (polyIntPow zq k).natAbs * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (polyIntPow zq k).natAbs * zq.natAbs := Nat.mul_le_mul_left _ hq2
      _ = zq.natAbs * (polyIntPow zq k).natAbs := Nat.mul_comm _ _

private theorem q_exp_lt_2_34 {st : PoolState} {h : BitVec 64} {zx zcur zq : Int} {e : Nat}
    (hd : BigInt.Denotes st h zx) (hzcur : 1 ≤ zcur) (hzq : 2 ≤ zq)
    (heq : zx = zcur * polyIntPow zq e) : e < 2 ^ 34 := by
  have hle1 : 2 ^ e ≤ (polyIntPow zq e).natAbs := q_pow2_le_polyIntPow hzq e
  have hle2 : (polyIntPow zq e).natAbs ≤ zx.natAbs := by
    rw [heq, Int.natAbs_mul]
    have h1 : 1 ≤ zcur.natAbs := by omega
    calc (polyIntPow zq e).natAbs = 1 * (polyIntPow zq e).natAbs := (Nat.one_mul _).symm
      _ ≤ zcur.natAbs * (polyIntPow zq e).natAbs := Nat.mul_le_mul_right _ h1
  have hzxPos : 0 < zx.natAbs := Nat.lt_of_lt_of_le (Nat.two_pow_pos e) (Nat.le_trans hle1 hle2)
  have hleLog : e ≤ zx.natAbs.log2 := (Nat.le_log2 (by omega)).mpr (Nat.le_trans hle1 hle2)
  have hmax : biLimbs zx < biMaxLimbs := BigInt.Denotes.biLimbs_lt_max hd
  unfold biLimbs biMaxLimbs LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.limbLenNat at hmax
  simp only [show zx.natAbs ≠ 0 by omega, ↓reduceIte] at hmax
  omega

private theorem q_int_dvd_iff_emod_zero {a b : Int} : b ∣ a ↔ a.emod b = 0 := by
  refine ⟨fun ⟨k, hk⟩ => hk ▸ Int.mul_emod_right b k, fun h => ⟨a.ediv b, ?_⟩⟩
  have hdiv : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b; omega

private theorem q_int_pos_ediv_of_dvd {a b : Int} (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hdvd : a.emod b = 0) : 1 ≤ a.ediv b ∧ a = (a.ediv b) * b := by
  have hdiv : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  rw [hdvd, Int.add_zero] at hdiv
  have hmul : a = (a.ediv b) * b := by rw [Int.mul_comm]; exact hdiv.symm
  refine ⟨?_, hmul⟩
  by_cases hle : 1 ≤ a.ediv b
  · exact hle
  · exfalso
    have hle0 := Int.mul_nonpos_of_nonpos_of_nonneg (a := a.ediv b) (b := b) (by omega) (by omega)
    omega

private theorem q_polyIntPow_succ_right (a : Int) (n : Nat) :
    polyIntPow a (n + 1) = polyIntPow a n * a := by
  rw [polyIntPow_eq_pow, polyIntPow_eq_pow, Int.pow_succ]

private theorem q_polyIntPow_pos {a : Int} (ha : 1 ≤ a) (n : Nat) : 1 ≤ polyIntPow a n := by
  induction n with
  | zero => simp [polyIntPow]
  | succ k ih =>
    rw [polyIntPow]; simpa using Int.mul_le_mul ha ih (by decide) (by omega)

private theorem q_polyIntPow_ne_zero {a : Int} (ha : a ≠ 0) (n : Nat) : polyIntPow a n ≠ 0 := by
  induction n with
  | zero => simp [polyIntPow]
  | succ k ih => rw [polyIntPow]; exact Int.mul_ne_zero ha ih

private theorem q_int_dvd_iff_natAbs_dvd {a b : Int} : a ∣ b ↔ a.natAbs ∣ b.natAbs :=
  Int.natAbs_dvd_natAbs.symm

private theorem q_prime_of_no_small_dvd {q : Nat} {rem : Int}
    (hq : 2 ≤ q) (hno : ∀ m : Nat, 2 ≤ m → m < q → ¬ ((m : Int) ∣ rem))
    (hdvd : (q : Int) ∣ rem) : ∀ d : Nat, d ∣ q → d = 1 ∨ d = q := by
  intro d hdg
  have hle : d ≤ q := Nat.le_of_dvd (by omega) hdg
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdg (by omega)
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdq : d = q
    · exact Or.inr hdq
    · exact absurd (Int.dvd_trans (Int.ofNat_dvd.mpr hdg) hdvd) (hno d (by omega) (by omega))

private theorem q_coprime_of_prime_not_dvd {q : Nat} {a : Int}
    (hprime : ∀ d : Nat, d ∣ q → d = 1 ∨ d = q) (hndvd : ¬ ((q : Int) ∣ a)) :
    Nat.Coprime q a.natAbs := by
  unfold Nat.Coprime
  rcases hprime _ (Nat.gcd_dvd_left q a.natAbs) with h1 | hq
  · exact h1
  · exfalso; exact hndvd (Int.natAbs_dvd_natAbs.mp
      (by simpa using hq ▸ Nat.gcd_dvd_right q a.natAbs))

private theorem q_ceil_div_mul_ge {e k maxE : Nat} (hk1 : 1 ≤ k)
    (hmaxGe : (e + k - 1) / k ≤ maxE) : e ≤ k * maxE := by
  have hdiv : (e + k - 1) / k * k + (e + k - 1) % k = e + k - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (e + k - 1) k
  have hmod := Nat.mod_lt (e + k - 1) (by omega : 0 < k)
  have hmul := Nat.mul_le_mul_right k hmaxGe
  have hcomm := Nat.mul_comm k maxE; omega

private theorem q_smart_scale_strip_step {rem rem2 c dk dk2 : Int} {q ve e maxE k m : Nat}
    (hk1 : 1 ≤ k)
    (hprime : ∀ d : Nat, d ∣ q → d = 1 ∨ d = q)
    (hremEq : rem = rem2 * polyIntPow (q : Int) ve)
    (hdkEq : dk = dk2 * polyIntPow (q : Int) e)
    (hndvdDk2 : ¬ ((q : Int) ∣ dk2))
    (hmaxGe : (e + k - 1) / k ≤ maxE)
    (hinv : dk ∣ rem ^ m * c ^ k) :
    dk ∣ rem2 ^ m * (c * polyIntPow (q : Int) maxE) ^ k := by
  have heLe : e ≤ k * maxE := q_ceil_div_mul_ge hk1 hmaxGe
  have hdk2Dvd : dk2 ∣ rem2 ^ m * c ^ k := by
    have h1 : dk2 ∣ rem ^ m * c ^ k := Int.dvd_trans ⟨polyIntPow (q : Int) e, hdkEq⟩ hinv
    rw [hremEq, polyIntPow_eq_pow, Int.mul_pow, ← Int.pow_mul, Int.mul_comm (rem2 ^ m),
      Int.mul_assoc] at h1
    rw [q_int_dvd_iff_natAbs_dvd] at h1 ⊢
    rw [Int.natAbs_mul] at h1
    have hcop : Nat.Coprime dk2.natAbs (((q : Int) ^ (ve * m)).natAbs) := by
      have h1' := (q_coprime_of_prime_not_dvd hprime hndvdDk2).symm
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact h1'.pow_right (ve * m)
    exact hcop.dvd_of_dvd_mul_left h1
  have hqeDvd : polyIntPow (q : Int) e ∣ (polyIntPow (q : Int) maxE) ^ k := by
    rw [polyIntPow_eq_pow, polyIntPow_eq_pow, ← Int.pow_mul]
    refine ⟨(q : Int) ^ (maxE * k - e), ?_⟩
    rw [← Int.pow_add, show e + (maxE * k - e) = maxE * k by
      rw [Nat.mul_comm]; omega]
  rw [hdkEq, Int.mul_pow, ← Int.mul_assoc, Int.mul_comm (rem2 ^ m * c ^ k)]
  rw [Int.mul_comm (polyIntPow (q : Int) maxE ^ k)]
  exact Int.mul_dvd_mul hdk2Dvd hqeDvd

private theorem q_smart_scale_no_small_step {q : Nat} {rem rem2 : Int} {ve : Nat}
    (hq : q = 2 ∨ (3 ≤ q ∧ q % 2 = 1))
    (hno : ∀ m : Nat, 2 ≤ m → m < q → ¬ ((m : Int) ∣ rem))
    (hremEq : rem = rem2 * polyIntPow (q : Int) ve)
    (hndvdQ : ¬ ((q : Int) ∣ rem2)) :
    let qNext := if q = 2 then 3 else q + 2
    ∀ m : Nat, 2 ≤ m → m < qNext → ¬ ((m : Int) ∣ rem2) := by
  dsimp only
  intro m hm2 hmLt hdvd2
  have hdvdR : (m : Int) ∣ rem := Int.dvd_trans hdvd2 ⟨polyIntPow (q : Int) ve, hremEq⟩
  rcases hq with rfl | ⟨hq3, hqOdd⟩
  · simp only [↓reduceIte] at hmLt
    have hmEq : m = 2 := by omega
    subst hmEq; exact hndvdQ hdvd2
  · have hqNe2 : q ≠ 2 := by omega
    simp only [hqNe2, ↓reduceIte] at hmLt
    by_cases hlt : m < q
    · exact hno m hm2 hlt hdvdR
    · by_cases heq : m = q
      · subst heq; exact hndvdQ hdvd2
      · have hmEq : m = q + 1 := by omega
        subst hmEq
        have h2dvdM : (2 : Int) ∣ ((q + 1 : Nat) : Int) := by
          refine ⟨((q + 1) / 2 : Nat), ?_⟩; omega
        exact hno 2 (by decide) (by omega) (Int.dvd_trans h2dvdM hdvdR)

private theorem q_smart_scale_lc_dvd_of_dk_dvd {lc ak c : Int} {k : Nat} :
    let g : Int := (Nat.gcd lc.natAbs ak.natAbs : Int)
    let dk : Int := lc.ediv g
    dk ∣ c ^ k → lc ∣ ak * polyIntPow c k := by
  dsimp only
  intro hdk
  let gN : Nat := Nat.gcd lc.natAbs ak.natAbs
  have hgDvdLc : (gN : Int) ∣ lc :=
    Int.natAbs_dvd_natAbs.mp (by simpa [gN] using Nat.gcd_dvd_left lc.natAbs ak.natAbs)
  have hgDvdAk : (gN : Int) ∣ ak :=
    Int.natAbs_dvd_natAbs.mp (by simpa [gN] using Nat.gcd_dvd_right lc.natAbs ak.natAbs)
  have hlcEq : lc = (gN : Int) * lc.ediv (gN : Int) := by
    have hrem : lc.emod (gN : Int) = 0 := q_int_dvd_iff_emod_zero.mp hgDvdLc
    have hdiv : (gN : Int) * lc.ediv (gN : Int) + lc.emod (gN : Int) = lc :=
      Int.mul_ediv_add_emod lc (gN : Int)
    omega
  rw [hlcEq, polyIntPow_eq_pow]
  exact Int.mul_dvd_mul hgDvdAk hdk

private theorem q_smart_scale_loop2_step {dk c : Int} {k : Nat}
    (hk1 : 1 ≤ k) (hdk : dk ≠ 0) (hc : c ≠ 0) :
    let gc : Int := (Nat.gcd (polyIntPow c k).natAbs dk.natAbs : Int)
    let need : Int := dk.ediv gc
    let c' : Int := if need = 1 then c else c * need
    c' ≠ 0 ∧ c ∣ c' ∧ dk ∣ c' ^ k := by
  dsimp only
  let gcN : Nat := Nat.gcd (polyIntPow c k).natAbs dk.natAbs
  have hgcDvdDk : (gcN : Int) ∣ dk :=
    Int.natAbs_dvd_natAbs.mp (by simpa [gcN] using Nat.gcd_dvd_right _ dk.natAbs)
  have hgcDvdCk : (gcN : Int) ∣ c ^ k := by
    rw [← polyIntPow_eq_pow]
    exact Int.natAbs_dvd_natAbs.mp (by simpa [gcN] using Nat.gcd_dvd_left _ dk.natAbs)
  have hdkEq : dk = (gcN : Int) * dk.ediv (gcN : Int) := by
    have hrem : dk.emod (gcN : Int) = 0 := q_int_dvd_iff_emod_zero.mp hgcDvdDk
    have hdiv : (gcN : Int) * dk.ediv (gcN : Int) + dk.emod (gcN : Int) = dk :=
      Int.mul_ediv_add_emod dk (gcN : Int)
    omega
  have hneedNe : dk.ediv (gcN : Int) ≠ 0 := fun h0 => by
    rw [h0, Int.mul_zero] at hdkEq; exact hdk hdkEq
  by_cases hn1 : dk.ediv (gcN : Int) = 1
  · change (if dk.ediv (gcN : Int) = 1 then c else c * dk.ediv (gcN : Int)) ≠ 0 ∧
      (c ∣ if dk.ediv (gcN : Int) = 1 then c else c * dk.ediv (gcN : Int)) ∧
      dk ∣ (if dk.ediv (gcN : Int) = 1 then c else c * dk.ediv (gcN : Int)) ^ k
    simp only [hn1, ↓reduceIte]
    rw [hn1, Int.mul_one] at hdkEq
    exact ⟨hc, Int.dvd_refl c, hdkEq ▸ hgcDvdCk⟩
  · change (if dk.ediv (gcN : Int) = 1 then c else c * dk.ediv (gcN : Int)) ≠ 0 ∧
      (c ∣ if dk.ediv (gcN : Int) = 1 then c else c * dk.ediv (gcN : Int)) ∧
      dk ∣ (if dk.ediv (gcN : Int) = 1 then c else c * dk.ediv (gcN : Int)) ^ k
    simp only [hn1, ↓reduceIte]
    refine ⟨Int.mul_ne_zero hc hneedNe, ⟨dk.ediv (gcN : Int), rfl⟩, ?_⟩
    rw [Int.mul_pow]
    have hnd : dk.ediv (gcN : Int) ∣ (dk.ediv (gcN : Int)) ^ k := by
      cases k with
      | zero => omega
      | succ j => rw [Int.pow_succ]; exact ⟨(dk.ediv (gcN : Int)) ^ j, by rw [Int.mul_comm]⟩
    have hm := Int.mul_dvd_mul hgcDvdCk hnd
    rw [← hdkEq] at hm
    exact hm

private theorem q_bv64_mul8 (n : Nat) : BitVec.ofNat 64 n * 8#64 = BitVec.ofNat 64 (8 * n) := by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]

private theorem q_bv64_var_mul8 (x : BitVec 64) :
    x * (8 : BitVec 64) = BitVec.ofNat 64 (8 * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      show (8 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm])

private theorem q_creal_ofRat_ne_zero {q : Rat} (hq : q ≠ 0) : CReal.ofRat q ≠ 0 := by
  intro h0
  by_cases hlt : q < 0
  · have h1 := (CReal.ofRat_lt_iff q 0).mpr hlt; rw [h0] at h1; exact h1.2 rfl
  · by_cases hgt : 0 < q
    · have h1 := (CReal.ofRat_lt_iff 0 q).mpr hgt; rw [h0] at h1; exact h1.2 rfl
    · exact hq (by grind)

private theorem q_flintPolyCtxPtrs_load_pool {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) : loadVal m i64 ctx = some pool := by
  unfold FlintPolyCtxPtrs at hm; exact loadVal_cell64 (by framecalc using hm)

private theorem q_flintPolyCtxPtrs_load_arena {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    loadVal m i64 (ctx + 8#64) = some arena := by
  unfold FlintPolyCtxPtrs at hm; exact loadVal_cell64 (by framecalc using hm)

private theorem q_flintArenaAt_load_top_s {arena : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintArenaAt arena ar ⋆ R) m) :
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  unfold FlintArenaAt at hm; exact loadVal_cell64 (by framecalc using hm)

private theorem q_optCell64_nonnull {p w : BitVec 64} (hne : p ≠ 0#64) :
    optCell64 p w = cell64 p w := by unfold optCell64; simp only [hne, ↓reduceIte]

private theorem q_optCell64_null (w : BitVec 64) : optCell64 (0 : BitVec 64) w = emp := by
  unfold optCell64; simp only [show (0 : BitVec 64) = 0#64 from rfl, ↓reduceIte]

private theorem q_region8_to_cell64_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ w : BitVec 64, (cell64 p w ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨w, hw⟩ := q_region8_to_cell64 h1; exact ⟨w, sep_iff.mpr ⟨m1, m2, hu, hd, hw, h2⟩⟩

private theorem q_arena_exit_same {arena : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arena ar.clearRetired ⋆ MemDom ar.retired ⋆ R) m) :
    (FlintArenaAt arena ar ⋆ R) m := by
  unfold FlintArenaAt at hm ⊢; dsimp only [ArenaState.clearRetired] at hm
  rw [memDom_empty] at hm; framecalc using hm

private theorem q_fmpzPolySlotCap_withDom_pack {p cPtr : BitVec 64} {n : Nat}
    {ws : List (BitVec 64)} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ ws.length) (hlt : ws.length < 2 ^ 58)
    (hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p ws.length) d ⋆ R) m := by
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨⟨n, ws, rfl, cPtr, hle, hlt, hm1⟩, ?_⟩, hm2⟩
  obtain ⟨mH, mArr, rfl, _, hH, hArr⟩ := sep_iff.mp
    (by framecalc using hm1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1)
  have hHreg : region p 24 mH := by
    have h3 : array64 p [cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) h3
  have hAreg : region cPtr (8 * ws.length) mArr := array64_to_region (by omega) hArr
  intro k
  rw [hdEq k, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
    region_to_memDom (by omega) hAreg k]

private theorem q_fmpzPoly_pack_slot_ctx {ctxPtr poolPtr arenaPtr outPtr cOut : BitVec 64}
    {st : PoolState} {ar : ArenaState} {n0 alloc : Nat} {ws : List (BitVec 64)}
    {dOut : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hws : ws.length = alloc) (hle : n0 ≤ alloc) (hlt : alloc < 2 ^ 58)
    (hdEq : ∀ k, dOut k ↔ inRange outPtr 24 k ∨ inRange cOut (8 * alloc) k)
    (hm : (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
      BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
      cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
      cell64 (outPtr + 16#64) (BitVec.ofNat 64 alloc) ⋆ array64 cOut ws ⋆ R) m) :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
      WithDom (FmpzPolySlotCap outPtr alloc) dOut ⋆ R) m := by
  subst hws
  have hSlot := q_fmpzPolySlotCap_withDom_pack (p := outPtr) (n := n0) (ws := ws)
    hle hlt hdEq (by framecalc using hm :
      (cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
        cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cOut ws ⋆ _) m)
  unfold FlintPolyCtxPtrs; framecalc using hSlot

private theorem q_polyCtx_enter_frame {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxPtrs ctx pool arena st ar.clearRetired ⋆ MemDom ar.retired ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm ⊢
  have he := arena_enter_frame (by framecalc using hm : (FlintArenaAt arena ar ⋆ _) m)
  framecalc using he

private theorem q_polyCtx_release_frame {ctx pool arena : BitVec 64} {st : PoolState}
    {ar0 arF : ArenaState} {dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hbuf : arF.bufPtr = ar0.bufPtr) (hcap : arF.cap = ar0.cap)
    (htop : ar0.top ≤ arF.top)
    (hcover : ∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arF.top - ar0.top) k)
    (hm : (FlintPolyCtxPtrs ctx pool arena st arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintPolyCtxPtrs ctx pool arena st ar0 ⋆ R)
      (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  unfold FlintPolyCtxPtrs at hm ⊢
  obtain ⟨hok, hm1⟩ := arena_release_frame hwfF hbuf hcap htop hcover
    (by framecalc using hm : (FlintArenaAt arena arF ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆ _) m)
  exact ⟨hok, by framecalc using hm1⟩

private theorem q_polyUnaryPost_inplace {st : PoolState} {p : BitVec 64} {A Res : FmpzPoly}
    {alloc allocA : Nat} {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapPost st p p A Res alloc allocA dRes dA ⋆ R) m) :
    (WithDom (FmpzPolyAtCap st p Res alloc) dRes ⋆ R) m := by
  unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm; simp only [↓reduceIte] at hm
  framecalc using hm

private theorem q_polyUnaryFail_inplace {st : PoolState} {p : BitVec 64} {A : FmpzPoly}
    {alloc allocA : Nat} {dRes dA : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyUnaryCapFail st p p A alloc allocA dRes dA ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p alloc) dRes ⋆ R) m := by
  unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm; simp only [↓reduceIte] at hm
  framecalc using hm

/-! ## 55. `qqbar_bi_strip_wp` (OOM-tolerant & `Spec/QqbarFull.lean` Wrapper) -/

theorem qqbar_bi_strip_oom_wp (Γ : Env)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, qqbarBiStripOomSpec xs m Q X → Func.wp Γ qqbar_bi_strip.body xs m Q X := by
  rintro ⟨poolPtr, remPtr, xH, qH, ⟨⟩⟩ m Q X
    ⟨st, zq, oldRem, R, hwfSt, hremNe, hzq2, hdq, hxCase, hm, hQ⟩
  dsimp only [Func.wp, qqbar_bi_strip, qqbar_bi_strip_body]
  fjoin_vars (inv := fun rxH eBv mOut =>
    ∃ (stO : PoolState) (newRem : BitVec 64),
      stO.Wf ∧ st.Extends stO ∧
      (rxH = biOom ∨
        ∃ zx zrx : Int, 1 ≤ zx ∧ BigInt.Denotes st xH zx ∧
          1 ≤ zrx ∧ BigInt.Denotes stO rxH zrx ∧
          zx = zrx * polyIntPow zq eBv.toNat ∧ ¬ ((zq : Int) ∣ zrx)) ∧
      (BiPool.At poolPtr stO ⋆ cell64 remPtr newRem ⋆ R) mOut)
  · rintro ⟨stO, newRem, hwfO, hExtO, hRes, hmO⟩
    wp_unfold; exact hQ _ _ newRem stO mOut hwfO hExtO hRes hmO
  · have hExit := hJ
    fwhile_vars (μ := fun _ e => 2 ^ 34 - e.toNat)
      (inv := fun xCur eCur mL =>
        ∃ (stL : PoolState) (remW : BitVec 64),
          stL.Wf ∧ st.Extends stL ∧ eCur.toNat < 2 ^ 34 ∧
          (xCur = biOom ∨
            ∃ zx zcur : Int, 1 ≤ zx ∧ BigInt.Denotes st xH zx ∧
              1 ≤ zcur ∧ BigInt.Denotes stL xCur zcur ∧
              zx = zcur * polyIntPow zq eCur.toNat) ∧
          (BiPool.At poolPtr stL ⋆ cell64 remPtr remW ⋆ R) mL)
    · rintro ⟨stL, remW, hwfL, hExtL, heLt, hxCurCase, hmL⟩
      fbranch hxNz hx0
      · obtain ⟨zx, zcur, hzx1, hdx, hzcur1, hdxL, hEqL⟩ := hxCurCase.resolve_left hxNz
        fbranch hxNe1 hx1
        · obtain ⟨hokR, ms0⟩ := store_cell64 1#64
            (by framecalc using hmL : (cell64 remPtr remW ⋆ _) mL)
          wp_unfold; refine ⟨hokR, ?_⟩
          refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
          refine ⟨stL, zcur, zq, 1#64, R, hwfL, hdxL, BigInt.Denotes.mono hExtL hdq,
            by rw [q_optCell64_nonnull hremNe]; framecalc using ms0,
            fun qRes rRes st1 m1 hwf1 hExtL1 hDivRes hm1 => ?_⟩
          dsimp only
          rw [q_optCell64_nonnull hremNe] at hm1
          have hExt01 := PoolState.Extends.trans hExtL hExtL1
          fbranch hq0 hqNz
          · wp_unfold
            exact hQ biOom 0#64 rRes st1 m1 hwf1 hExt01 (Or.inl rfl) (by framecalc using hm1)
          · rcases hDivRes with h | ⟨_, hdq1, hrem1⟩
            · exact absurd h hqNz
            obtain ⟨_, hdr1⟩ := hrem1 hremNe
            have hldR : loadVal m1 i64 remPtr = some rRes :=
              loadVal_cell64 (by framecalc using hm1)
            wp_unfold; refine ⟨rRes, hldR, ?_⟩
            fbranch hrNe1 hr1
            · have hremNz : zcur.emod zq ≠ 0 := fun h0 =>
                hrNe1 ((BigInt.Denotes.eq_one_iff hdr1).mpr h0)
              have hndvd : ¬ (zq ∣ zcur) := fun hd => hremNz (q_int_dvd_iff_emod_zero.mp hd)
              exact hExit xCur eCur m1 ⟨st1, rRes, hwf1, hExt01,
                Or.inr ⟨zx, zcur, hzx1, hdx, hzcur1, BigInt.Denotes.mono hExtL1 hdxL, hEqL, hndvd⟩,
                by framecalc using hm1⟩
            · have hrem0 : zcur.emod zq = 0 := (BigInt.Denotes.eq_one_iff hdr1).mp hr1
              obtain ⟨hqPos, hcurEq⟩ := q_int_pos_ediv_of_dvd hzcur1 hzq2 hrem0
              have he1Nat : (eCur + 1#64).toNat = eCur.toNat + 1 := q_bv64_add1_toNat (by omega)
              have hEq1 : zx = zcur.ediv zq * polyIntPow zq (eCur + 1#64).toNat := by
                rw [he1Nat, polyIntPow]; grind
              have he1Lt : (eCur + 1#64).toNat < 2 ^ 34 := q_exp_lt_2_34 hdx hqPos hzq2 hEq1
              exact hBack qRes (eCur + 1#64) m1 (by omega)
                ⟨st1, rRes, hwf1, hExt01, he1Lt,
                 Or.inr ⟨zx, zcur.ediv zq, hzx1, hdx, hqPos, hdq1, hEq1⟩,
                 by framecalc using hm1⟩
        · have hz1 : zcur = 1 := (BigInt.Denotes.eq_three_iff hdxL).mp hx1
          have hndvd : ¬ (zq ∣ zcur) := by
            rw [hz1]; rintro ⟨k, hk⟩
            have h1 : zq.natAbs * k.natAbs = 1 := by
              have := congrArg Int.natAbs hk; rw [Int.natAbs_mul] at this; exact this.symm
            have h2 : zq.natAbs ≤ 1 := Nat.le_of_dvd (by decide) ⟨k.natAbs, h1.symm⟩
            omega
          wp_unfold
          exact hExit xCur eCur mL ⟨stL, remW, hwfL, hExtL,
            Or.inr ⟨zx, zcur, hzx1, hdx, hzcur1, hdxL, hEqL, hndvd⟩, hmL⟩
      · wp_unfold
        exact hExit xCur eCur mL ⟨stL, remW, hwfL, hExtL, Or.inl hx0, hmL⟩
    · have h0lt : (0#64 : BitVec 64).toNat < 2 ^ 34 := by decide
      refine hJ xH 0#64 m ⟨st, oldRem, hwfSt, PoolState.Extends.refl st, h0lt, ?_, hm⟩
      rcases hxCase with h0 | ⟨zx, hzx1, hdx⟩
      · exact Or.inl h0
      · exact Or.inr ⟨zx, zx, hzx1, hdx, hzx1, hdx, by simp [polyIntPow]⟩

theorem qqbar_bi_strip_wp (Γ : Env)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, qqbarBiStripSpec xs m Q X → Func.wp Γ qqbar_bi_strip.body xs m Q X := by
  rintro ⟨poolPtr, remPtr, xH, qH, ⟨⟩⟩ m Q X
    ⟨st, zx, zq, oldRem, R, hwfSt, hremNe, hzq2, hzx1, hdx, hdq, hm, hQ⟩
  refine qqbar_bi_strip_oom_wp Γ hDivMod (poolPtr, remPtr, xH, qH, ()) m Q X
    ⟨st, zq, oldRem, R, hwfSt, hremNe, hzq2, hdq, Or.inr ⟨zx, hzx1, hdx⟩, hm,
      fun rxH eBv newRem st' m' hwf' hExt' hRes hm' => hQ rxH eBv newRem st' m' hwf' hExt' ?_ hm'⟩
  rcases hRes with h0 | ⟨zx', zrx, _, hdx', hzrx1, hdrx, hEq, hndvd⟩
  · exact Or.inl h0
  · have hzxEq : zx = zx' := BigInt.Denotes.eq_unique hdx hdx'
    exact Or.inr ⟨zrx, hzrx1, hdrx, hzxEq ▸ hEq, hndvd⟩

/-! ## 56. `qqbar_poly_smart_scale_wp` -/

private theorem q_smart_scale_dk_pos {lc ak : Int} (hlc : 1 ≤ lc) :
    1 ≤ lc.ediv (Nat.gcd lc.natAbs ak.natAbs : Int) := by
  let gN : Nat := Nat.gcd lc.natAbs ak.natAbs
  have hgPos : 0 < gN := Nat.gcd_pos_of_pos_left ak.natAbs (by omega)
  have hgDvd : (gN : Int) ∣ lc :=
    Int.natAbs_dvd_natAbs.mp (by simpa [gN] using Nat.gcd_dvd_left lc.natAbs ak.natAbs)
  have hrem : lc.emod (gN : Int) = 0 := q_int_dvd_iff_emod_zero.mp hgDvd
  have hdiv : (gN : Int) * lc.ediv (gN : Int) + lc.emod (gN : Int) = lc :=
    Int.mul_ediv_add_emod lc (gN : Int)
  rw [hrem, Int.add_zero] at hdiv
  by_cases hpos : 1 ≤ lc.ediv (gN : Int)
  · exact hpos
  · exfalso
    have hq0 : lc.ediv (gN : Int) ≤ 0 := by omega
    have hle0 : (gN : Int) * lc.ediv (gN : Int) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
    omega

private def SmartMem (poolPtr remPtr pPtr : BitVec 64) (P : FmpzPoly) (allocP : Nat)
    (dP : BitVec 64 → Prop) (R0 : Mem 64 → Prop) (st : PoolState) (remW : BitVec 64)
    (m : Mem 64) : Prop :=
  (BiPool.At poolPtr st ⋆ cell64 remPtr remW ⋆
    WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R0) m

private theorem q_smartMem_mono {poolPtr remPtr pPtr remW : BitVec 64} {st st' : PoolState}
    {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st')
    (hm : (BiPool.At poolPtr st' ⋆ cell64 remPtr remW ⋆
      WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R0) m) :
    SmartMem poolPtr remPtr pPtr P allocP dP R0 st' remW m := by
  have hP := sep_mono (P' := WithDom (FmpzPolyAtCap st' pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt h)
    (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
  unfold SmartMem; framecalc using hP

private theorem q_smart_from_i64 {rs : List Ty} {Γ : Env}
    (hFrom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    {poolPtr remPtr pPtr xBv remW : BitVec 64} {st : PoolState} {P : FmpzPoly} {allocP : Nat}
    {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hm : SmartMem poolPtr remPtr pPtr P allocP dP R0 st remW m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' → (res = 0#64 ∨ BigInt.Denotes st' res xBv.toInt) →
      SmartMem poolPtr remPtr pPtr P allocP dP R0 st' remW m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
      (Arg.var poolPtr, Arg.var xBv, ()) k) m := by
  unfold SmartMem at hm; refine wp_call_spec hFrom ?_; dsimp only [vals, Arg.val]
  exact ⟨st, _, hwf, by framecalc using hm, fun res st' m' hwf' hExt' hres hm' =>
    hK res st' m' hwf' hExt' hres (q_smartMem_mono hExt' (by framecalc using hm'))⟩

private theorem q_smart_mul {rs : List Ty} {Γ : Env}
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    {poolPtr remPtr pPtr aH bH remW : BitVec 64} {st : PoolState} {za zb : Int} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (ha : BigInt.Denotes st aH za) (hb : BigInt.Denotes st bH zb)
    (hm : SmartMem poolPtr remPtr pPtr P allocP dP R0 st remW m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' → (res = 0#64 ∨ BigInt.Denotes st' res (za * zb)) →
      SmartMem poolPtr remPtr pPtr P allocP dP R0 st' remW m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var poolPtr, Arg.var aH, Arg.var bH, ()) k) m := by
  unfold SmartMem at hm; refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  exact ⟨st, za, zb, _, hwf, ha, hb, by framecalc using hm, fun res st' m' hwf' hExt' hres hm' =>
    hK res st' m' hwf' hExt' hres (q_smartMem_mono hExt' (by framecalc using hm'))⟩

private theorem q_smart_gcd {rs : List Ty} {Γ : Env}
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec)
    {poolPtr remPtr pPtr aH bH remW : BitVec 64} {st : PoolState} {za zb : Int} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (ha : BigInt.Denotes st aH za) (hb : BigInt.Denotes st bH zb)
    (hm : SmartMem poolPtr remPtr pPtr P allocP dP R0 st remW m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = 0#64 ∨ BigInt.Denotes st' res (Nat.gcd za.natAbs zb.natAbs : Int)) →
      SmartMem poolPtr remPtr pPtr P allocP dP R0 st' remW m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_gcd"
      (Arg.var poolPtr, Arg.var aH, Arg.var bH, ()) k) m := by
  unfold SmartMem at hm; refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
  exact ⟨st, za, zb, _, hwf, ha, hb, by framecalc using hm, fun res st' m' hwf' hExt' hres hm' =>
    hK res st' m' hwf' hExt' hres (q_smartMem_mono hExt' (by framecalc using hm'))⟩

private theorem q_smart_divmod_null {rs : List Ty} {Γ : Env}
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    {poolPtr remPtr pPtr aH bH remW : BitVec 64} {st : PoolState} {za zb : Int} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (ha : BigInt.Denotes st aH za) (hb : BigInt.Denotes st bH zb)
    (hm : SmartMem poolPtr remPtr pPtr P allocP dP R0 st remW m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' → (res = 0#64 ∨ BigInt.Denotes st' res (za.ediv zb)) →
      SmartMem poolPtr remPtr pPtr P allocP dP R0 st' remW m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_divmod"
      (Arg.var poolPtr, Arg.var aH, Arg.var bH, Arg.imm (0 : BitVec 64), ()) k) m := by
  unfold SmartMem at hm; refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
  refine ⟨st, za, zb, 0#64, _, hwf, ha, hb, by rw [q_optCell64_null]; framecalc using hm,
    fun res _ st' m' hwf' hExt' hres hm' => ?_⟩
  rw [q_optCell64_null] at hm'
  exact hK res st' m' hwf' hExt' (hres.elim Or.inl fun h => Or.inr h.2.1)
    (q_smartMem_mono hExt' (by framecalc using hm'))

private theorem q_smart_powBi {rs : List Ty} {Γ : Env}
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec)
    {poolPtr remPtr pPtr bH eBv remW : BitVec 64} {st : PoolState} {zb : Int} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hb : BigInt.Denotes st bH zb)
    (hm : SmartMem poolPtr remPtr pPtr P allocP dP R0 st remW m)
    (hK : ∀ (res : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' → (res = biOom ∨ BigInt.Denotes st' res (polyIntPow zb eBv.toNat)) →
      SmartMem poolPtr remPtr pPtr P allocP dP R0 st' remW m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_pow_bi"
      (Arg.var poolPtr, Arg.var bH, Arg.var eBv, ()) k) m := by
  unfold SmartMem at hm; refine wp_call_spec hPowBi ?_; dsimp only [vals, Arg.val]
  exact ⟨st, zb, _, hwf, hb, by framecalc using hm, fun res st' m' hwf' hExt' hres hm' =>
    hK res st' m' hwf' hExt' hres (q_smartMem_mono hExt' (by framecalc using hm'))⟩

private theorem q_smart_strip {rs : List Ty} {Γ : Env}
    (hStrip : Γ.Has "qqbar_bi_strip" qqbarBiStripOomSpec)
    {poolPtr remPtr pPtr xH qH remW : BitVec 64} {st : PoolState} {zq : Int} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64, i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hremNe : remPtr ≠ 0#64) (hzq2 : 2 ≤ zq) (hq : BigInt.Denotes st qH zq)
    (hx : xH = biOom ∨ ∃ zx : Int, 1 ≤ zx ∧ BigInt.Denotes st xH zx)
    (hm : SmartMem poolPtr remPtr pPtr P allocP dP R0 st remW m)
    (hK : ∀ (rxH eBv remW' : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (rxH = biOom ∨
        ∃ zx zrx : Int, 1 ≤ zx ∧ BigInt.Denotes st xH zx ∧ 1 ≤ zrx ∧ BigInt.Denotes st' rxH zrx ∧
          zx = zrx * polyIntPow zq eBv.toNat ∧ ¬ (zq ∣ zrx)) →
      SmartMem poolPtr remPtr pPtr P allocP dP R0 st' remW' m' →
      wp Γ Q X (k (rxH, eBv, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64, i64]) "qqbar_bi_strip"
      (Arg.var poolPtr, Arg.var remPtr, Arg.var xH, Arg.var qH, ()) k) m := by
  unfold SmartMem at hm; refine wp_call_spec hStrip ?_; dsimp only [vals, Arg.val]
  exact ⟨st, zq, remW, _, hwf, hremNe, hzq2, hq, hx, by framecalc using hm,
    fun rxH eBv remW' st' m' hwf' hExt' hres hm' =>
      hK rxH eBv remW' st' m' hwf' hExt' hres (q_smartMem_mono hExt' (by framecalc using hm'))⟩

private theorem q_smart_scale_dk_dvd_lc (lc ak : Int) :
    lc.ediv (Nat.gcd lc.natAbs ak.natAbs : Int) ∣ lc := by
  let gN := Nat.gcd lc.natAbs ak.natAbs
  have hgDvd : (gN : Int) ∣ lc :=
    Int.natAbs_dvd_natAbs.mp (by simpa [gN] using Nat.gcd_dvd_left lc.natAbs ak.natAbs)
  have hrem : lc.emod (gN : Int) = 0 := q_int_dvd_iff_emod_zero.mp hgDvd
  have hdiv : (gN : Int) * lc.ediv (gN : Int) + lc.emod (gN : Int) = lc :=
    Int.mul_ediv_add_emod lc (gN : Int)
  rw [hrem, Int.add_zero] at hdiv
  exact ⟨(gN : Int), by rw [Int.mul_comm]; exact hdiv.symm⟩

private theorem q_smart_scale_read_deg_sub {poolPtr remPtr pPtr remW kBv : BitVec 64}
    {st : PoolState} {P : FmpzPoly} {allocP : Nat} {dP : BitVec 64 → Prop} {R0 : Mem 64 → Prop}
    {m : Mem 64} (hPlen : 2 ≤ P.length)
    (hdegBv : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1)
    (hk1 : 1 ≤ kBv.toNat) (hkLe : kBv.toNat ≤ P.length - 1)
    (hm : SmartMem poolPtr remPtr pPtr P allocP dP R0 st remW m) :
    ∃ cP akH : BitVec 64,
      loadVal m i64 pPtr = some cP ∧
      loadVal m i64 (cP + (BitVec.ofNat 64 P.length - 1#64 - kBv) * 8#64) = some akH ∧
      BigInt.Denotes st akH (P.getD (P.length - 1 - kBv.toNat) 0) := by
  unfold SmartMem at hm
  obtain ⟨cP, hsP, _, _, hhsPLen, _, hltP, hdenP', hldCP, _, _, hldArrP⟩ :=
    fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
      (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m))
  let idx := P.length - 1 - kBv.toNat
  have hidxLt : idx < P.length := by omega
  have hsub : BitVec.ofNat 64 P.length - 1#64 - kBv = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdegBv]; exact hkLe),
      hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨cP, hsP[idx]'(by omega), hldCP, by rw [hsub, q_bv64_mul8]; exact hldArrP idx (by omega),
    ?_⟩
  rw [q_list_getD_eq_getElem _ _ hidxLt]
  exact BigIntListDenotes.getElem hdenP' idx (by omega) hidxLt

private theorem q_smart_scale_release {ctxPtr poolPtr arenaPtr remPtr pPtr remW3 : BitVec 64}
    {st3 : PoolState} {ar : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64}
    (hwf1 : (ar.clearRetired.bump 8).Wf) (hremEq : remPtr = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hm3 : SmartMem poolPtr remPtr pPtr P allocP dP
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
        FlintArenaAt arenaPtr (ar.clearRetired.bump 8) ⋆ MemDom ar.retired ⋆ R) st3 remW3 m3) :
    storeOk m3 i64 (arenaPtr + 8#64) ∧
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar ⋆
      WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ R)
      (storeMem m3 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  unfold SmartMem at hm3
  have hreg8 := sep_mono (P' := region remPtr 8) (fun _ h => cell64_to_region h)
    (by framecalc using hm3 : (cell64 remPtr remW3 ⋆ _) m3)
  have hmd8 := sep_mono (P' := MemDom (inRange remPtr 8))
    (fun _ h => region_to_memDom (by decide) h) hreg8
  have hcov8 : ∀ k, (inRange remPtr 8 k ∨ (ar.clearRetired.bump 8).retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top)
        ((ar.clearRetired.bump 8).top - ar.top) k := by
    intro k
    simp only [ArenaState.bump, ArenaState.clearRetired, or_false, Nat.add_sub_cancel_left, hremEq]
  have hctx3 : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st3 (ar.clearRetired.bump 8) ⋆
      MemDom (inRange remPtr 8) ⋆ MemDom ar.retired ⋆
      (WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ R)) m3 := by
    unfold FlintPolyCtxPtrs; framecalc using hmd8
  obtain ⟨hokRel, hmRel⟩ := q_polyCtx_release_frame (ar0 := ar) hwf1 rfl rfl
    (by simp [ArenaState.bump, ArenaState.clearRetired]) hcov8 hctx3
  exact ⟨hokRel, by framecalc using hmRel⟩

private theorem q_smart_scale_ceil_div_toNat {eBv kIn : BitVec 64}
    (he : eBv.toNat < 2 ^ 34) (hk1 : 1 ≤ kIn.toNat) (hk : kIn.toNat < 2 ^ 58) :
    ((eBv + kIn - 1#64) / kIn).toNat = (eBv.toNat + kIn.toNat - 1) / kIn.toNat := by
  have hsum : (eBv + kIn).toNat = eBv.toNat + kIn.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hsub : (eBv + kIn - 1#64).toNat = eBv.toNat + kIn.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsum]; change 1 ≤ _; omega), hsum]; rfl
  rw [BitVec.toNat_udiv, hsub]

private theorem q_smart_scale_cmp_le {a b : Int}
    (hcmpLe : (cmpInt64 a b).toInt ≤ 0) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exfalso
    have hlt : b < a := by omega
    have h1 : BitVec.slt 0#64 (cmpInt64 a b) = true := (cmpInt64_gt_zero_iff_kit a b).mpr hlt
    have h2 : 0 < (cmpInt64 a b).toInt := by simpa [BitVec.slt] using h1
    omega

private theorem q_smart_scale_q_next_ok {qN qNextN : Nat}
    (hqPar : qN = 2 ∨ (3 ≤ qN ∧ qN % 2 = 1)) (hqLt : qN < 1000)
    (hqNextEq : qNextN = if qN = 2 then 3 else qN + 2) :
    (qNextN = 2 ∨ (3 ≤ qNextN ∧ qNextN % 2 = 1)) ∧ qN < qNextN ∧ qNextN ≤ 1001 := by
  refine ⟨?_, by rw [hqNextEq]; split <;> omega, by rw [hqNextEq]; split <;> omega⟩
  rw [hqNextEq]; rcases hqPar with h2 | ⟨h3, hodd⟩
  · simp [h2]
  · simp [show qN ≠ 2 by omega]; right; omega

private theorem q_smart_scale_loop2_step_all {degNat kN : Nat} {dkOf : Nat → Int}
    {zrem zc zc' : Int} (hzcDvd : zc ∣ zc') (hdkDvd : dkOf kN ∣ zc' ^ kN)
    (hPref : ∀ j, 1 ≤ j → j < kN → dkOf j ∣ zc ^ j)
    (hAll : ∀ j, 1 ≤ j → j ≤ degNat → ∃ eM : Nat, dkOf j ∣ zrem ^ eM * zc ^ j) :
    (∀ j, 1 ≤ j → j < kN + 1 → dkOf j ∣ zc' ^ j) ∧
    (∀ j, 1 ≤ j → j ≤ degNat → ∃ eM : Nat, dkOf j ∣ zrem ^ eM * zc' ^ j) := by
  have hpow : ∀ n : Nat, zc ^ n ∣ zc' ^ n := fun n => by
    obtain ⟨t, rfl⟩ := hzcDvd; exact ⟨t ^ n, by rw [Int.mul_pow]⟩
  refine ⟨fun j hj1 hjLt => ?_, fun j hj1 hjLe => ?_⟩
  · by_cases hjk : j = kN
    · subst hjk; exact hdkDvd
    · exact Int.dvd_trans (hPref j hj1 (by omega)) (hpow j)
  · obtain ⟨eM, heM⟩ := hAll j hj1 hjLe
    exact ⟨eM, Int.dvd_trans heM (Int.mul_dvd_mul_left _ (hpow j))⟩

private theorem q_smart_scale_ve_prime {qN veN : Nat} {zrem zrem2 : Int}
    (hq2 : 2 ≤ qN) (hve : 1 ≤ veN)
    (hnoSmall : ∀ m, 2 ≤ m → m < qN → ¬ ((m : Int) ∣ zrem))
    (hremEq : zrem = zrem2 * polyIntPow (qN : Int) veN) :
    ∀ d : Nat, d ∣ qN → d = 1 ∨ d = qN := by
  have hqDvd : (qN : Int) ∣ zrem := by
    rw [hremEq]
    cases hv : veN with
    | zero => omega
    | succ j => rw [polyIntPow]; exact ⟨zrem2 * polyIntPow (qN : Int) j, by grind⟩
  exact q_prime_of_no_small_dvd hq2 hnoSmall hqDvd

private theorem q_smart_scale_setup_lc {pPtr : BitVec 64} {st : PoolState} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hPlen : 2 ≤ P.length) (hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m) :
    ∃ (cPtr lcH : BitVec 64),
      P.length < 2 ^ 58 ∧
      (BitVec.ofNat 64 P.length).toNat = P.length ∧
      (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 ∧
      loadVal m i64 pPtr = some cPtr ∧
      loadVal m i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) ∧
      loadVal m i64 (cPtr + (BitVec.ofNat 64 P.length - 1#64) * 8#64) = some lcH ∧
      BigInt.Denotes st lcH (P.getD (P.length - 1) 0) ∧
      P.getD (P.length - 1) 0 ≠ 0 := by
  obtain ⟨cPtr, hs, _, hPnorm, hhsLen, hleP, hltP, hdenP, hldC, hldLen, _, hldArr⟩ :=
    fmpzPolyAtCap_reads (withDom_elim hm)
  have hdegLt : P.length - 1 < P.length := by omega
  have hPlenNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdegBv : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPlenNat]; change 1 ≤ P.length; omega),
      hPlenNat]; rfl
  have hdegEq : BitVec.ofNat 64 P.length - 1#64 = BitVec.ofNat 64 (P.length - 1) :=
    BitVec.eq_of_toNat_eq (by rw [hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  refine ⟨cPtr, hs[P.length - 1]'(by omega), by omega, hPlenNat, hdegBv, hldC, hldLen,
    by rw [hdegEq, q_bv64_mul8]; exact hldArr (P.length - 1) (by omega),
    by rw [q_list_getD_eq_getElem _ _ hdegLt]
       exact BigIntListDenotes.getElem hdenP (P.length - 1) (by omega) hdegLt,
    zPolyIsNormal_last_ne_zero hPnorm (by cases P <;> simp at hPlen ⊢)⟩

private def SmartDivAll (degNat : Nat) (dkOf : Nat → Int) (zrem zc : Int) : Prop :=
  ∀ k, 1 ≤ k → k ≤ degNat → ∃ eM : Nat, dkOf k ∣ zrem ^ eM * zc ^ k

private def SmartStripAll (qN maxEN : Nat) (dkOf : Nat → Int) (hi : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < hi → ∃ dk2 e,
    dkOf j = dk2 * polyIntPow (qN : Int) e ∧ ¬ ((qN : Int) ∣ dk2) ∧ (e + j - 1) / j ≤ maxEN

private theorem q_smart_scale_ve_combine {degNat qN veN maxEN : Nat} {dkOf : Nat → Int}
    {zrem zrem2 zc : Int} (hq2 : 2 ≤ qN) (hzcNe : zc ≠ 0)
    (hqPrime : ∀ d : Nat, d ∣ qN → d = 1 ∨ d = qN)
    (hremEq : zrem = zrem2 * polyIntPow (qN : Int) veN)
    (hAll : SmartDivAll degNat dkOf zrem zc)
    (hStrip : SmartStripAll qN maxEN dkOf (degNat + 1)) :
    zc * polyIntPow (qN : Int) maxEN ≠ 0 ∧
    SmartDivAll degNat dkOf zrem2 (zc * polyIntPow (qN : Int) maxEN) := by
  have hfp := q_polyIntPow_pos (a := (qN : Int)) (by omega) maxEN
  refine ⟨Int.mul_ne_zero hzcNe (by omega), fun j hj1 hjLe => ?_⟩
  obtain ⟨eM, heM⟩ := hAll j hj1 hjLe
  obtain ⟨_, _, hdkEq, hndvd, hmaxGe⟩ := hStrip j hj1 (by omega)
  exact ⟨eM, q_smart_scale_strip_step hj1 hqPrime hremEq hdkEq hndvd hmaxGe heM⟩

private theorem q_smart_scale_in_extend {qN maxEN maxEN' kN eN : Nat} {dkOf : Nat → Int}
    {zdk2 : Int} (hgeOld : maxEN ≤ maxEN') (hgeNew : (eN + kN - 1) / kN ≤ maxEN')
    (hdkEq : dkOf kN = zdk2 * polyIntPow (qN : Int) eN) (hndvd : ¬ ((qN : Int) ∣ zdk2))
    (hPref : SmartStripAll qN maxEN dkOf kN) :
    SmartStripAll qN maxEN' dkOf (kN + 1) := by
  intro j hj1 hjLt
  by_cases hjk : j = kN
  · subst hjk; exact ⟨zdk2, eN, hdkEq, hndvd, hgeNew⟩
  · obtain ⟨d2, ej, hd2, hnd, hle⟩ := hPref j hj1 (by omega)
    exact ⟨d2, ej, hd2, hnd, Nat.le_trans hle hgeOld⟩

private theorem q_smart_scale_q_next_bv {qBv : BitVec 64} (hqLt : qBv.toNat < 1000) :
    (qBv = 2#64 → (3#64 : BitVec 64).toNat = if qBv.toNat = 2 then 3 else qBv.toNat + 2) ∧
    (qBv ≠ 2#64 → (qBv + 2#64).toNat = if qBv.toNat = 2 then 3 else qBv.toNat + 2) := by
  refine ⟨fun h => by rw [h]; decide, fun h => ?_⟩
  have hne : qBv.toNat ≠ 2 := fun h2 => h (BitVec.eq_of_toNat_eq h2)
  have hadd : (qBv + 2#64).toNat = qBv.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  simp [hne, hadd]

private theorem q_smart_scale_cmp_pos_lc {qN : Nat} {lc zrem : Int} (hq2 : 2 ≤ qN)
    (hlcNe : lc ≠ 0) (hq2Le : (qN : Int) * (qN : Int) ≤ zrem) (hNeg : lc < 0 → zrem = lc) :
    4 ≤ zrem ∧ 1 ≤ lc := by
  have h4 : (4 : Int) ≤ (qN : Int) * (qN : Int) :=
    Int.mul_le_mul (a := 2) (b := 2) (by omega) (by omega) (by decide) (by omega)
  refine ⟨by omega, ?_⟩
  by_cases hneg : lc < 0
  · have := hNeg hneg; omega
  · omega

private theorem q_smart_scale_loop2_rem1 {degNat : Nat} {P : FmpzPoly} {zrem zc : Int}
    (hz1 : zrem = 1)
    (hAll : SmartDivAll degNat
      (fun k => (P.getD degNat 0).ediv
        (Nat.gcd (P.getD degNat 0).natAbs (P.getD (degNat - k) 0).natAbs : Int)) zrem zc) :
    ∀ j, 1 ≤ j → j ≤ degNat → P.getD degNat 0 ∣ P.getD (degNat - j) 0 * polyIntPow zc j := by
  intro j hj1 hjLe
  obtain ⟨eM, heM⟩ := hAll j hj1 hjLe; rw [hz1, Int.one_pow, Int.one_mul] at heM
  exact q_smart_scale_lc_dvd_of_dk_dvd heM

theorem qqbar_poly_smart_scale_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) (hStrip : Γ.Has "qqbar_bi_strip" qqbarBiStripOomSpec)
    (hGcd : Γ.Has "bi_gcd" biGcdOomSpec) (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hPowBi : Γ.Has "fmpz_poly_pow_bi" fmpzPolyPowBiSpec) :
    ∀ xs m Q X, qqbarPolySmartScaleSpec xs m Q X →
      Func.wp Γ qqbar_poly_smart_scale.body xs m Q X := by
  rintro ⟨ctxPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, P, allocP, dP, R, hwfSt, hwfAr, hPlen, hm, hQ⟩
  dsimp only [Func.wp, qqbar_poly_smart_scale, qqbar_poly_smart_scale_body]
  obtain ⟨cPtr, lcH, hPlenLt, hPlenNat, hdegBv, hldC, hldLen, hldLc, hlcDen, hlcNe0⟩ :=
    q_smart_scale_setup_lc hPlen
      (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
  let degNat : Nat := P.length - 1; let lc : Int := P.getD degNat 0
  wp_unfold
  refine ⟨poolPtr, q_flintPolyCtxPtrs_load_pool (by framecalc using hm),
    BitVec.ofNat 64 P.length, hldLen, cPtr, hldC, lcH, hldLc, ?_⟩
  fbranch hlc1 hlcNe1
  · have hlcEq1 : lc = 1 := (BigInt.Denotes.eq_three_iff hlcDen).mp hlc1
    exact hQ biOne st m hwfSt (PoolState.Extends.refl st) (Or.inr ⟨1, by decide,
      BigInt.Denotes.one st, fun k _ _ => by change lc ∣ _; rw [hlcEq1]; exact Int.one_dvd _⟩) hm
  · have hmEnt := q_polyCtx_enter_frame (by framecalc using hm :
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
    let ar0 : ArenaState := ar.clearRetired
    have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      q_flintPolyCtxPtrs_load_arena (by framecalc using hmEnt)
    have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
      unfold FlintPolyCtxPtrs at hmEnt; simpa [ar0, ArenaState.clearRetired] using
        q_flintArenaAt_load_top_s (by framecalc using hmEnt : (FlintArenaAt arenaPtr ar0 ⋆ _) m)
    refine ⟨arenaPtr, hldArena, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    unfold FlintPolyCtxPtrs at hmEnt
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar0, _, hwfAr, by framecalc using hmEnt, fun remPtr m1 hremRes => ?_⟩
    dsimp only
    fbranch hrem0 hremNz
    · rcases hremRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
      · wp_unfold; have ha := q_arena_exit_same (by framecalc using hm1 :
          (FlintArenaAt arenaPtr ar.clearRetired ⋆ MemDom ar.retired ⋆ _) m1)
        exact hQ biOom st m1 hwfSt (PoolState.Extends.refl st) (Or.inl rfl)
          (by unfold FlintPolyCtxPtrs; framecalc using ha)
      · exact absurd hrem0 hne
    · rcases hremRes with ⟨h0, _⟩ | ⟨hremEq, hremNe0, h8Le, hwf1, hExt01, hm1⟩
      · exact absurd h0 hremNz
      have hal8 : (((if (8#64 : BitVec 64).toNat = 0 then 8 else (8#64 : BitVec 64).toNat) + 7) /
          8) * 8 = 8 := by decide
      rw [show (8 : BitVec 64) = 8#64 from rfl, hal8] at h8Le hwf1 hExt01 hm1
      obtain ⟨wRem, hwRem⟩ := q_region8_to_cell64_sep
        (by framecalc using hm1 : (region remPtr 8 ⋆ _) m1)
      let dkOf (k : Nat) : Int := lc.ediv (Nat.gcd lc.natAbs (P.getD (degNat - k) 0).natAbs : Int)
      have hdkDvdLc : ∀ k, dkOf k ∣ lc := fun k => q_smart_scale_dk_dvd_lc lc _
      have hdkNe0 : ∀ k, dkOf k ≠ 0 := fun k h0 =>
        let ⟨_, hg⟩ := hdkDvdLc k; hlcNe0 (by rw [h0, Int.zero_mul] at hg; exact hg)
      let R0 : Mem 64 → Prop := cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
        FlintArenaAt arenaPtr (ar0.bump 8) ⋆ MemDom ar.retired ⋆ R
      let SM := SmartMem poolPtr remPtr pPtr P allocP dP R0
      fjoin_vars (inv := fun remH cH qExit m2 =>
        ∃ st2 remW2, st2.Wf ∧ st.Extends st2 ∧ SM st2 remW2 m2 ∧
          (cH = biOom ∨ ∃ zrem zc, zc ≠ 0 ∧ BigInt.Denotes st2 remH zrem ∧
            BigInt.Denotes st2 cH zc ∧ SmartDivAll degNat dkOf zrem zc))
      · rintro ⟨st2, remW2, hwf2, hExt2, hm2, hcInv2⟩
        fwhile_vars (μ := fun _ k => degNat + 1 - k.toNat)
          (inv := fun cL kL mL =>
            ∃ stL remW, stL.Wf ∧ st.Extends stL ∧ 1 ≤ kL.toNat ∧ kL.toNat ≤ degNat + 1 ∧
              SM stL remW mL ∧
              (cL = biOom ∨ ∃ zrem zc, zc ≠ 0 ∧ BigInt.Denotes stL remH zrem ∧
                BigInt.Denotes stL cL zc ∧
                (∀ j, 1 ≤ j → j < kL.toNat → dkOf j ∣ zc ^ j) ∧ SmartDivAll degNat dkOf zrem zc))
        · rintro ⟨stL, remW, hwfL, hExtL, hk1, hkLe, hmL, hcInvL⟩
          refine wp_join0 (fun mF => ∃ stF remWF, stF.Wf ∧ st.Extends stF ∧ SM stF remWF mF ∧
            (cL = biOom ∨ ∃ zc, zc ≠ 0 ∧ BigInt.Denotes stF cL zc ∧
              ∀ k, 1 ≤ k → k ≤ degNat → lc ∣ P.getD (degNat - k) 0 * polyIntPow zc k))
            (fun _ mF ⟨stF, remWF, hwfF, hExtF, hmF, hcResF⟩ => by
              obtain ⟨hokRel, hmRel⟩ := q_smart_scale_release hwf1 hremEq hmF
              wp_unfold; exact ⟨hokRel, hQ cL stF _ hwfF hExtF hcResF hmRel⟩)
            (fun _ hExit2 => ?_)
          fbranch hremNe1 hrem1
          · fbranch hkLeDeg hkGtDeg
            · fbranch hcNz hc0
              · have hkLeD : kL.toNat ≤ degNat := by
                  have h1 : kL.toNat ≤ (BitVec.ofNat 64 P.length - 1#64).toNat := hkLeDeg
                  rw [hdegBv] at h1; exact h1
                obtain ⟨zrem, zc, hzcNe, hremD, hcD, hPref, hAll⟩ := hcInvL.resolve_left hcNz
                obtain ⟨cP, akH, hldCP, hldAk, hakD⟩ :=
                  q_smart_scale_read_deg_sub hPlen hdegBv hk1 hkLeD hmL
                wp_unfold; refine ⟨cP, hldCP, akH, hldAk, ?_⟩
                refine q_smart_gcd hGcd hwfL (BigInt.Denotes.mono hExtL hlcDen) hakD hmL
                  (fun gH stA mA hwfA hExtLA hgRes hmA => ?_)
                have hExt0A := PoolState.Extends.trans hExtL hExtLA
                fjoin_vars (inv := fun dkH mB =>
                  ∃ stB, stB.Wf ∧ stL.Extends stB ∧ SM stB remW mB ∧
                    (dkH = biOom ∨ BigInt.Denotes stB dkH (dkOf kL.toNat)))
                · rintro ⟨stB, hwfB, hExtLB, hmB, hdkRes⟩
                  refine q_smart_powBi hPowBi hwfB (BigInt.Denotes.mono hExtLB hcD) hmB
                    (fun ckH stC mC hwfC hExtBC hckRes hmC => ?_)
                  have hExtLC := PoolState.Extends.trans hExtLB hExtBC
                  fjoin_vars (inv := fun gcH mD =>
                    ∃ stD, stD.Wf ∧ stC.Extends stD ∧ SM stD remW mD ∧
                      (gcH = biOom ∨ BigInt.Denotes stD gcH
                          (Nat.gcd (polyIntPow zc kL.toNat).natAbs (dkOf kL.toNat).natAbs : Int) ∧
                        BigInt.Denotes stD dkH (dkOf kL.toNat)))
                  · rintro ⟨stD, hwfD, hExtCD, hmD, hgcRes⟩
                    have hExtLD := PoolState.Extends.trans hExtLC hExtCD
                    fjoin_vars (inv := fun needH mE =>
                      ∃ stE, stE.Wf ∧ stD.Extends stE ∧ SM stE remW mE ∧
                        (needH = biOom ∨ BigInt.Denotes stE needH ((dkOf kL.toNat).ediv
                          (Nat.gcd (polyIntPow zc kL.toNat).natAbs
                            (dkOf kL.toNat).natAbs : Int))))
                    · rintro ⟨stE, hwfE, hExtDE, hmE, hneedRes⟩
                      have hExtLE := PoolState.Extends.trans hExtLD hExtDE
                      fjoin_vars (inv := fun cNext mF =>
                        ∃ stF, stF.Wf ∧ stE.Extends stF ∧ SM stF remW mF ∧
                          (cNext = biOom ∨ ∃ zc', zc' ≠ 0 ∧ BigInt.Denotes stF cNext zc' ∧
                            zc ∣ zc' ∧ dkOf kL.toNat ∣ zc' ^ kL.toNat))
                      · rintro ⟨stF, hwfF, hExtEF, hmF, hcNextRes⟩
                        have hExtLF := PoolState.Extends.trans hExtLE hExtEF
                        have hk1Nat := q_bv64_add1_toNat (a := kL) (by omega)
                        wp_unfold
                        refine hBack cNext (kL + 1#64) mF (by omega)
                          ⟨stF, remW, hwfF, PoolState.Extends.trans hExtL hExtLF,
                           by omega, by omega, hmF, hcNextRes.imp id
                            fun ⟨zc', hzc'Ne, hc'D, hzcDvd, hdkDvd⟩ =>
                            let ⟨hp', ha'⟩ := q_smart_scale_loop2_step_all hzcDvd hdkDvd hPref hAll
                            ⟨zrem, zc', hzc'Ne, BigInt.Denotes.mono hExtLF hremD, hc'D,
                              fun j hj1 hjLt => hp' j hj1 (by omega), ha'⟩⟩
                      · fbranch hnd0 hndNz
                        · wp_unfold
                          exact hJ biOom mE ⟨stE, hwfE, PoolState.Extends.refl stE, hmE, Or.inl rfl⟩
                        · have hndD := hneedRes.resolve_left hndNz
                          obtain ⟨hstepNe, hstepDvd, hstepDk⟩ :=
                            q_smart_scale_loop2_step hk1 (hdkNe0 kL.toNat) hzcNe
                          have hJOuter := hJ
                          fjoin_vars (inv := fun cSub mF =>
                            ∃ stF, stF.Wf ∧ stE.Extends stF ∧ SM stF remW mF ∧
                              (cSub = biOom ∨ ∃ zc', zc' ≠ 0 ∧ BigInt.Denotes stF cSub zc' ∧
                                zc ∣ zc' ∧ dkOf kL.toNat ∣ zc' ^ kL.toNat))
                          · rintro ⟨stF, hwfF, hExtEF, hmF, hcSubRes⟩
                            wp_unfold; exact hJOuter cSub mF ⟨stF, hwfF, hExtEF, hmF, hcSubRes⟩
                          · let needZ : Int := (dkOf kL.toNat).ediv
                              (Nat.gcd (polyIntPow zc kL.toNat).natAbs (dkOf kL.toNat).natAbs : Int)
                            fbranch hnd1 hndNe1
                            · have h1 : needZ = 1 := (BigInt.Denotes.eq_three_iff hndD).mp hnd1
                              dsimp only [needZ] at h1
                              simp only [h1, ↓reduceIte] at hstepNe hstepDvd hstepDk
                              wp_unfold; exact hJ cL mE ⟨stE, hwfE, PoolState.Extends.refl stE, hmE,
                                Or.inr ⟨zc, hstepNe, BigInt.Denotes.mono hExtLE hcD,
                                  hstepDvd, hstepDk⟩⟩
                            · have hne : needZ ≠ 1 :=
                                fun h1 => hndNe1 ((BigInt.Denotes.eq_three_iff hndD).mpr h1)
                              dsimp only [needZ] at hne
                              simp only [hne, ↓reduceIte] at hstepNe hstepDvd hstepDk
                              refine q_smart_mul hMul hwfE (BigInt.Denotes.mono hExtLE hcD) hndD hmE
                                (fun cN stF mF hwfF hExtEF hcNRes hmF => by
                                  wp_unfold; exact hJ cN mF ⟨stF, hwfF, hExtEF, hmF, hcNRes.imp id
                                    fun hcND => ⟨_, hstepNe, hcND, hstepDvd, hstepDk⟩⟩)
                    · fbranch hgc0 hgcNz
                      · wp_unfold
                        exact hJ biOom mD ⟨stD, hwfD, PoolState.Extends.refl stD, hmD, Or.inl rfl⟩
                      · obtain ⟨hgcD, hdkD⟩ := hgcRes.resolve_left hgcNz
                        refine q_smart_divmod_null hDivMod hwfD hdkD hgcD hmD
                          (fun ndH stE mE hwfE hExtDE hndRes hmE => by
                            wp_unfold; exact hJ ndH mE ⟨stE, hwfE, hExtDE, hmE, hndRes⟩)
                  · fbranch hdk0 hdkNz
                    · wp_unfold
                      exact hJ biOom mC ⟨stC, hwfC, PoolState.Extends.refl stC, hmC, Or.inl rfl⟩
                    · fbranch hck0 hckNz
                      · wp_unfold
                        exact hJ biOom mC ⟨stC, hwfC, PoolState.Extends.refl stC, hmC, Or.inl rfl⟩
                      · have hdkD := BigInt.Denotes.mono hExtBC (hdkRes.resolve_left hdkNz)
                        refine q_smart_gcd hGcd hwfC (hckRes.resolve_left hckNz) hdkD hmC
                          (fun gcH stD mD hwfD hExtCD hgcRes hmD => by
                            wp_unfold; exact hJ gcH mD ⟨stD, hwfD, hExtCD, hmD,
                              hgcRes.imp id fun hgcD => ⟨hgcD, BigInt.Denotes.mono hExtCD hdkD⟩⟩)
                · fbranch hg0 hgNz
                  · wp_unfold; exact hJ biOom mA ⟨stA, hwfA, hExtLA, hmA, Or.inl rfl⟩
                  · refine q_smart_divmod_null hDivMod hwfA
                      (BigInt.Denotes.mono hExt0A hlcDen) (hgRes.resolve_left hgNz) hmA
                      (fun dkH stB mB hwfB hExtAB hdkRes hmB => by
                        wp_unfold; exact hJ dkH mB
                          ⟨stB, hwfB, PoolState.Extends.trans hExtLA hExtAB, hmB, hdkRes⟩)
              · wp_unfold; exact hExit2 mL ⟨stL, remW, hwfL, hExtL, hmL, Or.inl hc0⟩
            · have hkEq : kL.toNat = degNat + 1 := by
                have h1 : (BitVec.ofNat 64 P.length - 1#64).toNat < kL.toNat := hkGtDeg
                rw [hdegBv] at h1; omega
              wp_unfold; exact hExit2 mL ⟨stL, remW, hwfL, hExtL, hmL, hcInvL.imp id
                fun ⟨_, zc, hzcNe, _, hcD, hPref, _⟩ => ⟨zc, hzcNe, hcD, fun j hj1 hjLe =>
                  q_smart_scale_lc_dvd_of_dk_dvd (hPref j hj1 (by omega))⟩⟩
          · wp_unfold; exact hExit2 mL ⟨stL, remW, hwfL, hExtL, hmL, hcInvL.imp id
              fun ⟨zrem, zc, hzcNe, hremD, hcD, _, hAll⟩ => ⟨zc, hzcNe, hcD,
                q_smart_scale_loop2_rem1 ((BigInt.Denotes.eq_three_iff hremD).mp hrem1) hAll⟩⟩
        · exact hJ cH 1#64 m2 ⟨st2, remW2, hwf2, hExt2, by decide, by change 1 ≤ degNat + 1; omega,
            hm2, hcInv2.imp id fun ⟨zrem, zc, hzcNe, hremD, hcD, hAll⟩ =>
              ⟨zrem, zc, hzcNe, hremD, hcD, fun _ hj1 hjLt => by change _ < 1 at hjLt; omega, hAll⟩⟩
      · have hExit1 := hJ
        fwhile_vars (μ := fun _ _ qBv => 1001 - qBv.toNat)
          (inv := fun remH cH qBv mL =>
            ∃ stL remW, stL.Wf ∧ st.Extends stL ∧ SM stL remW mL ∧
              (qBv.toNat = 2 ∨ (3 ≤ qBv.toNat ∧ qBv.toNat % 2 = 1)) ∧ qBv.toNat ≤ 1001 ∧
              (cH = biOom ∨ ∃ zrem zc, zc ≠ 0 ∧ BigInt.Denotes stL remH zrem ∧
                BigInt.Denotes stL cH zc ∧ (lc < 0 → zrem = lc) ∧
                (1 ≤ lc → 1 ≤ zrem ∧ ∀ m, 2 ≤ m → m < qBv.toNat → ¬ ((m : Int) ∣ zrem)) ∧
                SmartDivAll degNat dkOf zrem zc))
        · rintro ⟨stL, remW, hwfL, hExtL, hmL, hqPar, hqLe, hcInvL⟩
          have hExitL := hExit1 remH cH qBv mL ⟨stL, remW, hwfL, hExtL, hmL, hcInvL.imp id
            fun ⟨zrem, zc, h1, h2, h3, _, _, hAll⟩ => ⟨zrem, zc, h1, h2, h3, hAll⟩⟩
          fbranch hqLt hqGe
          · fbranch hremNe1 hrem1
            · fbranch hcNz hc0
              · have hqLtN : qBv.toNat < 1000 := hqLt; have hq2 : 2 ≤ qBv.toNat := by omega
                have hqInt := q_bv64_toInt_of_lt_2_63 (a := qBv) (by omega)
                obtain ⟨zrem, zc, hzcNe, hremD, hcD, hNegRem, hPosRem, hAll⟩ :=
                  hcInvL.resolve_left hcNz
                refine q_smart_from_i64 hFromI64 hwfL hmL
                  (fun qh stA mA hwfA hExtLA hqhRes hmA => ?_)
                fjoin_vars (inv := fun q2H mB =>
                  ∃ stB, stB.Wf ∧ stL.Extends stB ∧ SM stB remW mB ∧
                    (q2H = biOom ∨ BigInt.Denotes stB qh (qBv.toNat : Int) ∧
                      BigInt.Denotes stB q2H ((qBv.toNat : Int) * (qBv.toNat : Int))))
                · rintro ⟨stB, hwfB, hExtLB, hmB, hq2Res⟩
                  have hExt0B := PoolState.Extends.trans hExtL hExtLB
                  refine wp_join0 (fun mB' => mB' = mB)
                    (fun _ mB' hmEq => by
                      rw [hmEq]
                      fjoin_vars (inv := fun cOut mB'' => mB'' = mB ∧ (cOut = biOom ∨ cOut = cH))
                      · rintro ⟨hmEq2, hcOutRes⟩
                        rw [hmEq2]; wp_unfold
                        exact hExit1 remH cOut qBv mB ⟨stB, remW, hwfB, hExt0B, hmB,
                          hcOutRes.elim (fun h => Or.inl h) (fun h => h ▸ Or.inr
                            ⟨zrem, zc, hzcNe, BigInt.Denotes.mono hExtLB hremD,
                              BigInt.Denotes.mono hExtLB hcD, hAll⟩)⟩
                      · fbranch hq20b hq2Nzb
                        · wp_unfold; exact hJ biOom mB ⟨rfl, Or.inl rfl⟩
                        · wp_unfold; exact hJ cH mB ⟨rfl, Or.inr rfl⟩)
                    (fun _ hJBrk => ?_)
                  fbranch hq20 hq2Nz
                  · wp_unfold; exact hJBrk mB rfl
                  · obtain ⟨hqhD, hq2D⟩ := hq2Res.resolve_left hq2Nz
                    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
                    refine ⟨stB, (qBv.toNat : Int) * (qBv.toNat : Int), zrem, _, hwfB, hq2D,
                      BigInt.Denotes.mono hExtLB hremD,
                      by unfold SM SmartMem at hmB; framecalc using hmB, ?_⟩
                    dsimp only
                    fbranch hcmpGt hcmpLe
                    · wp_unfold; exact hJBrk mB rfl
                    · obtain ⟨hzremGe4, hlcPos⟩ := q_smart_scale_cmp_pos_lc hq2 hlcNe0
                        (q_smart_scale_cmp_le hcmpLe) hNegRem
                      obtain ⟨_, hnoSmall⟩ := hPosRem hlcPos
                      refine q_smart_strip hStrip hwfB hremNe0 (by omega) hqhD
                        (Or.inr ⟨zrem, by omega, BigInt.Denotes.mono hExtLB hremD⟩) hmB
                        (fun rem2H veBv remW1 stC mC hwfC hExtBC hstrRes hmC => ?_)
                      have hExtLC := PoolState.Extends.trans hExtLB hExtBC
                      have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                      fbranch hrem20 hrem2Nz
                      · wp_unfold
                        exact hExit1 remH biOom qBv mC ⟨stC, remW1, hwfC, hExt0C, hmC, Or.inl rfl⟩
                      · obtain ⟨zrem', zrem2, _, hremD', hzrem2Pos, hrem2D, hremEq, hndvdQ⟩ :=
                          hstrRes.resolve_left hrem2Nz
                        rw [← BigInt.Denotes.eq_unique (BigInt.Denotes.mono hExtLB hremD) hremD']
                          at hremEq
                        fjoin_vars (inv := fun remNext cNext mD =>
                          ∃ stD remW2, stD.Wf ∧ stC.Extends stD ∧ SM stD remW2 mD ∧
                            (cNext = biOom ∨ ∃ zc', zc' ≠ 0 ∧ BigInt.Denotes stD remNext zrem2 ∧
                              BigInt.Denotes stD cNext zc' ∧ SmartDivAll degNat dkOf zrem2 zc'))
                        · rintro ⟨stD, remW2, hwfD, hExtCD, hmD, hcNextRes⟩
                          have hnoNext := q_smart_scale_no_small_step hqPar hnoSmall hremEq hndvdQ
                          fjoin_vars (inv := fun qNext mE =>
                            mD = mE ∧ qNext.toNat = (if qBv.toNat = 2 then 3 else qBv.toNat + 2))
                          · rintro ⟨rfl, hqNextEq⟩
                            obtain ⟨hqNextPar, hqNextGt, hqNextLe⟩ :=
                              q_smart_scale_q_next_ok hqPar hqLtN hqNextEq
                            wp_unfold
                            exact hBack remNext cNext qNext mD (by omega)
                              ⟨stD, remW2, hwfD, PoolState.Extends.trans hExt0C hExtCD, hmD,
                               hqNextPar, hqNextLe, hcNextRes.imp id
                                fun ⟨zc', hzc'Ne, hremND, hcND, hAllN⟩ =>
                                ⟨zrem2, zc', hzc'Ne, hremND, hcND, fun h => by omega,
                                  fun _ => ⟨hzrem2Pos, by rw [hqNextEq]; exact hnoNext⟩, hAllN⟩⟩
                          · obtain ⟨h2, hne2⟩ := q_smart_scale_q_next_bv hqLtN
                            fbranch hqIs2 hqNe2
                            · wp_unfold; exact hJ 3#64 mD ⟨rfl, h2 hqIs2⟩
                            · wp_unfold; exact hJ (qBv + 2#64) mD ⟨rfl, hne2 hqNe2⟩
                        · fbranch hveNz hve0
                          · have hvePos : 1 ≤ veBv.toNat := by
                              have : veBv.toNat ≠ 0 := fun h0 => hveNz (BitVec.eq_of_toNat_eq h0)
                              omega
                            have hqPrime := q_smart_scale_ve_prime hq2 hvePos hnoSmall hremEq
                            fjoin_vars (inv := fun cIn maxE kExit mK =>
                              ∃ stK remWK, stK.Wf ∧ stC.Extends stK ∧ SM stK remWK mK ∧
                                (cIn = biOom ∨ cIn = cH ∧
                                  SmartStripAll qBv.toNat maxE.toNat dkOf (degNat + 1)))
                            · rintro ⟨stK, remWK, hwfK, hExtCK, hmK, hcKRes⟩
                              have hExtLK := PoolState.Extends.trans hExtLC hExtCK
                              fjoin_vars (inv := fun facH mF1 =>
                                ∃ stF1, stF1.Wf ∧ stK.Extends stF1 ∧ SM stF1 remWK mF1 ∧
                                  (facH = biOom ∨ cIn = cH ∧
                                    BigInt.Denotes stF1 facH
                                      (polyIntPow (qBv.toNat : Int) maxE.toNat) ∧
                                    SmartStripAll qBv.toNat maxE.toNat dkOf (degNat + 1)))
                              · rintro ⟨stF1, hwfF1, hExtKF1, hmF1, hfacRes⟩
                                have hExtCF1 := PoolState.Extends.trans hExtCK hExtKF1
                                have hExtLF1 := PoolState.Extends.trans hExtLK hExtKF1
                                have hJVe := hJ
                                fjoin_vars (inv := fun cNew mF2 =>
                                  ∃ stF2, stF2.Wf ∧ stC.Extends stF2 ∧ SM stF2 remWK mF2 ∧
                                    (cNew = biOom ∨ ∃ zc', zc' ≠ 0 ∧
                                      BigInt.Denotes stF2 rem2H zrem2 ∧
                                      BigInt.Denotes stF2 cNew zc' ∧
                                      SmartDivAll degNat dkOf zrem2 zc'))
                                · rintro ⟨stF2, hwfF2, hExtCF2, hmF2, hcNewRes⟩
                                  wp_unfold; exact hJVe rem2H cNew mF2
                                    ⟨stF2, remWK, hwfF2, hExtCF2, hmF2, hcNewRes⟩
                                · fbranch hfac0 hfacNz
                                  · wp_unfold
                                    exact hJ biOom mF1 ⟨stF1, hwfF1, hExtCF1, hmF1, Or.inl rfl⟩
                                  · obtain ⟨hcEqH, hfacD, hAllStrip⟩ := hfacRes.resolve_left hfacNz
                                    refine q_smart_mul hMul hwfF1
                                      (by rw [hcEqH]; exact BigInt.Denotes.mono hExtLF1 hcD)
                                      hfacD hmF1 (fun cNew stF2 mF2 hwfF2 hExt12 hcNewRes hmF2 => by
                                        have hExtCF2 := PoolState.Extends.trans hExtCF1 hExt12
                                        wp_unfold; exact hJ cNew mF2 ⟨stF2, hwfF2, hExtCF2, hmF2,
                                          hcNewRes.imp id fun hcNewD =>
                                          let ⟨hcn, hda⟩ := q_smart_scale_ve_combine hq2 hzcNe
                                            hqPrime hremEq hAll hAllStrip
                                          ⟨_, hcn, BigInt.Denotes.mono hExtCF2 hrem2D,
                                            hcNewD, hda⟩⟩)
                              · fbranch hcK0 hcKNz
                                · wp_unfold; exact hJ biOom mK
                                    ⟨stK, hwfK, PoolState.Extends.refl stK, hmK, Or.inl rfl⟩
                                · obtain ⟨hcEqH, hAllStrip⟩ := hcKRes.resolve_left hcKNz
                                  have hqK := BigInt.Denotes.mono
                                    (PoolState.Extends.trans hExtBC hExtCK) hqhD
                                  refine q_smart_powBi hPowBi hwfK hqK hmK
                                    (fun facH stF1 mF1 hwfF1 hExtKF1 hfacRes hmF1 => by
                                      wp_unfold; exact hJ facH mF1 ⟨stF1, hwfF1, hExtKF1, hmF1,
                                        hfacRes.imp id fun hfacD => ⟨hcEqH, hfacD, hAllStrip⟩⟩)
                            · have hExitIn := hJ
                              fwhile_vars (μ := fun _ kIn => degNat + 1 - kIn.toNat)
                                (inv := fun maxE kIn mIn =>
                                  ∃ stIn remWIn, stIn.Wf ∧ stC.Extends stIn ∧ SM stIn remWIn mIn ∧
                                    1 ≤ kIn.toNat ∧ kIn.toNat ≤ degNat + 1 ∧
                                    SmartStripAll qBv.toNat maxE.toNat dkOf kIn.toNat)
                              · rintro ⟨stIn, remWIn, hwfIn, hExtCIn, hmIn, hk1, hkLe, hPrefIn⟩
                                have hExt0In := PoolState.Extends.trans hExt0C hExtCIn
                                fbranch hkLeDeg hkGtDeg
                                · fbranch hcInNz hcIn0
                                  · have hkLeD : kIn.toNat ≤ degNat := by
                                      have h1 : kIn.toNat ≤ (BitVec.ofNat 64 P.length - 1#64).toNat
                                        := hkLeDeg
                                      rw [hdegBv] at h1; exact h1
                                    obtain ⟨cP, akH, hldCP, hldAk, hakD⟩ :=
                                      q_smart_scale_read_deg_sub hPlen hdegBv hk1 hkLeD hmIn
                                    wp_unfold; refine ⟨cP, hldCP, akH, hldAk, ?_⟩
                                    refine q_smart_gcd hGcd hwfIn
                                      (BigInt.Denotes.mono hExt0In hlcDen) hakD hmIn
                                      (fun gH stG mG hwfG hExtInG hgRes hmG => ?_)
                                    have hExt0G := PoolState.Extends.trans hExt0In hExtInG
                                    fjoin_vars (inv := fun dkH mD =>
                                      ∃ stD, stD.Wf ∧ stIn.Extends stD ∧ SM stD remWIn mD ∧
                                        (dkH = biOom ∨ BigInt.Denotes stD dkH (dkOf kIn.toNat)))
                                    · rintro ⟨stD, hwfD, hExtInD, hmD, hdkRes⟩
                                      have hExtCD := PoolState.Extends.trans hExtCIn hExtInD
                                      have hqD := BigInt.Denotes.mono
                                        (PoolState.Extends.trans hExtBC hExtCD) hqhD
                                      refine q_smart_strip hStrip hwfD hremNe0 (by omega) hqD
                                        (hdkRes.imp id fun hdkD =>
                                          ⟨dkOf kIn.toNat, q_smart_scale_dk_pos hlcPos, hdkD⟩)
                                        hmD (fun dk2H eBv remWE stE mE hwfE hExtDE hstrDk hmE => ?_)
                                      have hExtCE := PoolState.Extends.trans hExtCD hExtDE
                                      fbranch hdk20 hdk2Nz
                                      · wp_unfold; exact hExitIn biOom maxE kIn mE
                                          ⟨stE, remWE, hwfE, hExtCE, hmE, Or.inl rfl⟩
                                      · obtain ⟨_, zdk2, _, hdkValD, hzdk2Pos, _, hdkEq, hndvdDk2⟩
                                          := hstrDk.resolve_left hdk2Nz
                                        have hdkD0 : BigInt.Denotes stD dkH (dkOf kIn.toNat) :=
                                          hdkRes.resolve_left fun h0 =>
                                            BigInt.Denotes.ne_zero (h0 ▸ hdkValD) rfl
                                        rw [← BigInt.Denotes.eq_unique hdkD0 hdkValD] at hdkEq
                                        let nBv := (eBv + kIn - 1#64) / kIn
                                        have hneedNat := q_smart_scale_ceil_div_toNat
                                          (q_exp_lt_2_34 hdkD0 hzdk2Pos (by omega) hdkEq)
                                          hk1 (by omega)
                                        have hk1Nat := q_bv64_add1_toNat (a := kIn) (by omega)
                                        wp_unfold; rw [wp_let_udiv_eq]
                                        refine ⟨fun h0 => by
                                          have := congrArg BitVec.toNat h0; simp at this; omega, ?_⟩
                                        fjoin_vars (inv := fun maxE' mF =>
                                          mE = mF ∧ maxE.toNat ≤ maxE'.toNat ∧
                                          (eBv.toNat + kIn.toNat - 1) / kIn.toNat ≤ maxE'.toNat)
                                        · rintro ⟨rfl, hgeOld, hgeNew⟩
                                          wp_unfold; exact hBack maxE' (kIn + 1#64) mE (by omega)
                                            ⟨stE, remWE, hwfE, hExtCE, hmE, by omega, by omega,
                                             by rw [hk1Nat]; exact q_smart_scale_in_extend
                                                  hgeOld hgeNew hdkEq hndvdDk2 hPrefIn⟩
                                        · fbranch hgtMax hleMax
                                          · have hgtN : maxE.toNat < nBv.toNat := hgtMax
                                            wp_unfold; exact hJ nBv mE
                                              ⟨rfl, by omega, by rw [hneedNat]; exact Nat.le_refl _⟩
                                          · have hleN : nBv.toNat ≤ maxE.toNat := hleMax
                                            wp_unfold; exact hJ maxE mE
                                              ⟨rfl, Nat.le_refl _, by rw [← hneedNat]; exact hleN⟩
                                    · fbranch hg0 hgNz
                                      · wp_unfold
                                        exact hJ biOom mG ⟨stG, hwfG, hExtInG, hmG, Or.inl rfl⟩
                                      · refine q_smart_divmod_null hDivMod hwfG
                                          (BigInt.Denotes.mono hExt0G hlcDen)
                                          (hgRes.resolve_left hgNz) hmG
                                          (fun dkH stD mD hwfD hExtGD hdkRes hmD => by
                                            wp_unfold; exact hJ dkH mD
                                              ⟨stD, hwfD, PoolState.Extends.trans hExtInG hExtGD,
                                               hmD, hdkRes⟩)
                                  · exact absurd hcIn0 hcNz
                                · have hkEq : kIn.toNat = degNat + 1 := by
                                    have h1 : (BitVec.ofNat 64 P.length - 1#64).toNat < kIn.toNat :=
                                      hkGtDeg
                                    rw [hdegBv] at h1; omega
                                  wp_unfold; exact hExitIn cH maxE kIn mIn
                                    ⟨stIn, remWIn, hwfIn, hExtCIn, hmIn,
                                     Or.inr ⟨rfl, hkEq ▸ hPrefIn⟩⟩
                              · exact hJ 0#64 1#64 mC ⟨stC, remW1, hwfC, PoolState.Extends.refl stC,
                                  hmC, by decide, by change 1 ≤ degNat + 1; omega,
                                  fun _ hj1 hjLt => by change _ < 1 at hjLt; omega⟩
                          · have hzs : zrem = zrem2 := by
                              rw [show veBv.toNat = 0 by rw [hve0]; rfl, polyIntPow, Int.mul_one]
                                at hremEq
                              exact hremEq
                            wp_unfold; exact hJ remH cH mC ⟨stC, remW1, hwfC,
                              PoolState.Extends.refl stC, hmC, Or.inr ⟨zc, hzcNe,
                                hzs ▸ BigInt.Denotes.mono hExtLC hremD,
                                BigInt.Denotes.mono hExtLC hcD, fun j h1 h2 => hzs ▸ hAll j h1 h2⟩⟩
                · fbranch hqh0 hqhNz
                  · wp_unfold; exact hJ biOom mA ⟨stA, hwfA, hExtLA, hmA, Or.inl rfl⟩
                  · have hqhD : BigInt.Denotes stA qh (qBv.toNat : Int) := by
                      rw [← hqInt]; exact hqhRes.resolve_left hqhNz
                    refine q_smart_mul hMul hwfA hqhD hqhD hmA
                      (fun q2H stB mB hwfB hExtAB hq2Res hmB => by
                        wp_unfold; exact hJ q2H mB
                          ⟨stB, hwfB, PoolState.Extends.trans hExtLA hExtAB, hmB,
                           hq2Res.imp id fun hq2D => ⟨BigInt.Denotes.mono hExtAB hqhD, hq2D⟩⟩)
              · wp_unfold; exact hExitL
            · wp_unfold; exact hExitL
          · wp_unfold; exact hExitL
        · exact hJ lcH 3#64 2#64 m1 ⟨st, wRem, hwfSt, PoolState.Extends.refl st,
            by unfold SM SmartMem; dsimp only [R0]; framecalc using hwRem, Or.inl rfl, by decide,
            Or.inr ⟨lc, 1, by decide, hlcDen, BigInt.Denotes.one st, fun _ => rfl,
              fun hpos => ⟨hpos, fun _ hm2 hmLt => by change _ < 2 at hmLt; omega⟩,
              fun k _ _ => ⟨1, by rw [Int.pow_one, Int.one_pow, Int.mul_one]; exact hdkDvdLc k⟩⟩⟩

/-! ## 57. `qqbar_poly_make_monic_scaled_wp` -/

theorem qqbar_poly_make_monic_scaled_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec) :
    ∀ xs m Q X, qqbarPolyMakeMonicScaledSpec xs m Q X →
      Func.wp Γ qqbar_poly_make_monic_scaled.body xs m Q X := by
  rintro ⟨ctxPtr, outPtr, pPtr, scH, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, P, sc, allocOut, allocP, dOut, dP, R,
     hwfSt, hwfAr, hPlen, hscNe, hdsc, hdvdAll, hm, hQ⟩
  dsimp only [Func.wp, qqbar_poly_make_monic_scaled, qqbar_poly_make_monic_scaled_body]
  have hReadsP := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
    (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m))
  obtain ⟨cP, hsP, _, hPnorm, hhsLen, hleP, hltP, hdenP, hldCP, hldLenP, _, hldArrP⟩ := hReadsP
  let degNat : Nat := P.length - 1
  have hdegLt : degNat < P.length := by omega
  have hPlenNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLenP, ?_⟩
  fbranch hle1 hgt1
  · exfalso; rw [hPlenNat] at hle1; change P.length ≤ 1 at hle1; omega
  · obtain ⟨n0, ws0, hws0Len, hmBuf⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
      (by framecalc using hm : (WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ _) m)
    have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      q_flintPolyCtxPtrs_load_arena (by framecalc using hmBuf)
    refine ⟨arenaPtr, hldArena, ?_⟩
    unfold FlintPolyCtxPtrs at hmBuf
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, ws0, dOut, _, hwfAr, by framecalc using hmBuf,
      fun rc ar1 ws1 dOut1 m1 _ hwfAr1 hExtAr hCons hNoRealloc =>
        ⟨fun h1 hwsGe hlenLe _ hm1 => ?_, fun h0 harEq hdEq hm1 => ?_⟩⟩
    · subst h1; dsimp only
      fbranch hfitFail hfitOk
      · exact absurd hfitFail (by decide)
      · have hlenLeN : P.length ≤ ws1.length := by rw [hPlenNat] at hlenLe; exact hlenLe
        obtain ⟨cOut, hn0Le, hws1Lt, hdOut1Eq, hflat1⟩ := q_fmpzPolyBufAt_withDom_unpack
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt outPtr n0 ws1) dOut1 ⋆ _) m1)
        have hdegBv : (BitVec.ofNat 64 P.length - 1#64).toNat = degNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPlenNat]; change 1 ≤ P.length; omega),
            hPlenNat]; rfl
        have hdegEq : (BitVec.ofNat 64 P.length - 1#64) = BitVec.ofNat 64 degNat :=
          BitVec.eq_of_toNat_eq (by rw [hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        let lc := P[degNat]'hdegLt
        have hlcNe0 : lc ≠ 0 := by
          have hlast := zPolyIsNormal_last_ne_zero hPnorm (by cases P <;> simp at hPlen ⊢)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdegLt] at hlast
          exact hlast
        have hReadsP1 := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hflat1 :
          (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m1))
        obtain ⟨cP1, hsP1, _, _, hhs1Len, _, _, hdenP1, hldCP1, _, _, hldArrP1⟩ := hReadsP1
        let lcH1 := hsP1[degNat]'(by omega)
        have hlcDen1 : BigInt.Denotes st lcH1 lc :=
          BigIntListDenotes.getElem hdenP1 degNat (by omega) hdegLt
        have hldLc1 : loadVal m1 i64 (cP1 + (BitVec.ofNat 64 P.length - 1#64) * 8#64) =
            some lcH1 := by rw [hdegEq, q_bv64_mul8]; exact hldArrP1 degNat (by omega)
        have hldPool1 : loadVal m1 i64 ctxPtr = some poolPtr :=
          loadVal_cell64 (by framecalc using hflat1)
        have hldCOut1 : loadVal m1 i64 outPtr = some cOut :=
          loadVal_cell64 (by framecalc using hflat1)
        obtain ⟨hokDeg, ms1⟩ := store_array64 (i := degNat) 3#64 (by omega)
          (by framecalc using hflat1 : (array64 cOut ws1 ⋆ _) m1)
        have hdegAddr8 : (BitVec.ofNat 64 P.length - 1) * (8 : BitVec 64) =
            BitVec.ofNat 64 (8 * degNat) := by
          change (BitVec.ofNat 64 P.length - 1#64) * 8#64 = _; rw [hdegEq, q_bv64_mul8]
        wp_unfold
        refine ⟨poolPtr, hldPool1, cP1, hldCP1, lcH1, hldLc1, cOut, hldCOut1,
          by rw [hdegAddr8]; exact hokDeg, ?_⟩
        let outCoeff (j : Nat) : Int :=
          if j = degNat then 1
          else (P.getD j 0 * polyIntPow sc (degNat - j)).ediv lc
        let Out : FmpzPoly := List.ofFn (fun j : Fin P.length => outCoeff j.val)
        have hOutLen : Out.length = P.length := by simp [Out]
        have hOutGet : ∀ (j : Nat) (hj : j < P.length),
            Out[j]'(by rw [hOutLen]; exact hj) = outCoeff j := fun j hj => by simp [Out]
        have hOutNe : Out ≠ [] := fun h0 => by
          have h := congrArg List.length h0; rw [hOutLen, List.length_nil] at h; omega
        have hOutNorm : zPolyIsNormal Out := by
          apply zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
          rw [hOutLen, q_list_getD_eq_getElem _ _ (by rw [hOutLen]; exact hdegLt),
            hOutGet degNat hdegLt]; simp [outCoeff]
        have hOutLead : zPolyLead Out = 1 := by
          unfold zPolyLead; rw [← hOutNorm]
          have hlastD : ∀ (l : FmpzPoly) (hne : l ≠ []),
              polyLastD l 0 = l[l.length - 1]'(by cases l <;> simp at hne ⊢) := by
            intro l; induction l with
            | nil => intro h; exact absurd rfl h
            | cons _ as ih =>
              intro _; cases as with | nil => rfl | cons _ _ => simpa [polyLastD] using ih (by simp)
          rw [hlastD Out hOutNe]; have h1 := hOutGet degNat hdegLt
          simp only [hOutLen] at *; simpa [outCoeff] using h1
        have hOutCoeffEq : ∀ k, 1 ≤ k → k ≤ degNat → Out.getD (degNat - k) 0 * P.getD degNat 0 =
            P.getD (degNat - k) 0 * polyIntPow sc k := by
          intro k hk1 hkLe
          have hj : degNat - k < P.length := by omega
          rw [q_list_getD_eq_getElem _ _ (by omega), hOutGet _ hj]
          have hne : degNat - k ≠ degNat := by omega
          simp only [outCoeff, hne, ↓reduceIte, show degNat - (degNat - k) = k by omega]
          have hrem := q_int_dvd_iff_emod_zero.mp (hdvdAll k hk1 hkLe)
          have hlcG : P.getD degNat 0 = lc := q_list_getD_eq_getElem _ _ hdegLt
          rw [hlcG] at hrem ⊢
          have hdiv : lc * (P.getD (degNat - k) 0 * polyIntPow sc k).ediv lc +
              (P.getD (degNat - k) 0 * polyIntPow sc k).emod lc =
              P.getD (degNat - k) 0 * polyIntPow sc k := Int.mul_ediv_add_emod _ lc
          rw [hrem, Int.add_zero] at hdiv; rw [Int.mul_comm]; exact hdiv
        have hOutRoot : ∀ z : CComplex,
            evalZPolyC Out (CComplex.cMul (CReal.ofRat (sc : Rat), 0) z) = (0, 0) ↔
            evalZPolyC P z = (0, 0) := by
          intro z; rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex]
          have hev := qqbar_make_monic_scaled_eval hPlen hOutLen
            (by rw [q_list_getD_eq_getElem _ _ (by omega)]
                simpa [outCoeff] using hOutGet degNat hdegLt) hOutCoeffEq z
          have hlcR : CComplex.ofRat (P.getD degNat 0 : Rat) ≠ (0 : CComplex) := fun h0 =>
            q_creal_ofRat_ne_zero (fun hq => by
              have h3 := Rat.intCast_inj.mp hq
              rw [q_list_getD_eq_getElem _ _ hdegLt] at h3; exact hlcNe0 h3) (congrArg Prod.fst h0)
          have hscR : CComplex.ofRat (sc : Rat) ^ degNat ≠ (0 : CComplex) := by
            have hsc1 : CComplex.ofRat (sc : Rat) ≠ (0 : CComplex) := fun h0 =>
              q_creal_ofRat_ne_zero (fun hq => hscNe (Rat.intCast_inj.mp hq)) (congrArg Prod.fst h0)
            clear hev; induction degNat with
            | zero => intro h0; exact q_creal_ofRat_ne_zero (by decide) (congrArg Prod.fst h0)
            | succ t ih => intro h0; rcases CComplex.cMul_eq_zero_iff.mp h0 with h | h
                           · exact hsc1 h
                           · exact ih h
          change evalZPolyComplex Out (CComplex.ofRat (sc : Rat) * z) = (0 : CComplex) ↔
            evalZPolyComplex P z = (0 : CComplex)
          constructor
          · intro h0; rw [h0] at hev
            exact (CComplex.cMul_eq_zero_iff.mp
              (show CComplex.ofRat (sc : Rat) ^ degNat * evalZPolyComplex P z = (0 : CComplex) by
                rw [← hev]; grind)).resolve_left hscR
          · intro h0; rw [h0] at hev
            exact (CComplex.cMul_eq_zero_iff.mp
              (show CComplex.ofRat (P.getD degNat 0 : Rat) *
                  evalZPolyComplex Out (CComplex.ofRat (sc : Rat) * z) = (0 : CComplex) by
                rw [hev]; grind)).resolve_left hlcR
        fwhile_vars (μ := fun _ k => degNat + 1 - k.toNat)
          (inv := fun spow kL mL =>
            ∃ (stL : PoolState) (wsL : List (BitVec 64)) (hwsL : wsL.length = ws1.length),
              stL.Wf ∧ st.Extends stL ∧ 1 ≤ kL.toNat ∧ kL.toNat ≤ degNat + 1 ∧
              BigInt.Denotes stL spow (polyIntPow sc (kL.toNat - 1)) ∧
              (∀ j : Nat, degNat + 1 - kL.toNat ≤ j → ∀ hj : j < P.length,
                BigInt.Denotes stL (wsL[j]'(by omega)) (outCoeff j)) ∧
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
               BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr ar1 ⋆
               cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆
               WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R) mL)
        · rintro ⟨stL, wsL, hwsLLen, hwfL, hExtL, hk1, hkLe, hspowD, hdenTail, hmL⟩
          fbranch hkLeDeg hkGtDeg
          · have hkLeD : kL.toNat ≤ degNat := by
              have h1 : kL.toNat ≤ (BitVec.ofNat 64 P.length - 1#64).toNat := hkLeDeg
              rw [hdegBv] at h1; exact h1
            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
            refine ⟨stL, polyIntPow sc (kL.toNat - 1), sc, _, hwfL, hspowD,
              BigInt.Denotes.mono hExtL hdsc, by framecalc using hmL,
              fun sp1 st1 m2 hwf1 hExtL1 hsp1Res hm2 => ?_⟩
            dsimp only
            have hExt01 := PoolState.Extends.trans hExtL hExtL1
            have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP)
              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtL1 h)
              (by framecalc using hm2 : (WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ _) m2)
            fbranch hsp0 hspNz
            · wp_unfold
              have hctxF := q_fmpzPoly_pack_slot_ctx hwsLLen (by omega) hws1Lt hdOut1Eq
                (by framecalc using hP1 :
                  (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                   BiPool.At poolPtr st1 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                   cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆
                   (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ R)) m2)
              exact (hQ 0#64 st1 ar1 ws1.length dOut1 m2 (Or.inl rfl) hwf1 hExt01 hwfAr1 hExtAr
                hCons (fun h => by
                  obtain ⟨ha, hb, hc⟩ := hNoRealloc (by rw [hPlenNat, hws0Len]; exact h)
                  exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).2 rfl (by framecalc using hctxF)
            · have hsp1D : BigInt.Denotes st1 sp1 (polyIntPow sc kL.toNat) := by
                rcases hsp1Res with h | h
                · exact absurd h hspNz
                · rwa [← q_polyIntPow_succ_right, show kL.toNat - 1 + 1 = kL.toNat by omega] at h
              have hReads2 := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hP1 :
                (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m2))
              obtain ⟨cP2, hsP2, _, _, hhs2Len, _, _, hdenP2, hldCP2, _, _, hldArrP2⟩ := hReads2
              let idx := degNat - kL.toNat
              have hidxLt : idx < P.length := by omega
              have hsubBv : (BitVec.ofNat 64 P.length - 1#64 - kL) = BitVec.ofNat 64 idx := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hdegBv]; exact hkLeD),
                  hdegBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              let akH := hsP2[idx]'(by omega)
              have hakDen : BigInt.Denotes st1 akH (P[idx]'hidxLt) :=
                BigIntListDenotes.getElem hdenP2 idx (by omega) hidxLt
              have hldAk : loadVal m2 i64 (cP2 + (BitVec.ofNat 64 P.length - 1#64 - kL) * 8#64) =
                  some akH := by rw [hsubBv, q_bv64_mul8]; exact hldArrP2 idx (by omega)
              wp_unfold; refine ⟨cP2, hldCP2, akH, hldAk, ?_⟩
              refine wp_join0 (fun m3 =>
                ∃ (st3 : PoolState) (qH : BitVec 64),
                  st3.Wf ∧ st1.Extends st3 ∧
                  BigInt.Denotes st3 qH (outCoeff idx) ∧
                  (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                   BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                   cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                   cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                   array64 cOut (wsL.set idx qH) ⋆
                   WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP ⋆ R) m3)
                (fun _ m3 ⟨st3, qH, hwf3, hExt13, hqD, hm3⟩ => ?_)
                (fun _ hJStep => ?_)
              · have hExt03 := PoolState.Extends.trans hExt01 hExt13
                have hk1Nat : (kL + 1#64).toNat = kL.toNat + 1 := q_bv64_add1_toNat (by omega)
                wp_unfold
                refine hBack sp1 (kL + 1#64) m3 (by omega)
                  ⟨st3, wsL.set idx qH, by simp [hwsLLen], hwf3, hExt03, by omega, by omega,
                   by rw [hk1Nat, Nat.add_sub_cancel]; exact BigInt.Denotes.mono hExt13 hsp1D,
                   fun j hjLo hjHi => ?_, hm3⟩
                rw [hk1Nat] at hjLo
                by_cases hje : j = idx
                · subst hje; simp only [List.getElem_set_self]; exact hqD
                · rw [List.getElem_set_ne (Ne.symm hje)]
                  exact BigInt.Denotes.mono (PoolState.Extends.trans hExtL1 hExt13)
                    (hdenTail j (by omega) hjHi)
              · fbranch hak0 hakNz
                · have hPidx0 : P.getD idx 0 = 0 := by
                    rw [q_list_getD_eq_getElem _ _ hidxLt]
                    exact (BigInt.Denotes.eq_one_iff hakDen).mp hak0
                  have hout0 : outCoeff idx = 0 := by
                    have hne : idx ≠ degNat := by omega
                    unfold outCoeff; simp only [hne, ↓reduceIte, hPidx0, Int.zero_mul]
                    exact Int.zero_ediv lc
                  have hldCOut2 : loadVal m2 i64 outPtr = some cOut :=
                    loadVal_cell64 (by framecalc using hP1)
                  obtain ⟨hokS, ms2⟩ := store_array64 (i := idx) 1#64 (by omega)
                    (by framecalc using hP1 : (array64 cOut wsL ⋆ _) m2)
                  have hidxAddr8 : (BitVec.ofNat 64 P.length - 1 - kL) * (8 : BitVec 64) =
                      BitVec.ofNat 64 (8 * idx) := by
                    change (BitVec.ofNat 64 P.length - 1#64 - kL) * 8#64 = _
                    rw [hsubBv, q_bv64_mul8]
                  wp_unfold; refine ⟨cOut, hldCOut2, by rw [hidxAddr8]; exact hokS, ?_⟩
                  exact hJStep _ ⟨st1, 1#64, hwf1, PoolState.Extends.refl st1,
                    by rw [hout0]; exact BigInt.Denotes.zero st1,
                    by rw [hidxAddr8]; framecalc using ms2⟩
                · refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                  refine ⟨st1, P[idx]'hidxLt, polyIntPow sc kL.toNat, _, hwf1, hakDen, hsp1D,
                    by framecalc using hP1, fun prodH st2 m3 hwf2 hExt12 hprodRes hm3 => ?_⟩
                  dsimp only
                  have hExt02 := PoolState.Extends.trans hExt01 hExt12
                  have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
                    (by framecalc using hm3 : (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m3)
                  fjoin_vars (inv := fun qH m4 =>
                    ∃ st4 : PoolState, st4.Wf ∧ st1.Extends st4 ∧
                      (qH = biOom ∨ BigInt.Denotes st4 qH (outCoeff idx)) ∧
                      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                       BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                       cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                       cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆
                       WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R) m4)
                  · rintro ⟨st4, hwf4, hExt14, hqRes, hm4⟩
                    have hExt04 := PoolState.Extends.trans hExt01 hExt14
                    fbranch hq0 hqNz
                    · wp_unfold
                      have hctxF := q_fmpzPoly_pack_slot_ctx hwsLLen (by omega) hws1Lt hdOut1Eq
                        (by framecalc using hm4 :
                          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                           BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                           cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                           cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆
                           (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ R)) m4)
                      exact (hQ 0#64 st4 ar1 ws1.length dOut1 m4 (Or.inl rfl) hwf4 hExt04 hwfAr1
                        hExtAr hCons (fun h => by
                          obtain ⟨ha, hb, hc⟩ := hNoRealloc (by rw [hPlenNat, hws0Len]; exact h)
                          exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).2 rfl (by framecalc using hctxF)
                    · have hqD : BigInt.Denotes st4 qH (outCoeff idx) := hqRes.resolve_left hqNz
                      have hldCOut4 : loadVal m4 i64 outPtr = some cOut :=
                        loadVal_cell64 (by framecalc using hm4)
                      obtain ⟨hokS, ms4⟩ := store_array64 (i := idx) qH (by omega)
                        (by framecalc using hm4 : (array64 cOut wsL ⋆ _) m4)
                      have hidxAddr8 : (BitVec.ofNat 64 P.length - 1 - kL) * (8 : BitVec 64) =
                          BitVec.ofNat 64 (8 * idx) := by
                        change (BitVec.ofNat 64 P.length - 1#64 - kL) * 8#64 = _
                        rw [hsubBv, q_bv64_mul8]
                      wp_unfold; refine ⟨cOut, hldCOut4, by rw [hidxAddr8]; exact hokS, ?_⟩
                      exact hJStep _ ⟨st4, qH, hwf4, hExt14, hqD,
                        by rw [hidxAddr8]; framecalc using ms4⟩
                  · fbranch hpr0 hprNz
                    · wp_unfold
                      exact hJ biOom m3 ⟨st2, hwf2, hExt12, Or.inl rfl, by framecalc using hP2⟩
                    · have hprD : BigInt.Denotes st2 prodH
                          ((P[idx]'hidxLt) * polyIntPow sc kL.toNat) := hprodRes.resolve_left hprNz
                      refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
                      refine ⟨st2, (P[idx]'hidxLt) * polyIntPow sc kL.toNat, lc, 0#64, _, hwf2,
                        hprD, BigInt.Denotes.mono hExt02 hlcDen1,
                        by rw [q_optCell64_null]; framecalc using hP2,
                        fun qH _ st3 m4 hwf3 hExt23 hqRes hm4 => ?_⟩
                      dsimp only; rw [q_optCell64_null] at hm4
                      have hP3 := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
                        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt23 h)
                        (by framecalc using hm4 :
                          (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m4)
                      wp_unfold
                      refine hJ qH m4 ⟨st3, hwf3, PoolState.Extends.trans hExt12 hExt23, ?_,
                        by framecalc using hP3⟩
                      rcases hqRes with h0 | ⟨_, hqd, _⟩
                      · exact Or.inl h0
                      · right; have hne : idx ≠ degNat := by omega
                        have hget := q_list_getD_eq_getElem P 0 hidxLt
                        unfold outCoeff; simp only [hne, ↓reduceIte, hget,
                          show degNat - idx = kL.toNat by omega]; exact hqd
          · have hkEq : kL.toNat = degNat + 1 := by
              have h1 : (BitVec.ofNat 64 P.length - 1#64).toNat < kL.toNat := hkGtDeg
              rw [hdegBv] at h1; omega
            obtain ⟨hokL, msF⟩ := store_cell64 (BitVec.ofNat 64 P.length)
              (by framecalc using hmL : (cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆ _) mL)
            wp_unfold; refine ⟨hokL, ?_⟩
            have htake : wsL.take P.length ++ wsL.drop P.length = wsL := List.take_append_drop _ _
            have hdenOut : BigIntListDenotes stL (wsL.take P.length) Out := by
              refine BigIntListDenotes.of_getElem (by simp [hOutLen, hwsLLen]; omega)
                fun j _ _ => ?_
              rw [List.getElem_take, hOutGet j (by omega)]
              exact hdenTail j (by omega) (by omega)
            have hpack := q_fmpzPolyAtCap_withDom_pack (P := Out) (hs := wsL.take P.length)
              (tail := wsL.drop P.length) (alloc := ws1.length) hOutNorm
              (by simp [hOutLen, hwsLLen]; omega) (by simp [hwsLLen]; omega) hws1Lt hdenOut
              hdOut1Eq (by rw [htake, hOutLen]; framecalc using msF :
                (cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 Out.length) ⋆
                  cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                  array64 cOut (wsL.take P.length ++ wsL.drop P.length) ⋆ _)
                  (storeMem mL i64 (outPtr + 8#64) (BitVec.ofNat 64 P.length)))
            have hctxF : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stL ar1 ⋆
                WithDom (FmpzPolyAtCap stL outPtr Out ws1.length) dOut1 ⋆
                WithDom (FmpzPolyAtCap stL pPtr P allocP) dP ⋆ R)
                (storeMem mL i64 (outPtr + 8#64) (BitVec.ofNat 64 P.length)) := by
              unfold FlintPolyCtxPtrs; framecalc using hpack
            exact (hQ 1#64 stL ar1 ws1.length dOut1 _ (Or.inr rfl) hwfL hExtL hwfAr1 hExtAr hCons
              (fun h => by
                obtain ⟨ha, hb, hc⟩ := hNoRealloc (by rw [hPlenNat, hws0Len]; exact h)
                exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).1 rfl Out hOutLen hOutLead hOutRoot hctxF
        · exact hJ 3#64 1#64 _ ⟨st, ws1.set degNat 3#64, by simp, hwfSt, PoolState.Extends.refl st,
            by decide, by change 1 ≤ degNat + 1; omega,
            by simp [polyIntPow]; exact BigInt.Denotes.one st,
            fun j hjLo hjHi => by
              change degNat + 1 - 1 ≤ j at hjLo
              have hje : j = degNat := by omega
              subst hje; simp only [List.getElem_set_self, outCoeff, ↓reduceIte]
              exact BigInt.Denotes.one st,
            by rw [hdegAddr8]; framecalc using ms1⟩
    · subst h0; dsimp only
      fbranch hfitFail hfitOk
      · wp_unfold
        have hslot := withDom_mono_pred (P' := FmpzPolySlotCap outPtr allocOut)
          (fun _ hb => ⟨n0, ws0, hws0Len, hb⟩)
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt outPtr n0 ws0) dOut ⋆ _) m1)
        have hctxF : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
            WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆
            WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R) m1 := by
          unfold FlintPolyCtxPtrs; framecalc using hslot
        exact (hQ 0#64 st ar allocOut dOut m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st) hwfAr
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dOut)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hctxF
      · exact absurd rfl hfitOk

/-! ## 58. `qqbar_poly_unscale_wp` -/

theorem qqbar_poly_unscale_wp (Γ : Env)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hMul : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, qqbarPolyUnscaleSpec xs m Q X → Func.wp Γ qqbar_poly_unscale.body xs m Q X := by
  rintro ⟨ctxPtr, outPtr, fPtr, scH, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, F, sc, allocOut, allocF, dOut, dF, R,
     hwfSt, hwfAr, hscNe, hdsc, hm, hQ⟩
  dsimp only [Func.wp, qqbar_poly_unscale, qqbar_poly_unscale_body]
  fbranch hsc1 hscNe1
  · have hscEq1 : sc = 1 := (BigInt.Denotes.eq_three_iff hdsc).mp hsc1
    refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, arenaPtr, st, ar, F, allocOut, allocF, dOut, dF, R, hwfSt, hwfAr, hm,
      fun rc st1 ar1 alloc1 dOut1 m1 h01 hwf1 hExt1 hwfAr1 hExtAr hCons hNoRealloc =>
        ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
    · subst h1; dsimp only; wp_unfold
      have hFnorm : zPolyIsNormal F := by
        unfold FmpzPolyUnaryCapPre at hm
        by_cases heq : outPtr = fPtr
        · simp only [heq, ↓reduceIte] at hm
          obtain ⟨_, _, _, hnorm, _⟩ := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
            (WithDom (FmpzPolyAtCap st fPtr F allocOut) dOut ⋆ _) m))
          exact hnorm
        · simp only [heq, ↓reduceIte] at hm
          obtain ⟨_, _, _, hnorm, _⟩ := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
            (WithDom (FmpzPolyAtCap st fPtr F allocF) dF ⋆ _) m))
          exact hnorm
      refine (hQ 1#64 st1 ar1 alloc1 dOut1 m1 h01 hwf1 hExt1 hwfAr1 hExtAr hCons hNoRealloc).1
        rfl (zPolyPrimitivePart F) (fun hne => zPolyPrimitivePart_ne_nil hFnorm hne)
        (fun z => by
          rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex, hscEq1]
          have h1z : CComplex.cMul (CReal.ofRat ((1 : Int) : Rat), 0) z = z := by
            unfold CComplex.cMul; apply Prod.ext <;> dsimp only
            · change CReal.ofRat 1 * z.1 - 0 * z.2 = z.1; grind
            · change CReal.ofRat 1 * z.2 + 0 * z.1 = z.2; grind
          rw [h1z, zPolyPrimitivePart_root_iff]) hm1
    · subst h0; dsimp only; wp_unfold
      exact (hQ 0#64 st1 ar1 alloc1 dOut1 m1 h01 hwf1 hExt1 hwfAr1 hExtAr hCons hNoRealloc).2
        rfl hm1
  · -- Extract `F`'s header/length and `out`'s buffer via `FmpzPolyUnaryCapPre`
    have hPreSplit :
        zPolyIsNormal F ∧ F.length < 2 ^ 58 ∧
        loadVal m i64 (fPtr + 8#64) = some (BitVec.ofNat 64 F.length) ∧
        ∃ (n0 : Nat) (ws0 : List (BitVec 64)), ws0.length = allocOut ∧
          (outPtr = fPtr → n0 = F.length ∧ F.length ≤ ws0.length ∧
            BigIntListDenotes st (ws0.take F.length) F) ∧
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
           WithDom (FmpzPolyBufAt outPtr n0 ws0) dOut ⋆
           FmpzPolyUnaryCapRest st outPtr fPtr F allocF dF ⋆ R) m := by
      unfold FmpzPolyUnaryCapPre at hm; unfold FmpzPolyUnaryCapRest
      by_cases heq : outPtr = fPtr
      · subst heq; simp only [↓reduceIte] at hm ⊢
        have hF := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
          (WithDom (FmpzPolyAtCap st outPtr F allocOut) dOut ⋆ _) m))
        obtain ⟨cPtr, hs, _, hFnorm, hhsLen, hle, hlt, hden, _, hldLen, _, _⟩ := hF
        obtain ⟨mA, mB, hu, hd, ⟨⟨_, c0, hs0, tail0, hlen0, hal0, hlt0, hden0, hmA⟩, hdomA⟩, hmB⟩ :=
          sep_iff.mp (by framecalc using hm :
            (WithDom (FmpzPolyAtCap st outPtr F allocOut) dOut ⋆
              (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R)) m)
        refine ⟨hFnorm, by omega, hldLen, F.length, hs0 ++ tail0, by simp [hal0],
          fun _ => ⟨rfl, by simp [hlen0], by rw [List.take_left' hlen0]; exact hden0⟩, ?_⟩
        have hbuf : (WithDom (FmpzPolyBufAt outPtr F.length (hs0 ++ tail0)) dOut ⋆
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ R)) m :=
          sep_iff.mpr ⟨mA, mB, hu, hd,
            ⟨⟨c0, by simp [hlen0], by simp [hal0, hlt0], by simpa [hal0] using hmA⟩, hdomA⟩, hmB⟩
        framecalc using hbuf
      · simp only [heq, ↓reduceIte] at hm
        have hF := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
          (WithDom (FmpzPolyAtCap st fPtr F allocF) dF ⋆ _) m))
        obtain ⟨_, _, _, hFnorm, _, hle, hlt, _, _, hldLen, _, _⟩ := hF
        obtain ⟨n0, ws0, hws0Len, hbuf⟩ := q_fmpzPolySlotCap_to_bufAt_withDom
          (by framecalc using hm : (WithDom (FmpzPolySlotCap outPtr allocOut) dOut ⋆ _) m)
        exact ⟨hFnorm, by omega, hldLen, n0, ws0, hws0Len, fun h => absurd h heq, by
          simp only [heq, ↓reduceIte]; framecalc using hbuf⟩
    obtain ⟨hFnorm, hFlt, hldLenF, n0, ws0, hws0Len, hEqPre, hmBuf⟩ := hPreSplit
    have hFlenNat : (BitVec.ofNat 64 F.length).toNat = F.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      q_flintPolyCtxPtrs_load_arena (by framecalc using hmBuf)
    wp_unfold; refine ⟨BitVec.ofNat 64 F.length, hldLenF, arenaPtr, hldArena, ?_⟩
    unfold FlintPolyCtxPtrs at hmBuf
    refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, n0, ws0, dOut, _, hwfAr, by framecalc using hmBuf,
      fun rc ar1 ws1 dOut1 m1 _ hwfAr1 hExtAr hCons hNoRealloc =>
        ⟨fun h1 hwsGe hlenLe htake0 hm1 => ?_, fun h0 harEq hdEq hm1 => ?_⟩⟩
    · subst h1; dsimp only
      fbranch hfitFail hfitOk
      · exact absurd hfitFail (by decide)
      · have hlenLeN : F.length ≤ ws1.length := by rw [hFlenNat] at hlenLe; exact hlenLe
        obtain ⟨cOut, hn0Le, hws1Lt, hdOut1Eq, hflat1⟩ := q_fmpzPolyBufAt_withDom_unpack
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt outPtr n0 ws1) dOut1 ⋆ _) m1)
        have hldPool1 : loadVal m1 i64 ctxPtr = some poolPtr :=
          loadVal_cell64 (by framecalc using hflat1)
        wp_unfold; refine ⟨poolPtr, hldPool1, ?_⟩
        let out0Coeff (j : Nat) : Int := F.getD j 0 * polyIntPow sc j
        let Out0 : FmpzPoly := List.ofFn (fun j : Fin F.length => out0Coeff j.val)
        have hOut0Len : Out0.length = F.length := by simp [Out0]
        have hOut0Get : ∀ (j : Nat) (hj : j < F.length), Out0[j]'(by omega) = out0Coeff j := by
          intro j hj; simp [Out0]
        have hOut0Norm : zPolyIsNormal Out0 := by
          cases hF : F with
          | nil =>
            have h0 : Out0 = [] := List.eq_nil_of_length_eq_zero (by simp [Out0, hF])
            rw [h0]; rfl
          | cons a as =>
            have hFne : F ≠ [] := by rw [hF]; simp
            have hOut0Ne : Out0 ≠ [] := fun h0 => by
              have := congrArg List.length h0; simp [Out0, hF] at this
            apply zPolyIsNormal_of_last_ne_zero (Or.inr ?_)
            have hlastF := zPolyIsNormal_last_ne_zero hFnorm hFne
            have hltL : F.length - 1 < F.length := by rw [hF]; simp
            rw [q_list_getD_eq_getElem _ _ hltL] at hlastF
            rw [hOut0Len, q_list_getD_eq_getElem _ _ (by omega), hOut0Get (F.length - 1) hltL]
            unfold out0Coeff; rw [q_list_getD_eq_getElem _ _ hltL]
            exact Int.mul_ne_zero hlastF (q_polyIntPow_ne_zero hscNe _)
        fwhile_vars (μ := fun _ i => F.length - i.toNat)
          (inv := fun spow iL mL =>
            ∃ (stL : PoolState) (wsL : List (BitVec 64)) (hwsL : wsL.length = ws1.length)
              (hiLe : iL.toNat ≤ F.length),
              stL.Wf ∧ st.Extends stL ∧
              (iL.toNat < F.length → BigInt.Denotes stL spow (polyIntPow sc iL.toNat)) ∧
              (∀ j : Nat, ∀ hj : j < iL.toNat,
                BigInt.Denotes stL (wsL[j]'(by omega)) (out0Coeff j)) ∧
              (outPtr = fPtr → ∀ j : Nat, iL.toNat ≤ j → ∀ hj : j < F.length,
                BigInt.Denotes stL (wsL[j]'(by omega)) (F[j]'hj)) ∧
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
               BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr ar1 ⋆
               cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
               cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆
               FmpzPolyUnaryCapRest stL outPtr fPtr F allocF dF ⋆ R) mL)
        · rintro ⟨stL, wsL, hwsLLen, hiLe, hwfL, hExtL, hspowD, hdenPref, hdenSuf, hmL⟩
          fbranch hiLt hiGe
          · have hiLtN : iL.toNat < F.length := by rw [hFlenNat] at hiLt; exact hiLt
            have hReadFi : ∃ (cF fiH : BitVec 64),
                loadVal mL i64 fPtr = some cF ∧
                loadVal mL i64 (cF + iL * 8#64) = some fiH ∧
                BigInt.Denotes stL fiH (F[iL.toNat]'hiLtN) := by
              by_cases heq : outPtr = fPtr
              · subst heq
                have hldC : loadVal mL i64 outPtr = some cOut :=
                  loadVal_cell64 (by framecalc using hmL)
                have hldI : loadVal mL i64 (cOut + iL * 8#64) =
                    some (wsL[iL.toNat]'(by omega)) := by
                  rw [show (8#64 : BitVec 64) = (8 : BitVec 64) from rfl, q_bv64_var_mul8]
                  exact loadVal_array64 (i := iL.toNat) (by omega)
                    (by framecalc using hmL : (array64 cOut wsL ⋆ _) mL)
                exact ⟨cOut, wsL[iL.toNat]'(by omega), hldC, hldI,
                  hdenSuf rfl iL.toNat (Nat.le_refl _) hiLtN⟩
              · have h0 : (FmpzPolyUnaryCapRest stL outPtr fPtr F allocF dF ⋆
                    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                     BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr ar1 ⋆
                     cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                     cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆ R))
                    mL := by framecalc using hmL
                unfold FmpzPolyUnaryCapRest at h0; simp only [heq, ↓reduceIte] at h0
                obtain ⟨cF, hsF, _, _, hhsFLen, _, _, hdenF, hldCF, _, _, hldArrF⟩ :=
                  fmpzPolyAtCap_reads (withDom_elim h0)
                exact ⟨cF, hsF[iL.toNat]'(by omega), hldCF,
                  by rw [show (8#64 : BitVec 64) = (8 : BitVec 64) from rfl, q_bv64_var_mul8]
                     exact hldArrF iL.toNat (by omega),
                  BigIntListDenotes.getElem hdenF iL.toNat (by omega) hiLtN⟩
            obtain ⟨cF, fiH, hldCF, hldFi, hfiDen⟩ := hReadFi
            fjoin_vars (inv := fun cH m2 =>
              ∃ st2 : PoolState, st2.Wf ∧ stL.Extends st2 ∧
                (cH = biOom ∨ BigInt.Denotes st2 cH (out0Coeff iL.toNat)) ∧
                (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                 BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                 cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                 cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆
                 FmpzPolyUnaryCapRest st2 outPtr fPtr F allocF dF ⋆ R) m2)
            · rintro ⟨st2, hwf2, hExtL2, hcRes, hm2⟩
              have hExt02 := PoolState.Extends.trans hExtL hExtL2
              fbranch hc0 hcNz
              · wp_unfold
                have hctxF := q_fmpzPoly_pack_slot_ctx hwsLLen (by omega) hws1Lt hdOut1Eq
                  (by framecalc using hm2 :
                    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                     BiPool.At poolPtr st2 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                     cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                     cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cOut wsL ⋆
                     (FmpzPolyUnaryCapRest st2 outPtr fPtr F allocF dF ⋆ R)) m2)
                exact (hQ 0#64 st2 ar1 ws1.length dOut1 m2 (Or.inl rfl) hwf2 hExt02 hwfAr1 hExtAr
                  hCons (fun h => by
                    obtain ⟨ha, hb, hc⟩ := hNoRealloc (by rw [hFlenNat, hws0Len]; exact h)
                    exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).2 rfl
                  (by unfold FmpzPolyUnaryCapFail; framecalc using hctxF)
              · have hcD : BigInt.Denotes st2 cH (out0Coeff iL.toNat) := hcRes.resolve_left hcNz
                have hldCOut2 : loadVal m2 i64 outPtr = some cOut :=
                  loadVal_cell64 (by framecalc using hm2)
                obtain ⟨hokS, ms2⟩ := store_array64 (i := iL.toNat) cH (by omega)
                  (by framecalc using hm2 : (array64 cOut wsL ⋆ _) m2)
                wp_unfold; refine ⟨cOut, hldCOut2, by rw [q_bv64_var_mul8]; exact hokS, ?_⟩
                have hi1Nat : (iL + 1#64).toNat = iL.toNat + 1 := q_bv64_add1_toNat (by omega)
                fjoin_vars (inv := fun spNext m3 =>
                  ∃ st3 : PoolState, st3.Wf ∧ st2.Extends st3 ∧
                    (iL.toNat + 1 < F.length →
                      BigInt.Denotes st3 spNext (polyIntPow sc (iL.toNat + 1))) ∧
                    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                     BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                     cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                     cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                     array64 cOut (wsL.set iL.toNat cH) ⋆
                     FmpzPolyUnaryCapRest st3 outPtr fPtr F allocF dF ⋆ R) m3)
                · rintro ⟨st3, hwf3, hExt23, hspNextD, hm3⟩
                  have hExtL3 := PoolState.Extends.trans hExtL2 hExt23
                  have hExt03 := PoolState.Extends.trans hExt02 hExt23
                  wp_unfold
                  refine hBack _ (iL + 1#64) m3 (by omega)
                    ⟨st3, wsL.set iL.toNat cH, by simp [hwsLLen], by omega, hwf3, hExt03,
                     by rw [hi1Nat]; exact hspNextD,
                     fun j hj => ?_, fun hEq j hjLo hjHi => ?_, hm3⟩
                  · rw [hi1Nat] at hj
                    by_cases hji : j = iL.toNat
                    · subst hji; simp only [List.getElem_set_self]
                      exact BigInt.Denotes.mono hExt23 hcD
                    · rw [List.getElem_set_ne (Ne.symm hji)]
                      exact BigInt.Denotes.mono hExtL3 (hdenPref j (by omega))
                  · rw [hi1Nat] at hjLo
                    rw [List.getElem_set_ne (by omega)]
                    exact BigInt.Denotes.mono hExtL3 (hdenSuf hEq j (by omega) hjHi)
                · fbranch hi1Lt hi1Ge
                  · have hi1LtN : iL.toNat + 1 < F.length := by
                      have h1 : (iL + 1#64).toNat < (BitVec.ofNat 64 F.length).toNat := hi1Lt
                      rw [hi1Nat, hFlenNat] at h1; exact h1
                    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, polyIntPow sc iL.toNat, sc, _, hwf2,
                      BigInt.Denotes.mono hExtL2 (hspowD hiLtN), BigInt.Denotes.mono hExt02 hdsc,
                      by rw [q_bv64_var_mul8]; framecalc using ms2,
                      fun sp3 st3 m3 hwf3 hExt23 hsp3Res hm3 => ?_⟩
                    dsimp only
                    have hExt03 := PoolState.Extends.trans hExt02 hExt23
                    have hRest3 := sep_mono (P' := FmpzPolyUnaryCapRest st3 outPtr fPtr F allocF dF)
                      (fun _ h => FmpzPolyUnaryCapRest.monoQ hExt23 h)
                      (by framecalc using hm3 :
                        (FmpzPolyUnaryCapRest st2 outPtr fPtr F allocF dF ⋆ _) m3)
                    fbranch hsp30 hsp3Nz
                    · wp_unfold
                      have hctxF := q_fmpzPoly_pack_slot_ctx (ws := wsL.set iL.toNat cH)
                        (by simp [hwsLLen]) (by omega) hws1Lt hdOut1Eq
                        (by framecalc using hRest3 :
                          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆
                           BiPool.At poolPtr st3 ⋆ FlintArenaAt arenaPtr ar1 ⋆
                           cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆
                           cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                           array64 cOut (wsL.set iL.toNat cH) ⋆
                           (FmpzPolyUnaryCapRest st3 outPtr fPtr F allocF dF ⋆ R)) m3)
                      exact (hQ 0#64 st3 ar1 ws1.length dOut1 m3 (Or.inl rfl) hwf3 hExt03 hwfAr1
                        hExtAr hCons (fun h => by
                          obtain ⟨ha, hb, hc⟩ := hNoRealloc (by rw [hFlenNat, hws0Len]; exact h)
                          exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).2 rfl
                        (by unfold FmpzPolyUnaryCapFail; framecalc using hctxF)
                    · wp_unfold
                      have hsp3D : BigInt.Denotes st3 sp3 (polyIntPow sc (iL.toNat + 1)) := by
                        rcases hsp3Res with h | h
                        · exact absurd h hsp3Nz
                        · rwa [← q_polyIntPow_succ_right] at h
                      exact hJ sp3 m3 ⟨st3, hwf3, hExt23, fun _ => hsp3D, by framecalc using hRest3⟩
                  · have hi1GeN : F.length ≤ iL.toNat + 1 := by
                      have h1 : (BitVec.ofNat 64 F.length).toNat ≤ (iL + 1#64).toNat := hi1Ge
                      rw [hi1Nat, hFlenNat] at h1; exact h1
                    wp_unfold
                    exact hJ spow _ ⟨st2, hwf2, PoolState.Extends.refl st2, fun h => by omega,
                      by rw [q_bv64_var_mul8]; framecalc using ms2⟩
            · wp_unfold; refine ⟨cF, hldCF, fiH, hldFi, ?_⟩
              fbranch hfi0 hfiNz
              · have hF0 : F.getD iL.toNat 0 = 0 := by
                  rw [q_list_getD_eq_getElem _ _ hiLtN]
                  exact (BigInt.Denotes.eq_one_iff hfiDen).mp hfi0
                exact hJ 1#64 mL ⟨stL, hwfL, PoolState.Extends.refl stL, Or.inr
                  (by unfold out0Coeff; rw [hF0, Int.zero_mul]; exact BigInt.Denotes.zero stL), hmL⟩
              · refine ⟨cF, hldCF, fiH, hldFi, ?_⟩
                refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                refine ⟨stL, F[iL.toNat]'hiLtN, polyIntPow sc iL.toNat, _, hwfL, hfiDen,
                  hspowD hiLtN, by framecalc using hmL, fun cH st2 m2 hwf2 hExtL2 hcRes hm2 => ?_⟩
                dsimp only
                have hRest2 := sep_mono (P' := FmpzPolyUnaryCapRest st2 outPtr fPtr F allocF dF)
                  (fun _ h => FmpzPolyUnaryCapRest.monoQ hExtL2 h)
                  (by framecalc using hm2 :
                    (FmpzPolyUnaryCapRest stL outPtr fPtr F allocF dF ⋆ _) m2)
                wp_unfold
                refine hJ cH m2 ⟨st2, hwf2, hExtL2, ?_, by framecalc using hRest2⟩
                rcases hcRes with h0 | hD
                · exact Or.inl h0
                · right; unfold out0Coeff; rw [q_list_getD_eq_getElem _ _ hiLtN]; exact hD
          · -- Loop exit: `iL = len`, set `out->length = len`, call `primitive_part`
            have hiEq : iL.toNat = F.length := by rw [hFlenNat] at hiGe; omega
            obtain ⟨hokL, msF⟩ := store_cell64 (BitVec.ofNat 64 F.length)
              (by framecalc using hmL : (cell64 (outPtr + 8#64) (BitVec.ofNat 64 n0) ⋆ _) mL)
            wp_unfold; refine ⟨hokL, ?_⟩
            have htake : wsL.take F.length ++ wsL.drop F.length = wsL := List.take_append_drop _ _
            have hdenOut0 : BigIntListDenotes stL (wsL.take F.length) Out0 := by
              refine BigIntListDenotes.of_getElem (by simp [hOut0Len, hwsLLen]; omega)
                fun j _ _ => ?_
              rw [List.getElem_take, hOut0Get j (by omega)]
              exact hdenPref j (by omega)
            have hpack := q_fmpzPolyAtCap_withDom_pack (P := Out0) (hs := wsL.take F.length)
              (tail := wsL.drop F.length) (alloc := ws1.length) hOut0Norm
              (by simp [hOut0Len, hwsLLen]; omega) (by simp [hwsLLen]; omega) hws1Lt hdenOut0
              hdOut1Eq (by rw [htake, hOut0Len]; framecalc using msF :
                (cell64 outPtr cOut ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 Out0.length) ⋆
                  cell64 (outPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
                  array64 cOut (wsL.take F.length ++ wsL.drop F.length) ⋆ _)
                  (storeMem mL i64 (outPtr + 8#64) (BitVec.ofNat 64 F.length)))
            refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, stL, ar1, Out0, ws1.length, ws1.length, dOut1, dOut1, _,
              hwfL, hwfAr1, by
                unfold FlintPolyCtxPtrs FmpzPolyUnaryCapPre; simp only [↓reduceIte]
                framecalc using hpack,
              fun rcP stP arP allocP' dOutP mP h01 hwfP hExtLP hwfArP hExtArP hConsP hNoReallocP =>
                ⟨fun h1 hmP => ?_, fun h0 hmP => ?_⟩⟩
            · subst h1; dsimp only; wp_unfold
              have hNoR := hNoReallocP (by rw [hOut0Len]; exact hlenLeN)
              obtain ⟨hA, hB, hC⟩ := hNoR; rw [hA, hB, hC] at hmP
              have hExt0P := PoolState.Extends.trans hExtL hExtLP
              have hRestP := sep_mono (P' := FmpzPolyUnaryCapRest stP outPtr fPtr F allocF dF)
                (fun _ h => FmpzPolyUnaryCapRest.monoQ hExtLP h)
                (by framecalc using hmP : (FmpzPolyUnaryCapRest stL outPtr fPtr F allocF dF ⋆ _) mP)
              have hInP := q_polyUnaryPost_inplace (by framecalc using hRestP :
                (FmpzPolyUnaryCapPost stP outPtr outPtr Out0 (zPolyPrimitivePart Out0)
                  ws1.length ws1.length dOut1 dOut1 ⋆ _) mP)
              have hPostF : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stP ar1 ⋆
                  FmpzPolyUnaryCapPost stP outPtr fPtr F (zPolyPrimitivePart Out0)
                    ws1.length allocF dOut1 dF ⋆ R) mP := by
                unfold FmpzPolyUnaryCapPost; framecalc using hInP
              refine (hQ 1#64 stP ar1 ws1.length dOut1 mP h01 hwfP hExt0P hwfAr1 hExtAr hCons
                (fun h => by
                  obtain ⟨ha, hb, hc⟩ := hNoRealloc (by rw [hFlenNat, hws0Len]; exact h)
                  exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).1 rfl (zPolyPrimitivePart Out0)
                (fun hFne => zPolyPrimitivePart_ne_nil hOut0Norm
                  (fun h0 => hFne (List.eq_nil_of_length_eq_zero (by rw [← hOut0Len, h0]; rfl))))
                (fun z => by
                  rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex,
                    zPolyPrimitivePart_root_iff]
                  rw [qqbar_poly_unscale_eval hOut0Len (fun i hi => by
                    rw [q_list_getD_eq_getElem _ _ (by rw [hOut0Len]; exact hi), hOut0Get i hi]) z]
                  rfl) hPostF
            · subst h0; dsimp only; wp_unfold
              have hNoR := hNoReallocP (by rw [hOut0Len]; exact hlenLeN)
              obtain ⟨hA, hB, hC⟩ := hNoR; rw [hA, hB, hC] at hmP
              have hExt0P := PoolState.Extends.trans hExtL hExtLP
              have hRestP := sep_mono (P' := FmpzPolyUnaryCapRest stP outPtr fPtr F allocF dF)
                (fun _ h => FmpzPolyUnaryCapRest.monoQ hExtLP h)
                (by framecalc using hmP : (FmpzPolyUnaryCapRest stL outPtr fPtr F allocF dF ⋆ _) mP)
              have hInP := q_polyUnaryFail_inplace (by framecalc using hRestP :
                (FmpzPolyUnaryCapFail stP outPtr outPtr Out0
                  ws1.length ws1.length dOut1 dOut1 ⋆ _) mP)
              have hFailF : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stP ar1 ⋆
                  FmpzPolyUnaryCapFail stP outPtr fPtr F ws1.length allocF dOut1 dF ⋆ R) mP := by
                unfold FmpzPolyUnaryCapFail; framecalc using hInP
              exact (hQ 0#64 stP ar1 ws1.length dOut1 mP h01 hwfP hExt0P hwfAr1 hExtAr hCons
                (fun h => by
                  obtain ⟨ha, hb, hc⟩ := hNoRealloc (by rw [hFlenNat, hws0Len]; exact h)
                  exact ⟨ha, hb, by rw [hc, hws0Len]⟩)).2 rfl hFailF
        · exact hJ biOne 0#64 m1 ⟨st, ws1, rfl, Nat.zero_le _, hwfSt, PoolState.Extends.refl st,
            fun _ => by simp [polyIntPow]; exact BigInt.Denotes.one st,
            fun _ hj => by exfalso; change _ < 0 at hj; omega,
            fun hEq j _ hjLt => by
              obtain ⟨hn0Eq, hFle0, hden0⟩ := hEqPre hEq
              rw [hn0Eq] at htake0
              have hwEq : ws1[j]'(by omega) = ws0[j]'(by omega) := by
                have h1 := congrArg (fun l => l[j]?) htake0
                rw [List.getElem?_take_of_lt hjLt, List.getElem?_take_of_lt hjLt,
                  List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
                exact Option.some.inj h1
              rw [hwEq]
              have h2 := BigIntListDenotes.getElem hden0 j (by simp; omega) hjLt
              simpa [List.getElem_take] using h2,
            by framecalc using hflat1⟩
    · subst h0; dsimp only
      fbranch hfitFail hfitOk
      · wp_unfold
        have hslot := withDom_mono_pred (P' := FmpzPolySlotCap outPtr allocOut)
          (fun _ hb => ⟨n0, ws0, hws0Len, hb⟩)
          (by framecalc using hm1 : (WithDom (FmpzPolyBufAt outPtr n0 ws0) dOut ⋆ _) m1)
        have hFail : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
            FmpzPolyUnaryCapFail st outPtr fPtr F allocOut allocF dOut dF ⋆ R) m1 := by
          unfold FlintPolyCtxPtrs FmpzPolyUnaryCapFail; framecalc using hslot
        exact (hQ 0#64 st ar allocOut dOut m1 (Or.inl rfl) hwfSt (PoolState.Extends.refl st) hwfAr
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dOut)
          (fun _ => ⟨rfl, rfl, rfl⟩)).2 rfl hFail
      · exact absurd rfl hfitOk

/-! ## 59. `qqbar_rz_to_rad_wp` -/

theorem qqbar_rz_to_rad_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpec)
    (hDeriv : Γ.Has "fmpz_poly_derivative" fmpzPolyDerivativeCapSpec)
    (hGcd : Γ.Has "fmpz_poly_gcd" fmpzPolyGcdCapSpec)
    (hDivexact : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hPrim : Γ.Has "fmpz_poly_primitive_part" fmpzPolyPrimitivePartCapSpec) :
    ∀ xs m Q X, qqbarRzToRadSpec xs m Q X → Func.wp Γ qqbar_rz_to_rad.body xs m Q X := by
  rintro ⟨ctxPtr, radPtr, rzPtr, ⟨⟩⟩ m Q X
    ⟨poolPtr, arenaPtr, st, ar, Rz, allocRad, allocRz, dRad, dRz, R,
     hwfSt, hwfAr, hRzNe, hRzLeRad, hm, hQ⟩
  dsimp only [Func.wp, qqbar_rz_to_rad, qqbar_rz_to_rad_body]
  have hReadsRz := fmpzPolyAtCap_reads (withDom_elim (by framecalc using hm :
    (WithDom (FmpzPolyAtCap st rzPtr Rz allocRz) dRz ⋆ _) m))
  obtain ⟨_, _, _, hRznorm, _, hleRz, hltRz, _, _, hldLenRz, _, _⟩ := hReadsRz
  have hRzPos : 1 ≤ Rz.length := by cases Rz with | nil => exact absurd rfl hRzNe | cons _ _ => simp
  have hRzLenNat : (BitVec.ofNat 64 Rz.length).toNat = Rz.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmEnt := q_polyCtx_enter_frame (by framecalc using hm :
    (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  let ar0 : ArenaState := ar.clearRetired
  have hwf0 : ar0.Wf := hwfAr
  have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
    q_flintPolyCtxPtrs_load_arena (by framecalc using hmEnt)
  have hldTop : loadVal m i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) := by
    unfold FlintPolyCtxPtrs at hmEnt
    simpa [ar0, ArenaState.clearRetired] using
      q_flintArenaAt_load_top_s (by framecalc using hmEnt : (FlintArenaAt arenaPtr ar0 ⋆ _) m)
  wp_unfold; refine ⟨arenaPtr, hldArena, BitVec.ofNat 64 Rz.length, hldLenRz,
    BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  unfold FlintPolyCtxPtrs at hmEnt
  -- Alloc `dp`
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar0, _, hwf0, by rw [hRzLenNat]; omega, by framecalc using hmEnt,
    fun dpPtr ar1 m1 hwf1 hExt01 hdpRes => ?_⟩
  dsimp only
  -- Alloc `gg`
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  have hcEq : (if (BitVec.ofNat 64 Rz.length).toNat = 0 then 1
      else (BitVec.ofNat 64 Rz.length).toNat) = Rz.length := by
    rw [hRzLenNat]; simp [show Rz.length ≠ 0 by omega]
  rw [hcEq] at hdpRes
  obtain ⟨dDp, P1, hCons01, hP1Ok, hP1Dom, hm1P⟩ := q_allocZp_to_opt hdpRes
  refine ⟨ar1, _, hwf1, by rw [hRzLenNat]; omega, by framecalc using hm1P,
    fun ggPtr ar2 m2 hwf2 hExt12 hggRes => ?_⟩
  dsimp only
  have hExt02 := ArenaState.Extends.trans hExt01 hExt12
  -- Shared release join right before `arena->top = saved_top; return ok;`
  fjoin_vars (inv := fun ok mF =>
    ∃ (stF : PoolState) (dDead : BitVec 64 → Prop),
      (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
      ar0.Conserves ar2 (fun _ => False) dDead ∧
      (ok = 1#64 → ∃ Rad : FmpzPoly, Rad ≠ [] ∧
        (∀ z : CComplex, evalZPolyC Rad z = (0, 0) ↔ evalZPolyC Rz z = (0, 0)) ∧
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF ar2 ⋆
         WithDom (FmpzPolyAtCap stF radPtr Rad allocRad) dRad ⋆
         WithDom (FmpzPolyAtCap stF rzPtr Rz allocRz) dRz ⋆
         MemDom dDead ⋆ MemDom ar.retired ⋆ R) mF) ∧
      (ok = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF ar2 ⋆
         WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
         WithDom (FmpzPolyAtCap stF rzPtr Rz allocRz) dRz ⋆
         MemDom dDead ⋆ MemDom ar.retired ⋆ R) mF))
  · rintro ⟨stF, dDead, hok01, hwfF, hExtF, hCons02, hOk1, hOk0⟩
    have hcov : ∀ k, (dDead k ∨ ar2.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) k := by
      intro k; have hk := hCons02 k
      simp only [ArenaState.Delta, ar0, ArenaState.clearRetired, false_or] at hk; exact hk
    have hRel := fun {R' : Mem 64 → Prop} (hM : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF ar2 ⋆
        MemDom dDead ⋆ MemDom ar.retired ⋆ R') mF) =>
      q_polyCtx_release_frame (ar0 := ar) hwf2
        (by simpa [ar0, ArenaState.clearRetired] using hExt02.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExt02.2.1)
        (by simpa [ar0, ArenaState.clearRetired] using hExt02.2.2) hcov hM
    rcases hok01 with rfl | rfl
    · have hmF := hOk0 rfl
      obtain ⟨hokRel, hmRel⟩ := hRel (by framecalc using hmF)
      wp_unfold; exact ⟨hokRel, (hQ 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl
        (by framecalc using hmRel)⟩
    · obtain ⟨Rad, hRadNe, hRadIff, hmF⟩ := hOk1 rfl
      obtain ⟨hokRel, hmRel⟩ := hRel (by framecalc using hmF)
      wp_unfold; exact ⟨hokRel, (hQ 1#64 stF _ (Or.inr rfl) hwfF hExtF).1 rfl Rad hRadNe hRadIff
        (by framecalc using hmRel)⟩
  · have hExit := hJ
    rw [hcEq] at hggRes
    obtain ⟨dGg, P2, hCons12, hP2Ok, hP2Dom, hm2P⟩ := q_allocZp_to_opt hggRes
    have hCons02 : ar0.Conserves ar2 (fun _ => False) (fun k => dDp k ∨ dGg k) :=
      ArenaState.Conserves.trans hExt01 hExt12 hwf2 hCons01
        (ArenaState.Conserves.congr (fun k => by simp) (fun _ => Iff.rfl)
          (ArenaState.Conserves.or_left hCons12))
    have hggOk : ggPtr ≠ 0#64 → ∃ ws2 : List (BitVec 64), ws2.length = Rz.length ∧
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar2 ⋆ P1 ⋆
         WithDom (FmpzPolyBufAt ggPtr 0 ws2) dGg ⋆ WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
         WithDom (FmpzPolyAtCap st rzPtr Rz allocRz) dRz ⋆ MemDom ar.retired ⋆ R) m2 := by
      intro hne; obtain ⟨ws2, hws2, hEqP2⟩ := hP2Ok hne; subst hEqP2
      exact ⟨ws2, hws2, by unfold FlintPolyCtxPtrs; framecalc using hm2P⟩
    have hggFail : ggPtr = 0#64 →
        (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar2 ⋆ P1 ⋆ MemDom dGg ⋆
         WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
         WithDom (FmpzPolyAtCap st rzPtr Rz allocRz) dRz ⋆ MemDom ar.retired ⋆ R) m2 := by
      intro _; have h2 := sep_mono (P' := MemDom dGg) hP2Dom (by framecalc using hm2P : (P2 ⋆ _) m2)
      unfold FlintPolyCtxPtrs; framecalc using h2
    have hFailZero := fun (stF : PoolState) (mF : Mem 64) (hwfF : stF.Wf) (hExtF : st.Extends stF)
        (hmF : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr stF ar2 ⋆
          WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆
          WithDom (FmpzPolyAtCap stF rzPtr Rz allocRz) dRz ⋆
          MemDom (fun k => dDp k ∨ dGg k) ⋆ MemDom ar.retired ⋆ R) mF) =>
      hExit 0#64 mF ⟨stF, fun k => dDp k ∨ dGg k, Or.inl rfl, hwfF, hExtF, hCons02,
        fun h => absurd h (by decide), fun _ => hmF⟩
    fbranch hdpNz hdpZ
    · obtain ⟨ws1, hws1Len, rfl⟩ := hP1Ok hdpNz
      fbranch hggNz hggZ
      · obtain ⟨ws2, hws2Len, hm2⟩ := hggOk hggNz
        have hdpSlot := withDom_mono_pred (P' := FmpzPolySlotCap dpPtr ws1.length)
          (fun _ h => fmpzPolyBufAt_to_slotCap h)
          (by framecalc using hm2 : (WithDom (FmpzPolyBufAt dpPtr 0 ws1) dDp ⋆ _) m2)
        have hggSlot := withDom_mono_pred (P' := FmpzPolySlotCap ggPtr ws2.length)
          (fun _ h => fmpzPolyBufAt_to_slotCap h)
          (by framecalc using hdpSlot : (WithDom (FmpzPolyBufAt ggPtr 0 ws2) dGg ⋆ _) m2)
        rw [hws1Len, hws2Len] at hggSlot
        -- `dp ≠ rz` (from disjointness)
        have hdpNeRz : dpPtr ≠ rzPtr := by
          intro hEq; subst hEq
          have h1 := withDom_elim (by framecalc using hggSlot :
            (WithDom (FmpzPolySlotCap dpPtr Rz.length) dDp ⋆ _) m2)
          have h2 := withDom_elim (by framecalc using h1 :
            (WithDom (FmpzPolyAtCap st dpPtr Rz allocRz) dRz ⋆ _) m2)
          obtain ⟨c1, _, _, _, _, _, hu1⟩ := fmpzPolySlotCap_unpack
            (by framecalc using h2 : (FmpzPolySlotCap dpPtr Rz.length ⋆ _) m2)
          obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
            (by framecalc using hu1 : (FmpzPolyAtCap st dpPtr Rz allocRz ⋆ _) m2)
          exact cell64_sep_ne
            (by framecalc using hu2 : (cell64 dpPtr c1 ⋆ cell64 dpPtr c2 ⋆ _) m2) rfl
        have hPreD : (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar2 ⋆
            FmpzPolyUnaryCapPre st dpPtr rzPtr Rz Rz.length allocRz dDp dRz ⋆
            (WithDom (FmpzPolySlotCap ggPtr Rz.length) dGg ⋆
             WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆ MemDom ar.retired ⋆ R)) m2 := by
          unfold FmpzPolyUnaryCapPre; simp only [hdpNeRz, ↓reduceIte]; framecalc using hggSlot
        -- Call 1: `fmpz_poly_derivative(ctx, dp, rz)`
        refine wp_call_spec hDeriv ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, st, ar2, Rz, Rz.length, allocRz, dDp, dRz, _,
          hwfSt, hwf2, hPreD,
          fun rcD st3 ar3 allocD' dDp' m3 _ hwf3 hExt03 hwfAr3 hExt23 hCons23 hNoR3 =>
            ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩⟩
        · subst h1; dsimp only
          obtain ⟨har3, hdDp', hallocD⟩ := hNoR3 (by omega)
          rw [har3, hdDp', hallocD] at hm3
          unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm3
          simp only [hdpNeRz, ↓reduceIte] at hm3
          fbranch hdOk hdFail
          · -- Call 2: `fmpz_poly_gcd(ctx, gg, rz, dp)`
            have hggNeRz : ggPtr ≠ rzPtr := by
              intro hEq; subst hEq
              have h1 := withDom_elim (by framecalc using hm3 :
                (WithDom (FmpzPolySlotCap ggPtr Rz.length) dGg ⋆ _) m3)
              have h2 := withDom_elim (by framecalc using h1 :
                (WithDom (FmpzPolyAtCap st3 ggPtr Rz allocRz) dRz ⋆ _) m3)
              obtain ⟨c1, _, _, _, _, _, hu1⟩ := fmpzPolySlotCap_unpack
                (by framecalc using h2 : (FmpzPolySlotCap ggPtr Rz.length ⋆ _) m3)
              obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
                (by framecalc using hu1 : (FmpzPolyAtCap st3 ggPtr Rz allocRz ⋆ _) m3)
              exact cell64_sep_ne
                (by framecalc using hu2 : (cell64 ggPtr c1 ⋆ cell64 ggPtr c2 ⋆ _) m3) rfl
            have hggNeDp : ggPtr ≠ dpPtr := by
              intro hEq; subst hEq
              have h1 := withDom_elim (by framecalc using hm3 :
                (WithDom (FmpzPolySlotCap ggPtr Rz.length) dGg ⋆ _) m3)
              have h2 := withDom_elim (by framecalc using h1 :
                (WithDom (FmpzPolyAtCap st3 ggPtr (zPolyDeriv Rz) Rz.length) dDp ⋆ _) m3)
              obtain ⟨c1, _, _, _, _, _, hu1⟩ := fmpzPolySlotCap_unpack
                (by framecalc using h2 : (FmpzPolySlotCap ggPtr Rz.length ⋆ _) m3)
              obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
                (by framecalc using hu1 :
                  (FmpzPolyAtCap st3 ggPtr (zPolyDeriv Rz) Rz.length ⋆ _) m3)
              exact cell64_sep_ne
                (by framecalc using hu2 : (cell64 ggPtr c1 ⋆ cell64 ggPtr c2 ⋆ _) m3) rfl
            have hrzNeDp : rzPtr ≠ dpPtr := Ne.symm hdpNeRz
            refine wp_call_spec hGcd ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, st3, ar2, Rz, zPolyDeriv Rz, Rz.length, allocRz, Rz.length,
              dGg, dRz, dDp, _, hwf3, hwf2, by
                unfold FmpzPolyBinCapPre; simp only [hggNeRz, hggNeDp, hrzNeDp, ↓reduceIte]
                framecalc using hm3,
              fun rcG st4 ar4 allocG' dGg' m4 _ hwf4 hExt34 hwfAr4 hExt24 hCons24 hNoR4 =>
                ⟨fun h1 G hGisGcd hm4 => ?_, fun h0 hm4 => ?_⟩⟩
            · subst h1; dsimp only
              have hNeedLeG : (if Rz = [] then (zPolyDeriv Rz).length
                  else if zPolyDeriv Rz = [] then Rz.length
                  else min Rz.length (zPolyDeriv Rz).length) ≤ Rz.length := by
                simp only [hRzNe, ↓reduceIte]; split <;> omega
              obtain ⟨hA4, hB4, hC4⟩ := hNoR4 hNeedLeG; rw [hA4, hB4, hC4] at hm4
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm4
              simp only [hggNeRz, hggNeDp, hrzNeDp, ↓reduceIte] at hm4
              fbranch hgOk hgFail
              · -- Call 3: `fmpz_poly_divexact(ctx, rad, rz, gg)`
                have hradNeRz : radPtr ≠ rzPtr := by
                  intro hEq; subst hEq
                  have h1 := withDom_elim (by framecalc using hm4 :
                    (WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆ _) m4)
                  have h2 := withDom_elim (by framecalc using h1 :
                    (WithDom (FmpzPolyAtCap st4 radPtr Rz allocRz) dRz ⋆ _) m4)
                  obtain ⟨c1, _, _, _, _, _, hu1⟩ := fmpzPolySlotCap_unpack
                    (by framecalc using h2 : (FmpzPolySlotCap radPtr allocRad ⋆ _) m4)
                  obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
                    (by framecalc using hu1 : (FmpzPolyAtCap st4 radPtr Rz allocRz ⋆ _) m4)
                  exact cell64_sep_ne
                    (by framecalc using hu2 : (cell64 radPtr c1 ⋆ cell64 radPtr c2 ⋆ _) m4) rfl
                have hradNeGg : radPtr ≠ ggPtr := by
                  intro hEq; subst hEq
                  have h1 := withDom_elim (by framecalc using hm4 :
                    (WithDom (FmpzPolySlotCap radPtr allocRad) dRad ⋆ _) m4)
                  have h2 := withDom_elim (by framecalc using h1 :
                    (WithDom (FmpzPolyAtCap st4 radPtr G Rz.length) dGg ⋆ _) m4)
                  obtain ⟨c1, _, _, _, _, _, hu1⟩ := fmpzPolySlotCap_unpack
                    (by framecalc using h2 : (FmpzPolySlotCap radPtr allocRad ⋆ _) m4)
                  obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
                    (by framecalc using hu1 : (FmpzPolyAtCap st4 radPtr G Rz.length ⋆ _) m4)
                  exact cell64_sep_ne
                    (by framecalc using hu2 : (cell64 radPtr c1 ⋆ cell64 radPtr c2 ⋆ _) m4) rfl
                have hrzNeGg : rzPtr ≠ ggPtr := Ne.symm hggNeRz
                refine wp_call_spec hDivexact ?_; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, arenaPtr, st4, ar2, Rz, G, allocRad, allocRz, Rz.length,
                  dRad, dRz, dGg, _, hwf4, hwf2, by
                    unfold FmpzPolyBinCapPre; simp only [hradNeRz, hradNeGg, hrzNeGg, ↓reduceIte]
                    framecalc using hm4,
                  fun rcQ st5 ar5 allocQ' dRad' m5 _ hwf5 hExt45 hwfAr5 hExt25 hCons25 hNoR5 =>
                    ⟨fun h1 Qp hGne hQmul hm5 => ?_, fun h0 hm5 => ?_⟩⟩
                · subst h1; dsimp only
                  have hGpos : 1 ≤ G.length := by
                    cases G with | nil => exact absurd rfl hGne | cons _ _ => simp
                  have hNeedDiv : (if Rz = [] then 0 else Rz.length - G.length + 1) ≤ allocRad := by
                    simp only [hRzNe, ↓reduceIte]; omega
                  obtain ⟨hA5, hB5, hC5⟩ := hNoR5 hNeedDiv; rw [hA5, hB5, hC5] at hm5
                  have hExt05 := PoolState.Extends.trans hExt04 hExt45
                  unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm5
                  simp only [hradNeRz, hradNeGg, hrzNeGg, ↓reduceIte] at hm5
                  fbranch hqOk hqFail
                  · -- Call 4: `fmpz_poly_primitive_part(ctx, rad, rad)`
                    obtain ⟨_, _, _, _, ⟨hQpNorm, _, hsQ, tailQ, hlenQ, halQ, _⟩, _⟩ :=
                      sep_iff.mp (withDom_elim (by framecalc using hm5 :
                        (WithDom (FmpzPolyAtCap st5 radPtr Qp allocRad) dRad ⋆ _) m5))
                    have hQpLe : Qp.length ≤ allocRad := by omega
                    refine wp_call_spec hPrim ?_; dsimp only [vals, Arg.val]
                    refine ⟨poolPtr, arenaPtr, st5, ar2, Qp, allocRad, allocRad, dRad, dRad, _,
                      hwf5, hwf2, by
                        unfold FmpzPolyUnaryCapPre; simp only [↓reduceIte]; framecalc using hm5,
                      fun rcP st6 ar6 allocP' dRadP m6 _ hwf6 hExt56 hwfAr6 hExt26 hCons26 hNoR6 =>
                        ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩⟩
                    · subst h1; dsimp only
                      obtain ⟨hA6, hB6, hC6⟩ := hNoR6 hQpLe; rw [hA6, hB6, hC6] at hm6
                      have hExt06 := PoolState.Extends.trans hExt05 hExt56
                      unfold FmpzPolyUnaryCapPost FmpzPolyUnaryCapRest at hm6
                      simp only [↓reduceIte] at hm6
                      fbranch hpOk hpFail
                      · wp_unfold
                        have hRz6 := sep_mono
                          (P' := WithDom (FmpzPolyAtCap st6 rzPtr Rz allocRz) dRz)
                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt56 h)
                          (by framecalc using hm6 :
                            (WithDom (FmpzPolyAtCap st5 rzPtr Rz allocRz) dRz ⋆ _) m6)
                        have hmdDp := withDom_toMemDom (by framecalc using hRz6 :
                          (WithDom (FmpzPolyAtCap st4 dpPtr (zPolyDeriv Rz) Rz.length) dDp ⋆ _) m6)
                        have hmdGg := withDom_toMemDom (by framecalc using hmdDp :
                          (WithDom (FmpzPolyAtCap st5 ggPtr G Rz.length) dGg ⋆ _) m6)
                        have hmd := memDom_merge (by framecalc using hmdGg :
                          (MemDom dDp ⋆ MemDom dGg ⋆ _) m6)
                        have hQpNe : Qp ≠ [] := fun h0 => by
                          rw [h0] at hQmul
                          simp [zPolyMul, zPolyMulRaw, zPolyNormalise] at hQmul
                          exact hRzNe hQmul
                        exact hExit 1#64 m6 ⟨st6, fun k => dDp k ∨ dGg k, Or.inr rfl, hwf6, hExt06,
                          hCons02, fun _ => ⟨zPolyPrimitivePart Qp,
                            zPolyPrimitivePart_ne_nil hQpNorm hQpNe,
                            fun z => by
                              rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyC_eq_evalZPolyComplex,
                                zPolyPrimitivePart_root_iff]
                              exact zPoly_sqfree_rad_root_iff hRznorm hRzNe hGisGcd hQmul z,
                            by framecalc using hmd⟩,
                          fun h => absurd h (by decide)⟩
                      · exact absurd hpFail (by decide)
                    · subst h0; dsimp only
                      obtain ⟨hA6, hB6, hC6⟩ := hNoR6 hQpLe; rw [hA6, hB6, hC6] at hm6
                      have hExt06 := PoolState.Extends.trans hExt05 hExt56
                      unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm6
                      simp only [↓reduceIte] at hm6
                      fbranch hpOk hpFail
                      · exact absurd hpOk (by decide)
                      · wp_unfold
                        have hRz6 := sep_mono
                          (P' := WithDom (FmpzPolyAtCap st6 rzPtr Rz allocRz) dRz)
                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt56 h)
                          (by framecalc using hm6 :
                            (WithDom (FmpzPolyAtCap st5 rzPtr Rz allocRz) dRz ⋆ _) m6)
                        have hmdDp := withDom_toMemDom (by framecalc using hRz6 :
                          (WithDom (FmpzPolyAtCap st4 dpPtr (zPolyDeriv Rz) Rz.length) dDp ⋆ _) m6)
                        have hmdGg := withDom_toMemDom (by framecalc using hmdDp :
                          (WithDom (FmpzPolyAtCap st5 ggPtr G Rz.length) dGg ⋆ _) m6)
                        have hmd := memDom_merge (by framecalc using hmdGg :
                          (MemDom dDp ⋆ MemDom dGg ⋆ _) m6)
                        exact hFailZero st6 m6 hwf6 hExt06 (by framecalc using hmd)
                  · exact absurd hqFail (by decide)
                · subst h0; dsimp only
                  have hNeedDiv : (if Rz = [] then 0 else Rz.length - G.length + 1) ≤ allocRad := by
                    simp only [hRzNe, ↓reduceIte]
                    have hGne : G ≠ [] := fun h0 => by
                      have hdiv := hGisGcd.2.2.1; rw [h0] at hdiv
                      obtain ⟨c, hc⟩ := hdiv; rw [← hRznorm, zPolyMul_zero] at hc; exact hRzNe hc
                    have : 1 ≤ G.length := by
                      cases G with | nil => exact absurd rfl hGne | cons _ _ => simp
                    omega
                  obtain ⟨hA5, hB5, hC5⟩ := hNoR5 hNeedDiv; rw [hA5, hB5, hC5] at hm5
                  have hExt05 := PoolState.Extends.trans hExt04 hExt45
                  unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm5
                  simp only [hradNeRz, hradNeGg, hrzNeGg, ↓reduceIte] at hm5
                  fbranch hqOk hqFail
                  · exact absurd hqOk (by decide)
                  · wp_unfold
                    have hmdDp := withDom_toMemDom (by framecalc using hm5 :
                      (WithDom (FmpzPolyAtCap st4 dpPtr (zPolyDeriv Rz) Rz.length) dDp ⋆ _) m5)
                    have hmdGg := withDom_toMemDom (by framecalc using hmdDp :
                      (WithDom (FmpzPolyAtCap st5 ggPtr G Rz.length) dGg ⋆ _) m5)
                    have hmd := memDom_merge (by framecalc using hmdGg :
                      (MemDom dDp ⋆ MemDom dGg ⋆ _) m5)
                    exact hFailZero st5 m5 hwf5 hExt05 (by framecalc using hmd)
              · exact absurd hgFail (by decide)
            · subst h0; dsimp only
              have hNeedLeG : (if Rz = [] then (zPolyDeriv Rz).length
                  else if zPolyDeriv Rz = [] then Rz.length
                  else min Rz.length (zPolyDeriv Rz).length) ≤ Rz.length := by
                simp only [hRzNe, ↓reduceIte]; split <;> omega
              obtain ⟨hA4, hB4, hC4⟩ := hNoR4 hNeedLeG; rw [hA4, hB4, hC4] at hm4
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm4
              simp only [hggNeRz, hggNeDp, hrzNeDp, ↓reduceIte] at hm4
              fbranch hgOk hgFail
              · exact absurd hgOk (by decide)
              · wp_unfold
                have hmdDp := withDom_toMemDom (by framecalc using hm4 :
                  (WithDom (FmpzPolyAtCap st4 dpPtr (zPolyDeriv Rz) Rz.length) dDp ⋆ _) m4)
                have hmdGg := withDom_toMemDom (by framecalc using hmdDp :
                  (WithDom (FmpzPolySlotCap ggPtr Rz.length) dGg ⋆ _) m4)
                have hmd := memDom_merge (by framecalc using hmdGg :
                  (MemDom dDp ⋆ MemDom dGg ⋆ _) m4)
                exact hFailZero st4 m4 hwf4 hExt04 (by framecalc using hmd)
          · exact absurd hdFail (by decide)
        · subst h0; dsimp only
          obtain ⟨har3, hdDp', hallocD⟩ := hNoR3 (by omega)
          rw [har3, hdDp', hallocD] at hm3
          unfold FmpzPolyUnaryCapFail FmpzPolyUnaryCapRest at hm3
          simp only [hdpNeRz, ↓reduceIte] at hm3
          fbranch hdOk hdFail
          · exact absurd hdOk (by decide)
          · wp_unfold
            have hmdDp := withDom_toMemDom (by framecalc using hm3 :
              (WithDom (FmpzPolySlotCap dpPtr Rz.length) dDp ⋆ _) m3)
            have hmdGg := withDom_toMemDom (by framecalc using hmdDp :
              (WithDom (FmpzPolySlotCap ggPtr Rz.length) dGg ⋆ _) m3)
            have hmd := memDom_merge (by framecalc using hmdGg :
              (MemDom dDp ⋆ MemDom dGg ⋆ _) m3)
            exact hFailZero st3 m3 hwf3 hExt03 (by framecalc using hmd)
      · have hm2 := hggFail hggZ; wp_unfold
        have hmdDp := withDom_toMemDom (by framecalc using hm2 :
          (WithDom (FmpzPolyBufAt dpPtr 0 ws1) dDp ⋆ _) m2)
        have hmd := memDom_merge (by framecalc using hmdDp : (MemDom dDp ⋆ MemDom dGg ⋆ _) m2)
        exact hFailZero st m2 hwfSt (PoolState.Extends.refl st) (by framecalc using hmd)
    · wp_unfold
      have hmd1 := sep_mono (P' := MemDom dDp) hP1Dom (by framecalc using hm2P : (P1 ⋆ _) m2)
      have hmd2 := sep_mono (P' := MemDom dGg) hP2Dom (by framecalc using hmd1 : (P2 ⋆ _) m2)
      have hmg := memDom_merge (by framecalc using hmd2 : (MemDom dDp ⋆ MemDom dGg ⋆ _) m2)
      exact hFailZero st m2 hwfSt (PoolState.Extends.refl st)
        (by unfold FlintPolyCtxPtrs; framecalc using hmg)

end

#assert_std3 qqbar_bi_strip_oom_wp
#assert_std3 qqbar_bi_strip_wp
#assert_std3 qqbar_poly_smart_scale_wp
#assert_std3 qqbar_poly_make_monic_scaled_wp
#assert_std3 qqbar_poly_unscale_wp
#assert_std3 qqbar_rz_to_rad_wp

end LeanQbe.T.Examples.Flint.Proofs
