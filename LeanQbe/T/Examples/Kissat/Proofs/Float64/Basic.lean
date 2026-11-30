/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Shared Pure Arithmetic & Join Helpers for `Proofs.Float64`

Pure `BitVec 64` lemmas (`MsbInv`, `msb_step_ge`, `msb_step_lt`, `msb_inv_finish`,
`inv_d_round_ne_zero`) and pure join-point combinator `wp_pure_group` shared across
`Proofs/Float64/*.lean` (`0` `Proof.*` imports, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Float64

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec.Float64

/-- Pure join combinator where memory `m` is unchanged and all join arguments are unconstrained. -/
public theorem wp_pure_group {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (hbody : ∀ (J : Cont ts) xs, wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m)
    (hentry : ∀ (J : Cont ts), (∀ xs, J xs m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group (fun _ m1 => m1 = m) (fun J xs _ hm => hm ▸ hbody J xs)
    (fun J hJ => hentry J (fun xs => hJ xs m rfl))

/-- Binary-search MSB loop invariant at remaining bit width `k`. -/
public def MsbInv (k : Nat) (x0 x r : BitVec 64) : Prop :=
  x0 ≠ 0#64 →
    r.toNat + k ≤ 64 ∧ x ≠ 0#64 ∧ x.toNat < 2 ^ k ∧
    2 ^ r.toNat * x.toNat ≤ x0.toNat ∧ x0.toNat < 2 ^ r.toNat * (x.toNat + 1)

public theorem msb_inv_init (x0 : BitVec 64) : MsbInv 64 x0 x0 0#64 := fun hx0 =>
  ⟨by decide, hx0, x0.isLt, by simp, by simp⟩

public theorem msb_step_ge {h : Nat} {x0 x r : BitVec 64} (hh : 0 < h) (h2 : 2 * h ≤ 64)
    (hinv : MsbInv (2 * h) x0 x r) (hge : (1#64 <<< h).toNat ≤ x.toNat) :
    MsbInv h x0 (x >>> h) (r + BitVec.ofNat 64 h) := by
  intro hx0
  obtain ⟨hr, _, hxlt, hlo, hhi⟩ := hinv hx0
  have hhlt : h < 64 := by omega
  have h1s : (1#64 <<< h).toNat = 2 ^ h := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.one_mod, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hhlt)]
  rw [h1s] at hge
  have hxshr : (x >>> h).toNat = x.toNat / 2 ^ h := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hpos2 : 0 < 2 ^ h := Nat.pow_pos (by omega)
  have hdiv_pos : 1 ≤ x.toNat / 2 ^ h := (Nat.le_div_iff_mul_le hpos2).mpr (by simpa using hge)
  have hdiv_lt : x.toNat / 2 ^ h < 2 ^ h :=
    (Nat.div_lt_iff_lt_mul hpos2).mpr
      (by rw [← Nat.pow_add, show h + h = 2 * h by omega]; exact hxlt)
  have hne : x >>> h ≠ 0#64 := fun he => by
    have := congrArg BitVec.toNat he
    rw [hxshr, BitVec.toNat_ofNat] at this; omega
  have hr1 : (r + BitVec.ofNat 64 h).toNat = r.toNat + h := by
    have h64 : 64 < 2 ^ 64 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hmul_le : 2 ^ h * (x.toNat / 2 ^ h) ≤ x.toNat := Nat.mul_div_le x.toNat (2 ^ h)
  have hlt_mul : x.toNat + 1 ≤ 2 ^ h * (x.toNat / 2 ^ h + 1) := by
    have hmod := Nat.div_add_mod x.toNat (2 ^ h)
    have hmodlt := Nat.mod_lt x.toNat hpos2
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨by omega, hne, by rw [hxshr]; exact hdiv_lt, ?_, ?_⟩
  · rw [hr1, hxshr, Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hmul_le) hlo
  · rw [hr1, hxshr, Nat.pow_add, Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_left _ hlt_mul)

public theorem msb_step_lt {h : Nat} {x0 x r : BitVec 64}
    (hinv : MsbInv (2 * h) x0 x r) (hlt : ¬ (1#64 <<< h).toNat ≤ x.toNat) :
    MsbInv h x0 x r := by
  intro hx0
  obtain ⟨hr, hx, hxlt, hlo, hhi⟩ := hinv hx0
  have hhlt : h < 64 := by omega
  have h1s : (1#64 <<< h).toNat = 2 ^ h := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.one_mod, Nat.one_shiftLeft,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hhlt)]
  rw [h1s] at hlt
  exact ⟨by omega, hx, Nat.lt_of_not_le hlt, hlo, hhi⟩

public theorem msb_inv_finish {x0 x r : BitVec 64} (hinv : MsbInv 2 x0 x r) :
    MsbBound x0 (if 2#64 ≤ x then r + 1#64 else r) := by
  intro hx0
  by_cases hge : 2#64 ≤ x
  · have hgeNat : (1#64 <<< 1).toNat ≤ x.toNat := by
      have : (1#64 <<< 1) = 2#64 := by decide
      rw [this]; exact hge
    obtain ⟨hr, _, hx1lt, hlo, hhi⟩ := msb_step_ge (h := 1) (by omega) (by omega) hinv hgeNat hx0
    have hneq : x >>> 1 ≠ 0#64 := fun he => by
      have h0 := congrArg BitVec.toNat he
      have : (x >>> 1).toNat = x.toNat / 2 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [this, BitVec.toNat_ofNat] at h0
      have := hgeNat
      rw [show (1#64 <<< 1 : BitVec 64).toNat = 2 from by decide] at this
      omega
    have hxval : (x >>> 1).toNat = 1 := by
      have h0 : (x >>> 1).toNat < 2 := by simpa using hx1lt
      have h1 : (x >>> 1).toNat ≠ 0 := fun hz => hneq (BitVec.eq_of_toNat_eq (by simpa using hz))
      omega
    simp only [hge, ↓reduceIte, hxval, Nat.mul_one, show (1 : Nat) + 1 = 2 from rfl] at hr hlo hhi ⊢
    exact ⟨by omega, hlo, by rwa [Nat.pow_succ]⟩
  · have hltNat : ¬ (1#64 <<< 1).toNat ≤ x.toNat := by
      rw [show (1#64 <<< 1 : BitVec 64).toNat = 2 from by decide]
      exact fun h => hge (BitVec.le_def.mpr h)
    obtain ⟨hr, hxne, hx1lt, hlo, hhi⟩ := msb_step_lt (h := 1) hinv hltNat hx0
    have hxval : x.toNat = 1 := by
      have h0 : x.toNat < 2 := by simpa using hx1lt
      have h1 : x.toNat ≠ 0 := fun hz => hxne (BitVec.eq_of_toNat_eq (by simpa using hz))
      omega
    simp only [hge, ↓reduceIte, hxval, Nat.mul_one, show (1 : Nat) + 1 = 2 from rfl] at hr hlo hhi ⊢
    exact ⟨by omega, hlo, by rwa [Nat.pow_succ]⟩

public theorem inv_d_round_ne_zero {x msb : BitVec 64}
    (hmsb_lt : msb.toNat < 64) (hlo : 2 ^ msb.toNat ≤ x.toNat) (hgt : 52 < msb.toNat) :
    let sh := msb - 52#64
    let m0 := x >>> sh
    m0 ≠ 0#64 ∧ (m0 + 1#64 ≠ 0#64) ∧ ((m0 + 1#64) >>> 1 ≠ 0#64) := by
  have hsh : (msb - 52#64).toNat = msb.toNat - 52 := by
    rw [BitVec.toNat_sub, show (52#64 : BitVec 64).toNat = 52 from rfl]; omega
  have hm0 : (x >>> (msb - 52#64)).toNat = x.toNat / 2 ^ (msb.toNat - 52) := by
    change (x >>> (msb - 52#64).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsh]
  have hpow : 2 ^ msb.toNat = 2 ^ 52 * 2 ^ (msb.toNat - 52) := by
    rw [← Nat.pow_add, show 52 + (msb.toNat - 52) = msb.toNat by omega]
  have hm_ge : 2 ^ 52 ≤ (x >>> (msb - 52#64)).toNat := by
    rw [hm0]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by rw [← hpow]; exact hlo)
  have hx_lt : x.toNat < 2 ^ 64 := x.isLt
  have hsh_ge : 1 ≤ msb.toNat - 52 := by omega
  have h2_le : 2 ≤ 2 ^ (msb.toNat - 52) :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hsh_ge)
  have h64_le : 2 ^ 64 ≤ 2 ^ 63 * 2 ^ (msb.toNat - 52) := by
    rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]
    exact Nat.mul_le_mul_left _ h2_le
  have hm_lt : (x >>> (msb - 52#64)).toNat < 2 ^ 63 := by
    rw [hm0]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr (Nat.lt_of_lt_of_le hx_lt h64_le)
  have hlt64 : 2 ^ 63 + 1 < 2 ^ 64 := by decide
  have hm1_to : (x >>> (msb - 52#64) + 1#64).toNat = (x >>> (msb - 52#64)).toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hshr1 : ((x >>> (msb - 52#64) + 1#64) >>> 1).toNat =
      ((x >>> (msb - 52#64)).toNat + 1) / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hm1_to]
  have h52 : 2 ^ 52 = 2 ^ 51 * 2 := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg BitVec.toNat h
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  · have := congrArg BitVec.toNat h
    rw [hm1_to, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
  · have := congrArg BitVec.toNat h
    rw [hshr1, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega

end LeanQbe.T.Examples.Kissat.Proofs.Float64
