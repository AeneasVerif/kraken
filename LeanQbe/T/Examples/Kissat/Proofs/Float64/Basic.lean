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
  have hpos2 : 0 < 2 ^ h := Nat.pow_pos (by omega)
  have h1s : (1#64 <<< h).toNat = 2 ^ h := by
    have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : h < 64)
    grind [Nat.one_shiftLeft]
  have hdiv_pos : 1 ≤ x.toNat / 2 ^ h := (Nat.le_div_iff_mul_le hpos2).mpr (by grind)
  have hdiv_lt : x.toNat / 2 ^ h < 2 ^ h :=
    (Nat.div_lt_iff_lt_mul hpos2).mpr
      (by rw [← Nat.pow_add, show h + h = 2 * h by omega]; exact hxlt)
  have hlt_mul : x.toNat + 1 ≤ 2 ^ h * (x.toNat / 2 ^ h + 1) := by
    have h1 := Nat.div_add_mod x.toNat (2 ^ h); have h2 := Nat.mod_lt x.toNat hpos2
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨by grind, by grind, by grind, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (2 ^ r.toNat) (Nat.mul_div_le x.toNat (2 ^ h))
    rw [show (r + BitVec.ofNat 64 h).toNat = r.toNat + h by grind, Nat.pow_add, Nat.mul_assoc]
    grind
  · have := Nat.mul_le_mul_left (2 ^ r.toNat) hlt_mul
    rw [show (r + BitVec.ofNat 64 h).toNat = r.toNat + h by grind, Nat.pow_add, Nat.mul_assoc]
    grind

public theorem msb_step_lt {h : Nat} {x0 x r : BitVec 64}
    (hinv : MsbInv (2 * h) x0 x r) (hlt : ¬ (1#64 <<< h).toNat ≤ x.toNat) :
    MsbInv h x0 x r := by
  intro hx0
  obtain ⟨hr, hx, hxlt, hlo, hhi⟩ := hinv hx0
  have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : h < 64)
  grind [MsbInv, Nat.one_shiftLeft]

public theorem msb_inv_finish {x0 x r : BitVec 64} (hinv : MsbInv 2 x0 x r) :
    MsbBound x0 (if 2#64 ≤ x then r + 1#64 else r) := by
  intro hx0
  by_cases hge : 2#64 ≤ x
  · obtain ⟨hr, hne, hx1, hlo, hhi⟩ :=
      msb_step_ge (h := 1) (by omega) (by omega) hinv (by grind) hx0
    have hxval : (x >>> 1).toNat = 1 := by grind
    simp only [hge, ↓reduceIte, hxval, Nat.mul_one, show (1 : Nat) + 1 = 2 from rfl] at hr hlo hhi ⊢
    exact ⟨by grind, hlo, by rwa [Nat.pow_succ]⟩
  · obtain ⟨hr, hne, hx1, hlo, hhi⟩ := msb_step_lt (h := 1) hinv (by grind) hx0
    have hxval : x.toNat = 1 := by grind
    simp only [hge, ↓reduceIte, hxval, Nat.mul_one, show (1 : Nat) + 1 = 2 from rfl] at hr hlo hhi ⊢
    exact ⟨by grind, hlo, by rwa [Nat.pow_succ]⟩

public theorem inv_d_round_ne_zero {x msb : BitVec 64}
    (hmsb_lt : msb.toNat < 64) (hlo : 2 ^ msb.toNat ≤ x.toNat) (hgt : 52 < msb.toNat) :
    let sh := msb - 52#64
    let m0 := x >>> sh
    m0 ≠ 0#64 ∧ (m0 + 1#64 ≠ 0#64) ∧ ((m0 + 1#64) >>> 1 ≠ 0#64) := by
  have hsh : (msb - 52#64).toNat = msb.toNat - 52 := by grind
  have hm0 : (x >>> (msb - 52#64)).toNat = x.toNat / 2 ^ (msb.toNat - 52) := by
    change (x >>> (msb - 52#64).toNat).toNat = _; rw [hsh]; grind
  have hpow : 2 ^ msb.toNat = 2 ^ 52 * 2 ^ (msb.toNat - 52) := by
    rw [← Nat.pow_add, show 52 + (msb.toNat - 52) = msb.toNat by omega]
  have hm_ge : 2 ^ 52 ≤ (x >>> (msb - 52#64)).toNat := by
    have := (Nat.le_div_iff_mul_le (Nat.pow_pos (a := 2) (n := msb.toNat - 52) (by omega))).mpr
      (by rw [← hpow]; exact hlo)
    grind
  have h2_le : 2 ≤ 2 ^ (msb.toNat - 52) :=
    Nat.le_trans (by decide) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ msb.toNat - 52))
  have h64_le : 2 ^ 64 ≤ 2 ^ 63 * 2 ^ (msb.toNat - 52) := by
    have := Nat.mul_le_mul_left (2 ^ 63) h2_le
    rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; exact this
  have hm_lt : (x >>> (msb - 52#64)).toNat < 2 ^ 63 := by
    have := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (a := 2) (n := msb.toNat - 52) (by omega))).mpr
      (Nat.lt_of_lt_of_le x.isLt h64_le)
    grind
  have h52 : (2 ^ 52 : Nat) = 2 ^ 51 * 2 := by decide
  have h63 : (2 ^ 63 + 1 : Nat) < 2 ^ 64 := by decide
  refine ⟨by grind, by grind, by grind⟩

/-- Normalizing a nonzero subnormal 52-bit mantissa `b` by `52 - msb(b)` yields a nonzero value. -/
public theorem div_subnorm_shl_ne_zero {b msb : BitVec 64}
    (hb0 : b ≠ 0#64) (heb : b >>> 52 = 0#64)
    (hmsb : MsbBound (b &&& ((1#64 <<< 52) - 1#64)) msb) :
    ((b &&& ((1#64 <<< 52) - 1#64)) <<< ((52#64 - msb).toNat % 64)) ≠ 0#64 := by
  have hb_lt : b.toNat < 2 ^ 52 := by
    have hdiv : b.toNat / 2 ^ 52 = 0 := by
      have h1 : b.toNat >>> 52 = 0 := by
        simpa [BitVec.toNat_ushiftRight] using congrArg BitVec.toNat heb
      rwa [Nat.shiftRight_eq_div_pow] at h1
    exact (Nat.div_eq_zero_iff.mp hdiv).resolve_left (by decide)
  have hmask : b &&& ((1#64 <<< 52) - 1#64) = b := by
    apply BitVec.eq_of_toNat_eq
    have h1 : ((1#64 <<< 52) - 1#64).toNat = 2 ^ 52 - 1 := by decide
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb_lt]
  rw [hmask] at hmsb ⊢
  obtain ⟨hmsb_lt, hlo, hhi⟩ := hmsb hb0
  have hmsb_lt52 : msb.toNat < 52 := by
    refine Nat.lt_of_not_ge fun hge => ?_
    have hpow : 2 ^ 52 ≤ 2 ^ msb.toNat := Nat.pow_le_pow_right (by omega) hge
    omega
  have hsh : (52#64 - msb).toNat % 64 = 52 - msb.toNat := by grind
  have hlt64 : b.toNat * 2 ^ (52 - msb.toNat) < 2 ^ 64 := by
    have h1 : b.toNat * 2 ^ (52 - msb.toNat) < 2 ^ (msb.toNat + 1) * 2 ^ (52 - msb.toNat) :=
      Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by omega))
    rw [← Nat.pow_add, show msb.toNat + 1 + (52 - msb.toNat) = 53 by omega] at h1
    exact Nat.lt_trans h1 (by decide)
  have hge52 : 2 ^ 52 ≤ b.toNat * 2 ^ (52 - msb.toNat) := by
    have h1 := Nat.mul_le_mul_right (2 ^ (52 - msb.toNat)) hlo
    rwa [← Nat.pow_add, show msb.toNat + (52 - msb.toNat) = 52 by omega] at h1
  intro h0
  have hto := congrArg BitVec.toNat h0
  rw [hsh, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64,
    BitVec.toNat_zero] at hto
  have : 0 < 2 ^ 52 := by decide
  omega

end LeanQbe.T.Examples.Kissat.Proofs.Float64
