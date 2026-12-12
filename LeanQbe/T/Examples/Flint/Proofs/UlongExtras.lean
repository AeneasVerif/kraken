/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.UlongExtras
public import LeanQbe.T.Examples.Flint.Spec.UlongExtras
public import LeanQbe.T.Examples.Flint.Proofs.UlongMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for FLINT `ulong_extras` (`Flint/Proofs/UlongExtras.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for all `15` functions in `Flint.Src.UlongExtras`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.UlongExtras
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private BitVec & WP Helpers -/

private theorem bv64_shl_mod64 {x k : BitVec 64} (hk : k.toNat < 64) :
    x <<< (k.toNat % 64) = x <<< k := by
  rw [Nat.mod_eq_of_lt hk]; rfl

private theorem bv64_shr_mod64 {x k : BitVec 64} (hk : k.toNat < 64) :
    x >>> (k.toNat % 64) = x >>> k := by
  rw [Nat.mod_eq_of_lt hk]; rfl

private theorem bv64_d1_pos {d : BitVec 64} (hd : 2 ^ 63 ≤ d.toNat) :
    ((d >>> ((32#64 : BitVec 64).toNat % 64)) + 1#64) ≠ 0#64 := by
  have hdLt := d.isLt
  have hshr : (d >>> ((32#64 : BitVec 64).toNat % 64)).toNat = d.toNat / 2 ^ 32 := by
    rw [bv64_shr_mod64 (by decide)]; exact bv64_shr_toNat d 32#64
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, hshr, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem bv64_d30_pos {d : BitVec 64} (hd : 2 ^ 63 ≤ d.toNat) :
    ((d >>> ((34#64 : BitVec 64).toNat % 64)) + 1#64) ≠ 0#64 := by
  have hdLt := d.isLt
  have hshr : (d >>> ((34#64 : BitVec 64).toNat % 64)).toNat = d.toNat / 2 ^ 34 := by
    rw [bv64_shr_mod64 (by decide)]; exact bv64_shr_toNat d 34#64
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, hshr, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem bv64_ofNat_toNat_eq {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem addc_mul_overflow_iff {d v plo phi shi : BitVec 64} {ov : Bool}
    (hmul : phi.toNat * 2 ^ 64 + plo.toNat = d.toNat * v.toNat)
    (hadd : ov.toNat * 2 ^ 64 + shi.toNat = d.toNat + phi.toNat + 0) :
    (ov = false ↔ d.toNat * (2 ^ 64 + v.toNat) ≤ 2 ^ 128 - 1) ∧
    (ov = false →
      (~~~shi).toNat * 2 ^ 64 + (~~~plo).toNat + d.toNat * (2 ^ 64 + v.toNat) = 2 ^ 128 - 1) := by
  have hshiLt := shi.isLt
  have hploLt := plo.isLt
  have hprod : d.toNat * (2 ^ 64 + v.toNat) =
      (d.toNat + phi.toNat) * 2 ^ 64 + plo.toNat := by
    rw [Nat.mul_add, Nat.add_mul, ← hmul, Nat.add_assoc]
  have hmax : (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) = 2 ^ 128 - 1 := by
    have hB2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
    rw [Nat.sub_mul, Nat.one_mul, hB2]
  constructor
  · cases ov
    · simp only [true_iff, Bool.toNat_false, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hadd ⊢
      rw [hprod, ← hadd, ← hmax]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
    · simp only [Bool.true_eq_false, false_iff, Bool.toNat_true, Nat.one_mul,
        Nat.add_zero] at hadd ⊢
      rw [hprod, ← hadd, Nat.add_mul]
      have hB2 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
      rw [hB2]
      have hpos : 0 < 2 ^ 128 := Nat.two_pow_pos 128
      omega
  · intro hfalse
    subst hfalse
    simp only [Bool.toNat_false, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hadd
    rw [bv64_not_toNat shi, bv64_not_toNat plo, hprod, ← hadd, ← hmax]
    have h1 : (2 ^ 64 - 1 - shi.toNat) * 2 ^ 64 + shi.toNat * 2 ^ 64 =
        (2 ^ 64 - 1) * 2 ^ 64 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : (2 ^ 64 - 1 - plo.toNat) + plo.toNat = 2 ^ 64 - 1 := Nat.sub_add_cancel (by omega)
    calc (2 ^ 64 - 1 - shi.toNat) * 2 ^ 64 + (2 ^ 64 - 1 - plo.toNat) +
          (shi.toNat * 2 ^ 64 + plo.toNat)
        = ((2 ^ 64 - 1 - shi.toNat) * 2 ^ 64 + shi.toNat * 2 ^ 64) +
            ((2 ^ 64 - 1 - plo.toNat) + plo.toNat) := by ac_rfl
      _ = (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) := by rw [h1, h2]

/-! ## 1. `n_preinvert_limb_guess_wp` & `n_preinvert_limb_prenorm_wp` -/

public section

theorem n_preinvert_limb_guess_wp (Γ : Env) :
    ∀ xs m Q X, nPreinvertLimbGuessSpec xs m Q X →
      Func.wp Γ n_preinvert_limb_guess.body xs m Q X := by
  rintro ⟨d, ⟨⟩⟩ m Q X ⟨hdLo, hQ⟩
  have hd1 := bv64_d1_pos hdLo
  have hd30 := bv64_d30_pos hdLo
  dsimp only [Func.wp, n_preinvert_limb_guess, n_preinvert_limb_guess_body]
  wp_unfold
  refine ⟨fun _ => hQ _, fun _ => ?_⟩
  refine ⟨hd1, ?_⟩
  wp_unfold
  refine wp_umulw_mk _ _ _ fun plo phi _ => ?_
  wp_unfold
  refine wp_addc_mk _ _ _ _ fun shi ov _ => ?_
  wp_unfold
  refine wp_join_group (fun _ m' => m = m') ?_ ?_
  · rintro _ ⟨v, ⟨⟩⟩ m' rfl
    dsimp only [Blocks.get_here]
    refine wp_umulw_mk _ _ _ fun plo2 phi2 _ => ?_
    wp_unfold
    refine wp_addc_mk _ _ _ _ fun shi2 ov2 _ => ?_
    wp_unfold
    refine wp_join_group (fun _ m'' => m = m'') ?_ ?_
    · rintro _ ⟨v', ⟨⟩⟩ m'' rfl; dsimp only [Blocks.get_here]; wp_unfold; exact hQ v'
    · intro J2 hJ2; wp_unfold
      refine ⟨fun _ => hJ2 _ m rfl, fun _ => ?_⟩
      refine wp_join_group (fun _ m'' => m = m'') ?_ ?_
      · rintro _ ⟨v2, ⟨⟩⟩ m'' rfl; dsimp only [Blocks.get_here]; wp_unfold; exact hJ2 _ m rfl
      · intro J2a hJ2a; wp_unfold
        refine ⟨fun _ => ?_, fun _ => hJ2a _ m rfl⟩
        refine ⟨hd1, ?_⟩
        wp_unfold
        refine wp_join_group (fun _ m'' => m = m'') ?_ ?_
        · rintro _ ⟨v3, ⟨⟩⟩ m'' rfl; dsimp only [Blocks.get_here]; wp_unfold; exact hJ2a _ m rfl
        · intro J2b hJ2b; wp_unfold
          exact ⟨fun _ => hJ2b _ m rfl, fun _ => hJ2b _ m rfl⟩
  · intro J1 hJ1; wp_unfold
    refine ⟨fun _ => hJ1 _ m rfl, fun _ => ?_⟩
    refine wp_join_group (fun _ m' => m = m') ?_ ?_
    · rintro _ ⟨v1, ⟨⟩⟩ m' rfl; dsimp only [Blocks.get_here]; wp_unfold; exact hJ1 _ m rfl
    · intro J1a hJ1a; wp_unfold
      refine ⟨fun _ => ?_, fun _ => hJ1a _ m rfl⟩
      refine ⟨hd30, ?_⟩
      wp_unfold
      refine wp_join_group (fun _ m' => m = m') ?_ ?_
      · rintro _ ⟨v2, ⟨⟩⟩ m' rfl; dsimp only [Blocks.get_here]; wp_unfold; exact hJ1a _ m rfl
      · intro J1b hJ1b; wp_unfold
        exact ⟨fun _ => hJ1b _ m rfl, fun _ => hJ1b _ m rfl⟩

theorem n_preinvert_limb_prenorm_wp (Γ : Env)
    (hGuess : Γ.Has "n_preinvert_limb_guess" nPreinvertLimbGuessSpec) :
    ∀ xs m Q X, nPreinvertLimbPrenormSpec xs m Q X →
      Func.wp Γ n_preinvert_limb_prenorm.body xs m Q X := by
  rintro ⟨d, ⟨⟩⟩ m Q X ⟨hdLo, hQ⟩
  have hdLt := d.isLt
  have hmb := mollerInv_bounds hdLo hdLt
  dsimp only [Func.wp, n_preinvert_limb_prenorm, n_preinvert_limb_prenorm_body]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hGuess (d, ()) m _ X ⟨hdLo, fun v => ?_⟩
  dsimp only
  -- Loop 1: decrement `v` until `d * (2^64 + v) ≤ 2^128 - 1`
  refine wp_join_group (fun st m' => m = m' ∧ d.toNat * (2 ^ 64 + st.1.toNat) ≤ 2 ^ 128 - 1) ?_ ?_
  · rintro _ ⟨v1, ⟨⟩⟩ m1 ⟨rfl, hv1Le⟩
    dsimp only [Blocks.get_here] at hv1Le ⊢
    -- Loop 2: increment `v1` while residual ≥ d until exact `mollerInv d`
    refine wp_join_group (fun st m' => m = m' ∧ st.1.toNat = mollerInv d.toNat) ?_ ?_
    · rintro _ ⟨v2, ⟨⟩⟩ m2 ⟨rfl, hv2Eq⟩
      dsimp only [Blocks.get_here] at hv2Eq ⊢
      wp_unfold
      have hv2Bv : v2 = BitVec.ofNat 64 (mollerInv d.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [hv2Eq, bv64_ofNat_toNat_eq hmb.1]
      rwa [hv2Bv]
    · intro J2 hJ2
      refine wp_loop_group (fun k st ml =>
        m = ml ∧ d.toNat * (2 ^ 64 + st.1.toNat) ≤ 2 ^ 128 - 1 ∧
        st.1.toNat ≤ mollerInv d.toNat ∧ k = mollerInv d.toNat - st.1.toNat) ?_ ?_
      · rintro J _ ⟨vc, ⟨⟩⟩ ml hBack ⟨rfl, hle, hleInv, rfl⟩
        dsimp only [Blocks.get_here] at hle hleInv ⊢
        wp_unfold
        refine wp_umulw_mk _ _ _ fun plo phi hmul => ?_
        dsimp only [Arg.val] at hmul
        wp_unfold
        refine wp_addc_mk _ _ _ _ fun shi ov hadd => ?_
        dsimp only [Arg.val, Bool.toNat_false] at hadd
        have hOv := addc_mul_overflow_iff hmul hadd
        have hovF : ov = false := hOv.1.mpr hle
        have hRem := hOv.2 hovF
        wp_unfold
        refine wp_join_group (fun _ m' =>
          m = m' ∧ d.toNat ≤ (~~~shi).toNat * 2 ^ 64 + (~~~plo).toNat) ?_ ?_
        · rintro _ ⟨⟩ m' ⟨rfl, hremGe⟩
          dsimp only [Blocks.get_here]; wp_unfold
          have hleNext : d.toNat * (2 ^ 64 + (vc.toNat + 1)) ≤ 2 ^ 128 - 1 := by
            rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one]; omega
          have hltInv : vc.toNat < mollerInv d.toNat := by
            apply Nat.lt_of_not_le; intro hge
            have heq : vc.toNat = mollerInv d.toNat := by omega
            rw [heq, ← Nat.add_assoc] at hleNext; have := hmb.2.2; omega
          have hv1ToNat : (vc + 1#64).toNat = vc.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact hBack (mollerInv d.toNat - (vc + 1#64).toNat) (vc + 1#64, ()) m
            (by dsimp only; omega) ⟨rfl, by dsimp only; rwa [hv1ToNat], by dsimp only; omega, rfl⟩
        · intro Jc hJc; wp_unfold
          refine ⟨fun hRhi0 => ?_, fun hRhiNz => ?_⟩
          · refine ⟨fun hRloLt => ?_, fun hRloGe => ?_⟩
            · have hrhi0 : (~~~shi).toNat = 0 := by
                have := congrArg BitVec.toNat hRhi0; simpa using this
              have hrloLt : (~~~plo).toNat < d.toNat := by simpa [BitVec.ult] using hRloLt
              have hgt : 2 ^ 128 - 1 < d.toNat * (2 ^ 64 + vc.toNat + 1) := by
                rw [hrhi0, Nat.zero_mul, Nat.zero_add] at hRem
                rw [Nat.mul_add, Nat.mul_one]; omega
              exact hJ2 (vc, ()) m ⟨rfl, mollerInv_unique hdLo hdLt hle hgt⟩
            · have hrloGe : d.toNat ≤ (~~~plo).toNat := by simpa [BitVec.ult] using hRloGe
              exact hJc () m ⟨rfl, by omega⟩
          · have hrhiPos : 0 < (~~~shi).toNat := by
              apply Nat.pos_of_ne_zero; intro h0
              exact hRhiNz (BitVec.eq_of_toNat_eq h0)
            have h1 : 1 * 2 ^ 64 ≤ (~~~shi).toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hrhiPos
            exact hJc () m ⟨rfl, by omega⟩
      · intro J hJ; wp_unfold
        have hv1LeInv : v1.toNat ≤ mollerInv d.toNat := by
          apply Nat.le_of_not_lt; intro hgt
          have : d.toNat * (2 ^ 64 + mollerInv d.toNat + 1) ≤ d.toNat * (2 ^ 64 + v1.toNat) :=
            Nat.mul_le_mul_left d.toNat (by omega)
          have := hmb.2.2; omega
        exact hJ (mollerInv d.toNat - v1.toNat) (v1, ()) m ⟨rfl, hv1Le, hv1LeInv, rfl⟩
  · intro J1 hJ1
    refine wp_loop_group (fun k st ml => m = ml ∧ k = st.1.toNat) ?_ ?_
    · rintro J _ ⟨vc, ⟨⟩⟩ ml hBack ⟨rfl, rfl⟩
      dsimp only [Blocks.get_here]
      wp_unfold
      refine wp_umulw_mk _ _ _ fun plo phi hmul => ?_
      dsimp only [Arg.val] at hmul
      wp_unfold
      refine wp_addc_mk _ _ _ _ fun shi ov hadd => ?_
      dsimp only [Arg.val, Bool.toNat_false] at hadd
      have hOv := addc_mul_overflow_iff hmul hadd
      wp_unfold
      refine ⟨fun hov => ?_, fun hnotOv => ?_⟩
      · have hvcPos : 0 < vc.toNat := by
          apply Nat.pos_of_ne_zero; intro h0
          rw [h0, Nat.mul_zero] at hmul
          have hphi0 : phi.toNat = 0 := by
            by_cases hp : phi.toNat = 0
            · exact hp
            · have : 1 * 2 ^ 64 ≤ phi.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
              omega
          rw [hov, hphi0] at hadd
          simp only [Bool.toNat_true, Nat.one_mul, Nat.add_zero] at hadd
          omega
        have hsub : (vc - 1#64).toNat = vc.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ vc.toNat; omega)]; rfl
        exact hBack (vc - 1#64).toNat (vc - 1#64, ()) m (by dsimp only; omega) ⟨rfl, rfl⟩
      · have hovF : ov = false := by cases ov <;> simp_all
        exact hJ1 (vc, ()) m ⟨rfl, hOv.1.mp hovF⟩
    · intro J hJ; wp_unfold; exact hJ v.toNat (v, ()) m ⟨rfl, rfl⟩

/-! ## 2. `flint_udiv_qrnnd_preinv_wp` (Möller–Granlund Alg. 4) -/

theorem flint_udiv_qrnnd_preinv_wp (Γ : Env) :
    ∀ xs m Q X, udivQrnndPreinvSpec xs m Q X →
      Func.wp Γ flint_udiv_qrnnd_preinv.body xs m Q X := by
  rintro ⟨nh, nl, d, di, ⟨⟩⟩ m Q X ⟨hdLo, hdi, hnh, hQ⟩
  dsimp only [Func.wp, flint_udiv_qrnnd_preinv, flint_udiv_qrnnd_preinv_body]
  refine wp_umulw_mk _ _ _ fun q0 q1 hmul => ?_
  dsimp only [Arg.val] at hmul
  wp_unfold
  refine wp_addc_mk _ _ _ _ fun s0 c0 hadd => ?_
  dsimp only [Arg.val, Bool.toNat_false] at hadd
  have hMG := udiv_qrnnd_preinv_correct hdLo hdi hnh hmul hadd
  wp_unfold
  refine wp_join_group (fun st m' =>
    m = m' ∧ st.1 = if c0 then 1#64 else 0#64) ?_ ?_
  · rintro _ ⟨c0v, ⟨⟩⟩ m' ⟨rfl, hc0v⟩
    dsimp only [Blocks.get_here] at hc0v ⊢
    wp_unfold
    rw [hc0v]
    refine wp_join_group (fun st m'' =>
      m = m'' ∧
      let qInit : BitVec 64 := q1 + nh + (if c0 then 1#64 else 0#64) + 1#64
      let rInit : BitVec 64 := nl - qInit * d
      st.1 = (if s0 < rInit then qInit - 1#64 else qInit) ∧
      st.2.1 = (if s0 < rInit then rInit + d else rInit)) ?_ ?_
    · rintro _ ⟨q1', r1', ⟨⟩⟩ m'' ⟨rfl, hq1', hr1'⟩
      dsimp only [Blocks.get_here] at hq1' hr1' ⊢
      refine wp_join_group (fun st m''' =>
        m = m''' ∧
        st.1 = (if d ≤ r1' then q1' + 1#64 else q1') ∧
        st.2.1 = (if d ≤ r1' then r1' - d else r1')) ?_ ?_
      · rintro _ ⟨qF, rF, ⟨⟩⟩ m''' ⟨rfl, hqF, hrF⟩
        dsimp only [Blocks.get_here] at hqF hrF ⊢
        dsimp only at hMG hq1' hr1'
        have hEq : qF = BitVec.ofNat 64 ((nh.toNat * 2 ^ 64 + nl.toNat) / d.toNat) ∧
            rF = BitVec.ofNat 64 ((nh.toNat * 2 ^ 64 + nl.toNat) % d.toNat) := by
          rw [hqF, hrF]
          by_cases h2 : d ≤ r1'
          · simp only [h2, ↓reduceIte]
            rw [hq1']; rw [hr1'] at h2 ⊢
            by_cases h1 : s0 < nl - (q1 + nh + (if c0 then 1#64 else 0#64) + 1#64) * d <;>
              simp only [h1, ↓reduceIte] at h2 hMG ⊢ <;>
              simpa only [h2, ↓reduceIte] using hMG
          · simp only [h2, ↓reduceIte]
            rw [hq1']; rw [hr1'] at h2 ⊢
            by_cases h1 : s0 < nl - (q1 + nh + (if c0 then 1#64 else 0#64) + 1#64) * d <;>
              simp only [h1, ↓reduceIte] at h2 hMG ⊢ <;>
              simpa only [h2, ↓reduceIte] using hMG
        rw [hEq.1, hEq.2]; exact hQ
      · intro J2 hJ2; wp_unfold
        refine ⟨fun hge => ?_, fun hlt => ?_⟩
        · have hle : d ≤ r1' := by rw [BitVec.le_def]; simpa [BitVec.ule] using hge
          exact hJ2 _ m ⟨rfl, by simp [hle], by simp [hle]⟩
        · have hnle : ¬ d ≤ r1' := by rw [BitVec.le_def]; simpa [BitVec.ule] using hlt
          exact hJ2 _ m ⟨rfl, by simp [hnle], by simp [hnle]⟩
    · intro J1 hJ1; wp_unfold
      refine ⟨fun hgt => ?_, fun hle => ?_⟩
      · have hlt : s0 < nl - (q1 + nh + (if c0 then 1#64 else 0#64) + 1#64) * d := by
          rw [BitVec.lt_def]; simpa [BitVec.ult] using hgt
        exact hJ1 _ m ⟨rfl, by simp [hlt], by simp [hlt]⟩
      · have hnlt : ¬ s0 < nl - (q1 + nh + (if c0 then 1#64 else 0#64) + 1#64) * d := by
          rw [BitVec.lt_def]; simpa [BitVec.ult] using hle
        exact hJ1 _ m ⟨rfl, by simp [hnlt], by simp [hnlt]⟩
  · intro Jc hJc; wp_unfold
    refine ⟨fun hcT => hJc _ m ⟨rfl, by simp [hcT]⟩, fun hcF => hJc _ m ⟨rfl, by simp [hcF]⟩⟩

/-! ## 3. Reduction, Multiplication, Shoup, & Exponentiation WP Proofs -/

theorem n_mod2_preinv_norm_wp (Γ : Env)
    (hUdiv : Γ.Has "flint_udiv_qrnnd_preinv" udivQrnndPreinvSpec) :
    ∀ xs m Q X, nMod2PreinvNormSpec xs m Q X →
      Func.wp Γ n_mod2_preinv_norm.body xs m Q X := by
  rintro ⟨a, n, ninv, norm, ⟨⟩⟩ m Q X ⟨⟨hnPos, _, hnormLt, hdLo, hdHi, hinv⟩, hQ⟩
  dsimp only [Func.wp, n_mod2_preinv_norm, n_mod2_preinv_norm_body]
  wp_unfold
  refine ⟨fun hnorm0 => ?_, fun hnormNz => ?_⟩
  · have hn0 : norm.toNat = 0 := by have := congrArg BitVec.toNat hnorm0; simpa using this
    rw [hn0, Nat.pow_zero, Nat.mul_one] at hdLo
    refine wp_join_group (fun st m' =>
      m = m' ∧ st.1 = BitVec.ofNat 64 (a.toNat % n.toNat)) ?_ ?_
    · rintro _ ⟨r, ⟨⟩⟩ m' ⟨rfl, hr⟩
      dsimp only [Blocks.get_here] at hr ⊢; wp_unfold; rwa [hr]
    · intro J hJ; wp_unfold
      refine ⟨fun hge => ?_, fun hlt => ?_⟩
      · have hgeN : n.toNat ≤ a.toNat := by simpa [BitVec.ule] using hge
        have haLt := a.isLt
        have hmod : a.toNat % n.toNat = a.toNat - n.toNat := by
          let r := a.toNat - n.toNat
          have h1 : a.toNat = n.toNat + r := by dsimp only [r]; omega
          calc a.toNat % n.toNat = (n.toNat + r) % n.toNat := by rw [h1]
            _ = r % n.toNat := Nat.add_mod_left n.toNat r
            _ = r := Nat.mod_eq_of_lt (by dsimp only [r]; omega)
        refine hJ _ m ⟨rfl, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hgeN), BitVec.toNat_ofNat,
          hmod, Nat.mod_eq_of_lt (by omega)]
      · have hltN : a.toNat < n.toNat := by simpa [BitVec.ule] using hlt
        refine hJ _ m ⟨rfl, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltN, Nat.mod_eq_of_lt a.isLt]
  · have hnormPos : 0 < norm.toNat :=
      Nat.pos_of_ne_zero fun h0 => hnormNz (BitVec.eq_of_toNat_eq h0)
    have hsubLt : (64#64 - norm).toNat < 64 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change norm.toNat ≤ 64; omega)]
      change 64 - norm.toNat < 64; omega
    have hdEq : (n <<< norm).toNat = n.toNat * 2 ^ norm.toNat := bv64_shl_toNat hdHi
    have hsh := shl_or_shr_128 (hi := 0#64) (lo := a) hnormPos hnormLt (by simp)
    have hhiEq : (a >>> (64#64 - norm)).toNat = a.toNat / 2 ^ (64 - norm.toNat) := by
      have hsub : (64#64 - norm).toNat = 64 - norm.toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change norm.toNat ≤ 64; omega)]; rfl
      rw [bv64_shr_toNat, hsub]
    have hpow : 2 ^ norm.toNat * 2 ^ (64 - norm.toNat) = 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hhiLt : (a >>> (64#64 - norm)).toNat < (n <<< norm).toNat := by
      rw [hhiEq, hdEq]
      have hdivLt : a.toNat / 2 ^ (64 - norm.toNat) < 2 ^ norm.toNat := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow]; exact a.isLt
      have hle : 2 ^ norm.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have huEq : (a >>> (64#64 - norm)).toNat * 2 ^ 64 + (a <<< norm).toNat =
        a.toNat * 2 ^ norm.toNat := by
      have h0 : ((0#64 : BitVec 64) <<< norm) ||| (a >>> (64#64 - norm)) =
          a >>> (64#64 - norm) := by simp
      have h2 := hsh.2; rw [h0] at h2; simpa using h2
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    rw [bv64_shl_mod64 hnormLt, bv64_shl_mod64 hnormLt,
      bv64_shr_mod64 (k := 64 - norm) hsubLt]
    refine hUdiv _ m _ X ⟨by rw [hdEq]; exact hdLo, by rw [hdEq]; exact hinv, hhiLt, ?_⟩
    dsimp only; wp_unfold
    rw [bv64_shr_mod64 hnormLt]
    have hrEq : (BitVec.ofNat 64 (((a >>> (64 - norm)).toNat * 2 ^ 64 + (a <<< norm).toNat) %
        (n <<< norm).toNat) >>> norm) = BitVec.ofNat 64 (a.toNat % n.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_shr_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (64 : BitVec 64) - norm = 64#64 - norm from rfl, huEq, hdEq]
      have hmodLt : a.toNat * 2 ^ norm.toNat % (n.toNat * 2 ^ norm.toNat) < 2 ^ 64 :=
        Nat.lt_trans (Nat.mod_lt _ (Nat.mul_pos hnPos (Nat.two_pow_pos _))) hdHi
      rw [Nat.mod_eq_of_lt hmodLt, scaled_mod_div a.toNat n.toNat (2 ^ norm.toNat)
        (Nat.two_pow_pos _), Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hnPos) n.isLt)]
    rwa [hrEq]

theorem n_ll_mod_preinv_norm_wp (Γ : Env)
    (hUdiv : Γ.Has "flint_udiv_qrnnd_preinv" udivQrnndPreinvSpec) :
    ∀ xs m Q X, nLlModPreinvNormSpec xs m Q X →
      Func.wp Γ n_ll_mod_preinv_norm.body xs m Q X := by
  rintro ⟨aHi, aLo, n, ninv, norm, ⟨⟩⟩ m Q X ⟨⟨hnPos, _, hnormLt, hdLo, hdHi, hinv⟩, haHi, hQ⟩
  dsimp only [Func.wp, n_ll_mod_preinv_norm, n_ll_mod_preinv_norm_body]
  wp_unfold
  refine ⟨fun hnorm0 => ?_, fun hnormNz => ?_⟩
  · have hn0 : norm.toNat = 0 := by have := congrArg BitVec.toNat hnorm0; simpa using this
    rw [hn0, Nat.pow_zero, Nat.mul_one] at hdLo hinv
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hUdiv _ m _ X ⟨hdLo, hinv, haHi, ?_⟩
    dsimp only; wp_unfold; exact hQ
  · have hnormPos : 0 < norm.toNat :=
      Nat.pos_of_ne_zero fun h0 => hnormNz (BitVec.eq_of_toNat_eq h0)
    have hsubLt : (64#64 - norm).toNat < 64 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change norm.toNat ≤ 64; omega)]
      change 64 - norm.toNat < 64; omega
    have hdEq : (n <<< norm).toNat = n.toNat * 2 ^ norm.toNat := bv64_shl_toNat hdHi
    have hhiFit : aHi.toNat * 2 ^ norm.toNat < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right haHi (Nat.two_pow_pos _)) hdHi
    have hsh := shl_or_shr_128 (hi := aHi) (lo := aLo) hnormPos hnormLt hhiFit
    have hpow : 2 ^ norm.toNat * 2 ^ (64 - norm.toNat) = 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hloDivLt : aLo.toNat / 2 ^ (64 - norm.toNat) < 2 ^ norm.toNat := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hpow]; exact aLo.isLt
    have hhiLt : ((aHi <<< norm) ||| (aLo >>> (64#64 - norm))).toNat < (n <<< norm).toNat := by
      rw [hsh.1, hdEq]
      have hle : (aHi.toNat + 1) * 2 ^ norm.toNat ≤ n.toNat * 2 ^ norm.toNat :=
        Nat.mul_le_mul_right _ haHi
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    rw [bv64_shl_mod64 hnormLt, bv64_shl_mod64 hnormLt, bv64_shl_mod64 hnormLt,
      bv64_shr_mod64 (k := 64 - norm) hsubLt]
    refine hUdiv _ m _ X ⟨by rw [hdEq]; exact hdLo, by rw [hdEq]; exact hinv, hhiLt, ?_⟩
    dsimp only; wp_unfold
    rw [bv64_shr_mod64 hnormLt]
    have hrEq : BitVec.ofNat 64 ((((aHi <<< norm) ||| (aLo >>> (64 - norm))).toNat * 2 ^ 64 +
        (aLo <<< norm).toNat) % (n <<< norm).toNat) >>> norm =
        BitVec.ofNat 64 ((aHi.toNat * 2 ^ 64 + aLo.toNat) % n.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [bv64_shr_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (64 : BitVec 64) - norm = 64#64 - norm from rfl, hsh.2, hdEq]
      have hmodLt : (aHi.toNat * 2 ^ 64 + aLo.toNat) * 2 ^ norm.toNat %
          (n.toNat * 2 ^ norm.toNat) < 2 ^ 64 :=
        Nat.lt_trans (Nat.mod_lt _ (Nat.mul_pos hnPos (Nat.two_pow_pos _))) hdHi
      rw [Nat.mod_eq_of_lt hmodLt, scaled_mod_div _ n.toNat (2 ^ norm.toNat) (Nat.two_pow_pos _),
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hnPos) n.isLt)]
    rwa [hrEq]

theorem n_ll_mod_preinv_wp (Γ : Env)
    (hMod : Γ.Has "n_mod2_preinv_norm" nMod2PreinvNormSpec)
    (hLl : Γ.Has "n_ll_mod_preinv_norm" nLlModPreinvNormSpec) :
    ∀ xs m Q X, nLlModPreinvSpec xs m Q X →
      Func.wp Γ n_ll_mod_preinv.body xs m Q X := by
  rintro ⟨aHi, aLo, n, ninv, ⟨⟩⟩ m Q X ⟨hnPos, hinv, hQ⟩
  have hP := nmodParamsOk_of_clz hnPos hinv
  dsimp only [Func.wp, n_ll_mod_preinv, n_ll_mod_preinv_body]
  wp_unfold
  refine wp_join_group (fun st m' =>
    m = m' ∧ st.1.toNat < n.toNat ∧ st.1.toNat % n.toNat = aHi.toNat % n.toNat) ?_ ?_
  · rintro _ ⟨hiRed, ⟨⟩⟩ m' ⟨rfl, hlt, hmodEq⟩
    dsimp only [Blocks.get_here] at hlt hmodEq ⊢
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hLl _ m _ X ⟨hP, hlt, ?_⟩
    dsimp only; wp_unfold
    have hEq : (hiRed.toNat * 2 ^ 64 + aLo.toNat) % n.toNat =
        (aHi.toNat * 2 ^ 64 + aLo.toNat) % n.toNat := by
      rw [Nat.add_mod, Nat.mul_mod, hmodEq, ← Nat.mul_mod, ← Nat.add_mod]
    rwa [hEq]
  · intro J hJ; wp_unfold
    refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hMod _ m _ X ⟨hP, ?_⟩
      dsimp only; wp_unfold
      have hmLt := Nat.mod_lt aHi.toNat hnPos
      have hto : (BitVec.ofNat 64 (aHi.toNat % n.toNat)).toNat = aHi.toNat % n.toNat :=
        bv64_ofNat_toNat_eq (Nat.lt_trans hmLt n.isLt)
      exact hJ _ m ⟨rfl, by rwa [hto], by rw [hto, Nat.mod_mod]⟩
    · have hltN : aHi.toNat < n.toNat := by simpa [BitVec.ule] using hlt
      exact hJ _ m ⟨rfl, hltN, rfl⟩

theorem n_mulmod2_preinv_norm_wp (Γ : Env)
    (hUdiv : Γ.Has "flint_udiv_qrnnd_preinv" udivQrnndPreinvSpec) :
    ∀ xs m Q X, nMulmod2PreinvNormSpec xs m Q X →
      Func.wp Γ n_mulmod2_preinv_norm.body xs m Q X := by
  rintro ⟨a, b, n, ninv, norm, ⟨⟩⟩ m Q X ⟨⟨hnPos, _, hnormLt, hdLo, hdHi, hinv⟩, ha, hb, hQ⟩
  dsimp only [Func.wp, n_mulmod2_preinv_norm, n_mulmod2_preinv_norm_body]
  wp_unfold
  have hdEq : (n <<< norm).toNat = n.toNat * 2 ^ norm.toNat := bv64_shl_toNat hdHi
  have haFit : a.toNat * 2 ^ norm.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)) hdHi
  have haEq : (a <<< norm).toNat = a.toNat * 2 ^ norm.toNat := bv64_shl_toNat haFit
  refine wp_umulw_mk _ _ _ fun lo hi hmul => ?_
  dsimp only [Arg.val] at hmul
  rw [bv64_shl_mod64 hnormLt] at hmul
  wp_unfold
  have hhiLt : hi.toNat < (n <<< norm).toNat := by
    rw [haEq] at hmul
    have hlt1 : a.toNat * 2 ^ norm.toNat * b.toNat < (n.toNat * 2 ^ norm.toNat) * 2 ^ 64 :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)) b.isLt
    have hlt2 : hi.toNat * 2 ^ 64 < (n.toNat * 2 ^ norm.toNat) * 2 ^ 64 := by omega
    rw [hdEq]; exact Nat.lt_of_mul_lt_mul_right hlt2
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  rw [bv64_shl_mod64 hnormLt]
  refine hUdiv _ m _ X ⟨by rw [hdEq]; exact hdLo, by rw [hdEq]; exact hinv, hhiLt, ?_⟩
  dsimp only; wp_unfold
  rw [bv64_shr_mod64 hnormLt]
  have hrEq : BitVec.ofNat 64 ((hi.toNat * 2 ^ 64 + lo.toNat) % (n <<< norm).toNat) >>> norm =
      BitVec.ofNat 64 ((a.toNat * b.toNat) % n.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_shr_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hmul, haEq, hdEq]
    have hcomm : a.toNat * 2 ^ norm.toNat * b.toNat = a.toNat * b.toNat * 2 ^ norm.toNat := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ norm.toNat), ← Nat.mul_assoc]
    rw [hcomm]
    have hmodLt : a.toNat * b.toNat * 2 ^ norm.toNat % (n.toNat * 2 ^ norm.toNat) < 2 ^ 64 :=
      Nat.lt_trans (Nat.mod_lt _ (Nat.mul_pos hnPos (Nat.two_pow_pos _))) hdHi
    rw [Nat.mod_eq_of_lt hmodLt, scaled_mod_div _ n.toNat (2 ^ norm.toNat) (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hnPos) n.isLt)]
  rwa [hrEq]

theorem n_mulmod2_preinv_wp (Γ : Env)
    (hMul : Γ.Has "n_mulmod2_preinv_norm" nMulmod2PreinvNormSpec) :
    ∀ xs m Q X, nMulmod2PreinvSpec xs m Q X →
      Func.wp Γ n_mulmod2_preinv.body xs m Q X := by
  rintro ⟨a, b, n, ninv, ⟨⟩⟩ m Q X ⟨hnPos, hinv, ha, hb, hQ⟩
  dsimp only [Func.wp, n_mulmod2_preinv, n_mulmod2_preinv_body]
  wp_unfold
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hMul _ m _ X ⟨nmodParamsOk_of_clz hnPos hinv, ha, hb, ?_⟩
  dsimp only; wp_unfold; exact hQ

theorem n_mulmod_precomp_shoup_preinv_wp (Γ : Env)
    (hUdiv : Γ.Has "flint_udiv_qrnnd_preinv" udivQrnndPreinvSpec) :
    ∀ xs m Q X, nMulmodPrecompShoupPreinvSpec xs m Q X →
      Func.wp Γ n_mulmod_precomp_shoup_preinv.body xs m Q X := by
  rintro ⟨w, n, ninv, norm, ⟨⟩⟩ m Q X ⟨⟨_, _, hnormLt, hdLo, hdHi, hinv⟩, hw, hQ⟩
  dsimp only [Func.wp, n_mulmod_precomp_shoup_preinv, n_mulmod_precomp_shoup_preinv_body]
  wp_unfold
  have hdEq : (n <<< norm).toNat = n.toNat * 2 ^ norm.toNat := bv64_shl_toNat hdHi
  have hwFit : w.toNat * 2 ^ norm.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos _)) hdHi
  have hwEq : (w <<< norm).toNat = w.toNat * 2 ^ norm.toNat := bv64_shl_toNat hwFit
  have hwLt : (w <<< norm).toNat < (n <<< norm).toNat := by
    rw [hwEq, hdEq]; exact Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos _)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  rw [bv64_shl_mod64 hnormLt, bv64_shl_mod64 hnormLt]
  refine hUdiv _ m _ X ⟨by rw [hdEq]; exact hdLo, by rw [hdEq]; exact hinv, hwLt, ?_⟩
  dsimp only; wp_unfold
  have hqEq : ((w <<< norm).toNat * 2 ^ 64 + 0) / (n <<< norm).toNat =
      shoupPrecomp w.toNat n.toNat := by
    rw [hwEq, hdEq, Nat.add_zero]
    have hcomm : w.toNat * 2 ^ norm.toNat * 2 ^ 64 = w.toNat * 2 ^ 64 * 2 ^ norm.toNat := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ norm.toNat), ← Nat.mul_assoc]
    rw [hcomm, scaled_div_eq _ _ _ (Nat.two_pow_pos _)]; rfl
  rwa [hqEq]

theorem n_mulmod_precomp_shoup_wp (Γ : Env)
    (hInv : Γ.Has "n_preinvert_limb_prenorm" nPreinvertLimbPrenormSpec)
    (hShoup : Γ.Has "n_mulmod_precomp_shoup_preinv" nMulmodPrecompShoupPreinvSpec) :
    ∀ xs m Q X, nMulmodPrecompShoupSpec xs m Q X →
      Func.wp Γ n_mulmod_precomp_shoup.body xs m Q X := by
  rintro ⟨w, n, ⟨⟩⟩ m Q X ⟨hnPos, hw, hQ⟩
  have hc := clz64_eq_nmodNorm hnPos
  dsimp only [Func.wp, n_mulmod_precomp_shoup, n_mulmod_precomp_shoup_body]
  wp_unfold
  have hdEq : (n <<< n.clz).toNat = n.toNat * 2 ^ n.clz.toNat := bv64_shl_toNat hc.2.2.2
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  rw [bv64_shl_mod64 hc.2.1]
  refine hInv _ m _ X ⟨by rw [hdEq]; exact hc.2.2.1, ?_⟩
  dsimp only
  have hmb := mollerInv_bounds hc.2.2.1 hc.2.2.2
  have hinvEq : (BitVec.ofNat 64 (mollerInv (n <<< n.clz).toNat)).toNat =
      mollerInv (n.toNat * 2 ^ nmodNorm n.toNat) := by
    rw [hdEq, bv64_ofNat_toNat_eq hmb.1, hc.1]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hShoup _ m _ X ⟨nmodParamsOk_of_clz hnPos hinvEq, hw, ?_⟩
  dsimp only; wp_unfold; exact hQ

theorem n_mulmod_shoup_wp (Γ : Env) :
    ∀ xs m Q X, nMulmodShoupSpec xs m Q X →
      Func.wp Γ n_mulmod_shoup.body xs m Q X := by
  rintro ⟨w, t, wPre, n, ⟨⟩⟩ m Q X ⟨hnPos, hnLe, hw, hpre, hQ⟩
  dsimp only [Func.wp, n_mulmod_shoup, n_mulmod_shoup_body]
  refine wp_umulw_mk _ _ _ fun lo q hmul => ?_
  dsimp only [Arg.val] at hmul
  have hS := mulmod_shoup_correct hnPos hnLe hw hpre hmul
  dsimp only at hS
  wp_unfold
  refine wp_join_group (fun st m' =>
    m = m' ∧ st.1 = if n ≤ w * t - q * n then w * t - q * n - n else w * t - q * n) ?_ ?_
  · rintro _ ⟨rF, ⟨⟩⟩ m' ⟨rfl, hrF⟩
    dsimp only [Blocks.get_here] at hrF ⊢; wp_unfold; rw [hrF, hS]; exact hQ
  · intro J hJ; wp_unfold
    refine ⟨fun hge => ?_, fun hlt => ?_⟩
    · have hle : n ≤ w * t - q * n := by rw [BitVec.le_def]; simpa [BitVec.ule] using hge
      exact hJ _ m ⟨rfl, by simp [hle]⟩
    · have hnle : ¬ n ≤ w * t - q * n := by rw [BitVec.le_def]; simpa [BitVec.ule] using hlt
      exact hJ _ m ⟨rfl, by simp [hnle]⟩

theorem n_powmod2_ui_preinv_norm_wp (Γ : Env)
    (hMul : Γ.Has "n_mulmod2_preinv_norm" nMulmod2PreinvNormSpec) :
    ∀ xs m Q X, nPowmod2UiPreinvNormSpec xs m Q X →
      Func.wp Γ n_powmod2_ui_preinv_norm.body xs m Q X := by
  rintro ⟨a, exp, n, ninv, norm, ⟨⟩⟩ m Q X ⟨hP, ha, hQ⟩
  have hnPos := hP.1
  dsimp only [Func.wp, n_powmod2_ui_preinv_norm, n_powmod2_ui_preinv_norm_body]
  wp_unfold
  refine ⟨fun hn1 => ?_, fun hne1 => ?_⟩
  · have hn1N : n.toNat = 1 := by have := congrArg BitVec.toNat hn1; simpa using this
    rw [hn1N, Nat.mod_one] at hQ; exact hQ
  · have hnGt1 : 1 < n.toNat := by
      have : n.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
      omega
    refine wp_loop_group (fun k st ml =>
      let res := st.1; let base := st.2.1; let e := st.2.2.1
      m = ml ∧ k = e.toNat ∧ res.toNat < n.toNat ∧ base.toNat < n.toNat ∧
      (res.toNat * base.toNat ^ e.toNat) % n.toNat = (a.toNat ^ exp.toNat) % n.toNat) ?_ ?_
    · rintro J _ ⟨res, base, e, ⟨⟩⟩ ml hBack ⟨rfl, rfl, hres, hbase, hinv⟩
      dsimp only [Blocks.get_here]
      dsimp only at hres hbase hinv
      wp_unfold
      refine ⟨fun heNz => ?_, fun he0 => ?_⟩
      · have hePos : 0 < e.toNat :=
          Nat.pos_of_ne_zero fun h0 => heNz (BitVec.eq_of_toNat_eq h0)
        refine wp_join_group (fun st m' =>
          m = m' ∧ st.1.toNat < n.toNat ∧
          (st.1.toNat * (base.toNat * base.toNat) ^ (e.toNat / 2)) % n.toNat =
            (a.toNat ^ exp.toNat) % n.toNat) ?_ ?_
        · rintro _ ⟨res', ⟨⟩⟩ m' ⟨rfl, hres', hinv'⟩
          dsimp only [Blocks.get_here] at hres' hinv' ⊢
          wp_unfold
          have heShr : (e >>> 1).toNat = e.toNat / 2 := by
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          refine wp_join_group (fun st m'' =>
            m = m'' ∧ st.1.toNat < n.toNat ∧
            (res'.toNat * st.1.toNat ^ (e >>> 1).toNat) % n.toNat =
              (a.toNat ^ exp.toNat) % n.toNat) ?_ ?_
          · rintro _ ⟨base', ⟨⟩⟩ m'' ⟨rfl, hbase', hinv''⟩
            dsimp only [Blocks.get_here] at hbase' hinv'' ⊢; wp_unfold
            exact hBack (e >>> 1).toNat (res', base', e >>> 1, ()) m
              (by dsimp only; omega) ⟨rfl, rfl, hres', hbase', hinv''⟩
          · intro Jb hJb; wp_unfold
            refine ⟨fun hne0 => ?_, fun heq0 => ?_⟩
            · apply wp_call_of_spec; dsimp only [vals, Arg.val]
              refine hMul _ m _ X ⟨hP, hbase, hbase, ?_⟩
              dsimp only; wp_unfold
              have hmodLt := Nat.mod_lt (base.toNat * base.toNat) hnPos
              have hto : (BitVec.ofNat 64 ((base.toNat * base.toNat) % n.toNat)).toNat =
                  (base.toNat * base.toNat) % n.toNat :=
                bv64_ofNat_toNat_eq (Nat.lt_trans hmodLt n.isLt)
              refine hJb _ m ⟨rfl, by rwa [hto], ?_⟩
              rw [hto, heShr, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
              exact hinv'
            · have he2Zero : e.toNat / 2 = 0 := by
                have := congrArg BitVec.toNat heq0; rw [heShr] at this; exact this
              refine hJb _ m ⟨rfl, hbase, ?_⟩
              dsimp only
              rw [heShr, he2Zero, Nat.pow_zero]
              rw [he2Zero, Nat.pow_zero] at hinv'
              exact hinv'
        · intro Jr hJr; wp_unfold
          have hbit : (e &&& 1#64).toNat = e.toNat % 2 := by
            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
          have hdm : e.toNat = 2 * (e.toNat / 2) + e.toNat % 2 := (Nat.div_add_mod e.toNat 2).symm
          have hpow2 : base.toNat ^ (2 * (e.toNat / 2)) =
              (base.toNat * base.toNat) ^ (e.toNat / 2) := by
            rw [Nat.pow_mul, Nat.pow_two]
          refine ⟨fun hodd => ?_, fun heven => ?_⟩
          · have hmod1 : e.toNat % 2 = 1 := by
              have hne : e.toNat % 2 ≠ 0 := fun h0 =>
                hodd (BitVec.eq_of_toNat_eq (by change (e &&& 1#64).toNat = 0; rw [hbit]; exact h0))
              omega
            apply wp_call_of_spec; dsimp only [vals, Arg.val]
            refine hMul _ m _ X ⟨hP, hres, hbase, ?_⟩
            dsimp only; wp_unfold
            have hmodLt := Nat.mod_lt (res.toNat * base.toNat) hnPos
            have hto : (BitVec.ofNat 64 ((res.toNat * base.toNat) % n.toNat)).toNat =
                (res.toNat * base.toNat) % n.toNat :=
              bv64_ofNat_toNat_eq (Nat.lt_trans hmodLt n.isLt)
            refine hJr _ m ⟨rfl, by rwa [hto], ?_⟩
            rw [hto, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
              ← hpow2, ← Nat.pow_succ', show (2 * (e.toNat / 2)).succ = e.toNat by omega]
            exact hinv
          · have hmod0 : e.toNat % 2 = 0 := by
              have := congrArg BitVec.toNat heven; simpa [hbit] using this
            refine hJr _ m ⟨rfl, hres, ?_⟩
            rw [← hpow2, show 2 * (e.toNat / 2) = e.toNat by omega]; exact hinv
      · have he0N : e.toNat = 0 := by have := congrArg BitVec.toNat he0; simpa using this
        rw [he0N, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hres] at hinv
        have hresBv : res = BitVec.ofNat 64 ((a.toNat ^ exp.toNat) % n.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [← hinv, bv64_ofNat_toNat_eq res.isLt]
        rwa [hresBv]
    · intro J hJ; wp_unfold
      refine hJ exp.toNat (1#64, a, exp, ()) m ⟨rfl, rfl, by simpa using hnGt1, ha, ?_⟩
      simp

theorem n_powmod2_ui_preinv_wp (Γ : Env)
    (hPow : Γ.Has "n_powmod2_ui_preinv_norm" nPowmod2UiPreinvNormSpec) :
    ∀ xs m Q X, nPowmod2UiPreinvSpec xs m Q X →
      Func.wp Γ n_powmod2_ui_preinv.body xs m Q X := by
  rintro ⟨a, exp, n, ninv, ⟨⟩⟩ m Q X ⟨hnPos, hinv, ha, hQ⟩
  dsimp only [Func.wp, n_powmod2_ui_preinv, n_powmod2_ui_preinv_body]
  wp_unfold
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hPow _ m _ X ⟨nmodParamsOk_of_clz hnPos hinv, ha, ?_⟩
  dsimp only; wp_unfold; exact hQ

/-! ## 4. `n_gcd_wp` & `n_gcdinv_wp` -/

theorem n_gcd_wp (Γ : Env) :
    ∀ xs m Q X, nGcdSpec xs m Q X → Func.wp Γ n_gcd.body xs m Q X := by
  rintro ⟨x, y, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.wp, n_gcd, n_gcd_body]
  refine wp_loop_group (fun k st ml =>
    m = ml ∧ k = st.2.1.toNat ∧ Nat.gcd st.1.toNat st.2.1.toNat = Nat.gcd x.toNat y.toNat) ?_ ?_
  · rintro J _ ⟨xc, yc, ⟨⟩⟩ ml hBack ⟨rfl, rfl, hgcd⟩
    dsimp only [Blocks.get_here]
    dsimp only at hgcd
    wp_unfold
    refine ⟨fun hyNz => ?_, fun hy0 => ?_⟩
    · have hyPos : 0 < yc.toNat := Nat.pos_of_ne_zero fun h0 => hyNz (BitVec.eq_of_toNat_eq h0)
      refine ⟨hyNz, ?_⟩
      wp_unfold
      have hmodTo : (xc % yc).toNat = xc.toNat % yc.toNat := BitVec.toNat_umod
      have hmodLt : xc.toNat % yc.toNat < yc.toNat := Nat.mod_lt _ hyPos
      refine hBack (xc % yc).toNat (yc, xc % yc, ()) m (by dsimp only; omega) ⟨rfl, rfl, ?_⟩
      dsimp only
      rw [hmodTo, Nat.gcd_comm yc.toNat (xc.toNat % yc.toNat), ← Nat.gcd_rec, Nat.gcd_comm]
      exact hgcd
    · have hy0N : yc.toNat = 0 := by have := congrArg BitVec.toNat hy0; simpa using this
      rw [hy0N, Nat.gcd_zero_right] at hgcd
      have hxcBv : xc = BitVec.ofNat 64 (Nat.gcd x.toNat y.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [← hgcd, bv64_ofNat_toNat_eq xc.isLt]
      rwa [hxcBv]
  · intro J hJ; wp_unfold; exact hJ y.toNat (x, y, ()) m ⟨rfl, rfl, rfl⟩

theorem n_gcdinv_wp (Γ : Env) :
    ∀ xs m Q X, nGcdinvSpec xs m Q X → Func.wp Γ n_gcdinv.body xs m Q X := by
  rintro ⟨sPtr, x, y, ⟨⟩⟩ m Q X ⟨oldS, R, hyPos, hxLt, hm, hQ⟩
  have hyLt := y.isLt
  dsimp only [Func.wp, n_gcdinv, n_gcdinv_body]
  refine wp_loop_group (fun k st ml =>
    let r0 := st.1; let r1 := st.2.1; let t0 := st.2.2.1; let t1 := st.2.2.2.1
    let par := st.2.2.2.2.1
    m = ml ∧ k = r1.toNat ∧
    r1.toNat < r0.toNat ∧ r0.toNat ≤ y.toNat ∧
    t0.toNat < y.toNat ∧ t1.toNat ≤ y.toNat ∧
    r0.toNat * t1.toNat + r1.toNat * t0.toNat = y.toNat ∧
    Nat.gcd r0.toNat r1.toNat = Nat.gcd x.toNat y.toNat ∧
    (par = 0#64 ∨ par = 1#64) ∧
    (if par.toNat = 0 then (t0.toNat * x.toNat + r0.toNat) % y.toNat = 0
      else r0.toNat % y.toNat = (t0.toNat * x.toNat) % y.toNat) ∧
    (if par.toNat = 0 then r1.toNat % y.toNat = (t1.toNat * x.toNat) % y.toNat
      else (t1.toNat * x.toNat + r1.toNat) % y.toNat = 0)) ?_ ?_
  · rintro J _ ⟨r0, r1, t0, t1, par, ⟨⟩⟩ ml hBack
      ⟨rfl, rfl, hr1Lt, hr0Le, ht0Lt, ht1Le, hdet, hgcd, hpar, hbez0, hbez1⟩
    dsimp only [Blocks.get_here]
    dsimp only at hr1Lt hr0Le ht0Lt ht1Le hdet hgcd hpar hbez0 hbez1
    wp_unfold
    refine ⟨fun hr1Nz => ?_, fun hr1Zero => ?_⟩
    · have hr1Pos : 0 < r1.toNat := Nat.pos_of_ne_zero fun h0 => hr1Nz (BitVec.eq_of_toNat_eq h0)
      refine ⟨hr1Nz, ?_⟩
      wp_unfold
      have hparNat : par.toNat = 0 ∨ par.toNat = 1 := by
        rcases hpar with rfl | rfl <;> simp
      have hstep := gcdinv_step_inv hr1Pos hdet hgcd hparNat hbez0 hbez1
      have hqTo : (r0 / r1).toNat = r0.toNat / r1.toNat := BitVec.toNat_udiv
      have hqr1Le : (r0.toNat / r1.toNat) * r1.toNat ≤ r0.toNat := by
        have := Nat.div_add_mod r0.toNat r1.toNat; rw [Nat.mul_comm] at this; omega
      have hqr1To : ((r0 / r1) * r1).toNat = (r0.toNat / r1.toNat) * r1.toNat := by
        rw [BitVec.toNat_mul, hqTo, Nat.mod_eq_of_lt (by omega)]
      have hr2To : (r0 - (r0 / r1) * r1).toNat = r0.toNat - (r0.toNat / r1.toNat) * r1.toNat := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hqr1To]; exact hqr1Le), hqr1To]
      have hqt1Le : (r0.toNat / r1.toNat) * t1.toNat ≤ y.toNat := by
        have := hstep.2.2.1; omega
      have hqt1To : ((r0 / r1) * t1).toNat = (r0.toNat / r1.toNat) * t1.toNat := by
        rw [BitVec.toNat_mul, hqTo, Nat.mod_eq_of_lt (by omega)]
      have ht2To : (t0 + (r0 / r1) * t1).toNat = t0.toNat + (r0.toNat / r1.toNat) * t1.toNat := by
        rw [BitVec.toNat_add, hqt1To, Nat.mod_eq_of_lt (by have := hstep.2.2.1; omega)]
      have ht1LtY : t1.toNat < y.toNat := by
        have hr0Ge2 : 2 ≤ r0.toNat := by omega
        have : 2 * t1.toNat ≤ r0.toNat * t1.toNat := Nat.mul_le_mul_right t1.toNat hr0Ge2
        omega
      have hpar' : (par ^^^ 1#64) = 0#64 ∨ (par ^^^ 1#64) = 1#64 := by
        rcases hpar with rfl | rfl <;> decide
      have hpar'Nat : (par ^^^ 1#64).toNat = if par.toNat = 0 then 1 else 0 := by
        rcases hpar with rfl | rfl <;> decide
      refine hBack (r0 - (r0 / r1) * r1).toNat
        (r1, r0 - (r0 / r1) * r1, t1, t0 + (r0 / r1) * t1, par ^^^ 1#64, ()) m
        (by dsimp only; rw [hr2To]; exact hstep.1)
        ⟨rfl, rfl, by dsimp only; rw [hr2To]; exact hstep.1, by dsimp only; omega, ht1LtY,
          by dsimp only; rw [ht2To]; exact hstep.2.2.1,
          by dsimp only; rw [ht2To, hr2To]; exact hstep.2.1,
          by dsimp only; rw [hr2To]; exact hstep.2.2.2.1,
          hpar',
          by dsimp only; rw [hpar'Nat]; exact hstep.2.2.2.2.2.1,
          by dsimp only; rw [hpar'Nat, ht2To, hr2To]; exact hstep.2.2.2.2.2.2⟩
    · have hr1N : r1.toNat = 0 := by have := congrArg BitVec.toNat hr1Zero; simpa using this
      rw [hr1N, Nat.gcd_zero_right] at hgcd
      have hr0Bv : r0 = BitVec.ofNat 64 (Nat.gcd x.toNat y.toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [← hgcd, bv64_ofNat_toNat_eq r0.isLt]
      refine wp_join_group (fun _ m' =>
        ∃ s : BitVec 64, s.toNat < y.toNat ∧
          (s.toNat * x.toNat) % y.toNat = r0.toNat % y.toNat ∧
          (cell (t := i64) sPtr s ⋆ R) m') ?_ ?_
      · rintro _ ⟨⟩ m' ⟨s, hsLt, hsBez, hm'⟩
        dsimp only [Blocks.get_here]; wp_unfold
        rw [hr0Bv]; exact hQ s m' hsLt (by rwa [← hgcd]) hm'
      · intro Js hJs; wp_unfold
        refine wp_join_group (fun _ m' =>
          m = m' ∧ (t0.toNat * x.toNat) % y.toNat = r0.toNat % y.toNat) ?_ ?_
        · rintro _ ⟨⟩ m' ⟨rfl, ht0Bez⟩
          dsimp only [Blocks.get_here]; wp_unfold
          obtain ⟨hok, hm'⟩ := store_cell t0 (by decide) hm
          exact ⟨hok, hJs () _ ⟨t0, ht0Lt, ht0Bez, hm'⟩⟩
        · intro Jt hJt; wp_unfold
          refine ⟨fun hpar1 => ?_, fun hpar0 => ?_⟩
          · have hp1 : par.toNat = 1 := by have := congrArg BitVec.toNat hpar1; simpa using this
            simp only [hp1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hbez0
            exact hJt () m ⟨rfl, hbez0.symm⟩
          · have hp0 : par = 0#64 := by
              rcases hpar with rfl | rfl
              · rfl
              · exact absurd rfl hpar0
            have hp0N : par.toNat = 0 := by rw [hp0]; rfl
            simp only [hp0N, ↓reduceIte] at hbez0
            refine ⟨fun ht0z => ?_, fun ht0nz => ?_⟩
            · have ht0N : t0.toNat = 0 := by have := congrArg BitVec.toNat ht0z; simpa using this
              rw [ht0N, Nat.zero_mul, Nat.zero_add] at hbez0
              exact hJt () m ⟨rfl, by rw [ht0N, Nat.zero_mul, Nat.zero_mod, hbez0]⟩
            · have ht0Pos : 0 < t0.toNat :=
                Nat.pos_of_ne_zero fun h0 => ht0nz (BitVec.eq_of_toNat_eq h0)
              have hsTo : (y - t0).toNat = y.toNat - t0.toNat := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
              have hsBez : ((y - t0).toNat * x.toNat) % y.toNat = r0.toNat % y.toNat := by
                rw [hsTo]
                have h1 : (y.toNat - t0.toNat) * x.toNat + t0.toNat * x.toNat =
                    y.toNat * x.toNat := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                have h2 : ((y.toNat - t0.toNat) * x.toNat % y.toNat +
                    (t0.toNat * x.toNat) % y.toNat) % y.toNat =
                    (r0.toNat % y.toNat + (t0.toNat * x.toNat) % y.toNat) % y.toNat := by
                  rw [← Nat.add_mod, ← Nat.add_mod, h1, Nat.mul_mod_right,
                    Nat.add_comm r0.toNat, hbez0]
                exact mod_add_cancel_right hyPos h2
              obtain ⟨hok, hm'⟩ := store_cell (y - t0) (by decide) hm
              exact ⟨hok, hJs () _ ⟨y - t0, by rw [hsTo]; omega, hsBez, hm'⟩⟩
  · intro J hJ; wp_unfold
    refine hJ x.toNat (y, x, 0#64, 1#64, 0#64, ()) m
      ⟨rfl, rfl, hxLt, Nat.le_refl _, hyPos, hyPos, by simp, Nat.gcd_comm _ _, Or.inl rfl,
        by simp, by simp⟩

end

end LeanQbe.T.Examples.Flint.Proofs
