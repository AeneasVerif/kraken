module

public import LeanQbe.T.Examples.Kissat.Src.Tiers
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_tiers_init
public import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Tiers

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Tiers
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers

public theorem kissat_tiers_init_wp_gen (Γ : Env)
    {Ok : BitVec 64 → BitVec 64 → (Mem 64 → Prop) → Prop} :
    ∀ xs m Q X, initSpecFor Ok xs m Q X → Func.wp Γ kissat_tiers_init_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, R, hok, _hok_pred, hm, hQ⟩
  have hext_len : ext.length = 288 := hok
  rw [wmMem_false_eq, show m6SwitchedOff = 560#64 from rfl] at hm
  let ZeroInv : Tup Val [i64] → Mem 64 → Prop := fun p m' =>
    ∃ cur, cur.length = 288 ∧ p.1.toNat ≤ 288 ∧
      (∀ j, j < p.1.toNat → cur[j]? = some 0#64) ∧
      (array64 (hp - 2304#64) cur ⋆ cell64 (hp + 560#64) sw ⋆ R) m'
  let μ : Tup Val [i64] → Mem 64 → Nat := fun p _ => 288 - p.1.toNat
  unfold Func.wp kissat_tiers_init_body
  sym =>
    fsteps_nogrp
    ftactic => (
      refine wp_loop_inv ZeroInv μ ?_ ?_
      · intro J hJ
        sym =>
          fsteps_nogrp
          ftactic => (
            refine ⟨ext, hext_len, by decide,
              fun j hj => by simp at hj, ?_⟩
            framecalc)
      · intro J xs' m' ⟨cur, hlen, hle, hzero, hm'⟩ hrec
        by_cases hlt : xs'.1.toNat < 288
        · have hidx : (xs'.1 * 8#64).toNat / 8 = xs'.1.toNat := by
            rw [BitVec.toNat_mul, show (8#64).toNat = 8 from rfl]
            omega
          sym =>
            fsteps_nogrp
            all_goals ftactic => (
              first
              | (exfalso; rw [BitVec.lt_def] at *; contradiction)
              | (dsimp only [μ]
                 rw [BitVec.toNat_add, show BitVec.toNat (1 : BitVec 64) = 1 from rfl]
                 omega)
              | (rename_i _ pk pk_h _ _
                 refine ⟨pk, by omega,
                   by rw [BitVec.toNat_add, show BitVec.toNat (1 : BitVec 64) = 1 from rfl]; omega,
                   ?_, by framecalc⟩
                 intro j hj
                 rw [pk_h, hidx]
                 by_cases hje : j = xs'.1.toNat
                 · subst hje; rw [List.getElem?_set_self (by omega)]
                 · rw [List.getElem?_set_ne (Ne.symm hje)]
                   exact hzero j
                     (by
                       rw [BitVec.toNat_add, show BitVec.toNat (1 : BitVec 64) = 1 from rfl] at hj
                       omega)))
        · have heq288 : xs'.1.toNat = 288 := by omega
          have hrep : cur = List.replicate 288 0#64 := by
            refine List.ext_getElem (by simp only [hlen, List.length_replicate]) (fun j hj1 _ => ?_)
            have hzj := hzero j (by omega)
            rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hzj
            simp only [hzj, List.getElem_replicate]
          rw [hrep] at hm'
          sym =>
            fsteps_nogrp
            all_goals ftactic => (
              first
              | (exfalso; rw [BitVec.lt_def] at *; contradiction)
              | (rw [wmMem_false_eq, show m6SwitchedOff = 560#64 from rfl]
                 rename_i _ pk10 h10 _ _ _ pk9 h9 _ _ _ pk8 h8 _ _ _ pk7 h7 _ _ _ pk6 h6 _ _ _
                   pk5 h5 _ _ _ pk4 h4 _ _ _ pk3 h3 _ _ _ pk2 h2 _ _ _ pk1 h1 _ _ _ pk0 h0 _ hm_fin
                 rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hm_fin
                 have h_eq_init :
                     (((((((((((List.replicate 288 0#64).set (8 / 8)
                       (9223372036854775808#64 ||| (sw &&& 127#64) <<< 56)).set (48 / 8)
                       4607182418800017408#64).set (56 / 8) 4607182418800017408#64).set (64 / 8)
                       2#64).set (72 / 8) 2#64).set (80 / 8) 6#64).set (88 / 8) 6#64).set (104 / 8)
                       2#64).set (192 / 8) 0#64).set (200 / 8) 0#64).set (0 / 8)
                       5563713847938078769#64 = m6InitExt sw := by
                   unfold m6InitExt m6ExtWords m6WDrState m6WDrSe m6WTier1 m6WTier2 m6WGlueIntv
                     m6WWmBase m6WMagic m6Magic
                   rfl
                 rw [← h_eq_init]
                 framecalc)))

public theorem kissat_tiers_init_wp (Γ : Env) :
    ∀ xs m Q X, tiersInitSpec xs m Q X → Func.wp Γ kissat_tiers_init_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨sw, ext, R, hok, hm, hQ⟩
  exact kissat_tiers_init_wp_gen Γ (Ok := fun _ _ _ => True) (hp, ()) m Q X
    ⟨sw, ext, R, hok, True.intro, hm, hQ⟩

end LeanQbe.T.Examples.Kissat.Proofs.Tiers
