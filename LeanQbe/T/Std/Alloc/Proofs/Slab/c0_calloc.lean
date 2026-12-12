/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.Slab
public import LeanQbe.T.Std.Alloc.Spec.Slab
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proofs for `c0_calloc` & `c0_freezero` (`Proofs/Slab/c0_calloc.lean`)

Verifies `c0_calloc_body` (`c0CallocSpec` — overflow-checked `c0_umul128` multiply + zero-fill)
and `c0_freezero_body` (`c0FreezeroSpec` — zero-before-free), `Γ`-parametric (`framecalc.check`,
`<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.Alloc.Proofs.Slab

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Std.Alloc.Src.Slab
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem sep_swap12_ca {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rwa [sep_comm A B, sep_assoc] at h

private theorem sep_assoc_r_ca {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by rwa [sep_assoc] at h

private theorem sep_unswap12_ca {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rwa [← sep_assoc, sep_comm B A] at h

private theorem umul64_hi_toNat (a b : BitVec 64) :
    (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have hlt : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hlt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv]

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_calloc`. -/
theorem c0_calloc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_malloc" c0MallocSpec)
    (hUsable : Γ.Has "c0_malloc_usable_size" c0MallocUsableSizeSpec)
    (hZero : Γ.Has "c0_zero_words" c0ZeroWordsSpec) :
    ∀ (xs : Tup Val c0_calloc.as) (m : Mem 64) (Q : Post c0_calloc.rs) (X : XPost),
    c0CallocSpec xs m Q X → Func.wp Γ c0_calloc.body xs m Q X := by
  dsimp [c0_calloc]
  rintro ⟨h, nmemb, esz, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hm_inv, hQ⟩
  unfold Func.wp c0_calloc_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hovf : 2 ^ 64 ≤ nmemb.toNat * esz.toNat :=
          Classical.byContradiction fun hlt => by
            have hdiv : nmemb.toNat * esz.toNat / 2 ^ 64 = 0 :=
              Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
            apply hc
            apply BitVec.eq_of_toNat_eq
            rw [umul64_hi_toNat, hdiv]; rfl
        exact Or.inl ⟨rfl, Or.inl hovf, hm_inv⟩
    · ftactic =>
        have hfit : nmemb.toNat * esz.toNat < 2 ^ 64 :=
          Classical.byContradiction fun hge => by
            have h0 := congrArg BitVec.toNat hc
            rw [umul64_hi_toNat] at h0
            change nmemb.toNat * esz.toNat / 2 ^ 64 = 0 at h0
            have h1 : 1 ≤ nmemb.toNat * esz.toNat / 2 ^ 64 :=
              Nat.div_pos (Nat.le_of_not_lt hge) (by decide)
            omega
        have htot : (nmemb * esz).toNat = nmemb.toNat * esz.toNat := by
          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hfit]
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine ⟨poolBase, poolCap, live, R, hm_inv, ?_⟩
        intro p m1 hres
        rcases hres with ⟨rfl, hoom, hm1⟩ |
            ⟨cap, hp_ne, hp_al, hcap_ge, hcap_ac, hcap16, hcap_al, hfit64, hnone, hm1⟩
        · sym =>
            fsteps
            tactic =>
              rw [htot] at hoom
              exact Or.inl ⟨rfl, Or.inr hoom, hm1⟩
        · sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hUsable; dsimp only [vals, Arg.val]
              refine ⟨poolBase, poolCap, AllocMap.insert live p cap, region p cap ⋆ R,
                sep_assoc_r_ca hm1, ?_⟩
              intro capBv hcapBv
              have hcap_eq : capBv.toNat = cap := by
                rw [ite_eq_right hp_ne, AllocMap.insert_self] at hcapBv
                exact hcapBv
              apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
              refine ⟨AllocHeapInv h poolBase poolCap (AllocMap.insert live p cap) ⋆ R,
                by rw [hcap_eq]; omega,
                by rw [hcap_eq]; exact sep_swap12_ca hm1, ?_⟩
              intro m2 hm2
              rw [hcap_eq] at hm2
              rw [htot] at hcap_ge hcap_ac
              sym =>
                fsteps
                tactic =>
                  exact Or.inr ⟨cap, hfit, hp_ne, hp_al, hcap_ge, hcap_ac, hcap16, hcap_al, hfit64,
                    hnone, sep_unswap12_ca hm2⟩

/-- Canonical `Γ`-parametric WP soundness proof for `c0_freezero`. -/
theorem c0_freezero_wp (Γ : Env)
    (hUsable : Γ.Has "c0_malloc_usable_size" c0MallocUsableSizeSpec)
    (hZero : Γ.Has "c0_zero_words" c0ZeroWordsSpec)
    (hTryFree : Γ.Has "c0_try_free" c0TryFreeSpec) :
    ∀ (xs : Tup Val c0_freezero.as) (m : Mem 64) (Q : Post c0_freezero.rs) (X : XPost),
    c0FreezeroSpec xs m Q X → Func.wp Γ c0_freezero.body xs m Q X := by
  dsimp [c0_freezero]
  rintro ⟨h, p, ⟨⟩⟩ m Q X ⟨poolBase, poolCap, live, R, hbranch⟩
  unfold Func.wp c0_freezero_body
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hbranch
    rcases hbranch with ⟨hm, hQ⟩
    apply wp_call_of_spec; apply hUsable; dsimp only [vals, Arg.val]
    refine ⟨poolBase, poolCap, live, R, hm, ?_⟩
    intro capBv hcapBv
    have hcap0 : capBv = 0#64 :=
      BitVec.eq_of_toNat_eq (by rw [ite_eq_left hp0] at hcapBv; exact hcapBv)
    sym =>
      fsteps
      ftactic =>
        apply wp_call_of_spec; apply hTryFree; dsimp only [vals, Arg.val]
        refine ⟨poolBase, poolCap, live, R, ?_⟩
        rw [ite_eq_left hp0]; exact ⟨hm, hQ⟩
  · rw [ite_eq_right hp0] at hbranch
    cases hlp : live p with
    | none =>
      rw [hlp] at hbranch; rcases hbranch with ⟨hm, hQ⟩
      apply wp_call_of_spec; apply hUsable; dsimp only [vals, Arg.val]
      refine ⟨poolBase, poolCap, live, R, hm, ?_⟩
      intro capBv hcapBv
      have hcap0 : capBv = 0#64 :=
        BitVec.eq_of_toNat_eq (by rw [ite_eq_right hp0, hlp] at hcapBv; exact hcapBv)
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hTryFree; dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, live, R, ?_⟩
          rw [ite_eq_right hp0, hlp]; exact ⟨hm, hQ⟩
    | some cap =>
      rw [hlp] at hbranch; rcases hbranch with ⟨hm, hQ⟩
      have ⟨hcap16, hcap_mod8⟩ : 16 ≤ cap ∧ cap % 8 = 0 := by
        have hm' := sep_assoc_r_ca hm
        rcases sep_ex_l.mp hm' with ⟨st, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hawf, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hlive, _⟩
        have hst_p : st.liveAt p = some cap := by rw [hlive]; exact hlp
        have hbounds := liveAt_some_bounds hawf.1 hst_p
        omega
      apply wp_call_of_spec; apply hUsable; dsimp only [vals, Arg.val]
      refine ⟨poolBase, poolCap, live, region p cap ⋆ R, sep_assoc_r_ca hm, ?_⟩
      intro capBv hcapBv
      have hcap_eq : capBv.toNat = cap := by
        rw [ite_eq_right hp0, hlp] at hcapBv; exact hcapBv
      have hcap_pos : 0 < capBv.toNat := by omega
      sym =>
        fsteps
        ftactic =>
          apply wp_call_of_spec; apply hZero; dsimp only [vals, Arg.val]
          refine ⟨AllocHeapInv h poolBase poolCap live ⋆ R,
            by rw [hcap_eq]; exact hcap_mod8,
            by rw [hcap_eq]; exact sep_swap12_ca hm, ?_⟩
          intro m1 hm1
          rw [hcap_eq] at hm1
          have hm1_reg : (AllocHeapInv h poolBase poolCap live ⋆ region p cap ⋆ R) m1 :=
            sep_unswap12_ca (sep_mono (fun _ hx => by
              have hr := bytes_to_region hx
              rwa [List.length_replicate] at hr) hm1)
          sym =>
            fsteps
            ftactic =>
              apply wp_call_of_spec; apply hTryFree; dsimp only [vals, Arg.val]
              refine ⟨poolBase, poolCap, live, R, ?_⟩
              rw [ite_eq_right hp0, hlp]; exact ⟨hm1_reg, hQ⟩

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
