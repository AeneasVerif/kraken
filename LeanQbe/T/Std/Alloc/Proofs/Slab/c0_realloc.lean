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
# WP Soundness Proof for `c0_realloc` (`Proofs/Slab/c0_realloc.lean`)

Verifies `c0_realloc_body` against `c0ReallocSpec` (`Γ`-parametric, `framecalc.check true`,
`<= std3`). Covers `p == 0` delegation, `new_sz == 0` free, in-place same-class/half-large keep,
and relocate (`c0_malloc` + `c0_copy_bytes` + `c0_free`) with verbatim `min(oldCap, newSz)` prefix
preservation and OOM preservation of the original block.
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

private theorem allocMap_insert_erase_self {live : AllocMap} {p : BitVec 64} {cap : Nat}
    (hl : live p = some cap) : (live.erase p).insert p cap = live := by
  funext q
  by_cases hq : q = p
  · subst hq; rw [AllocMap.insert_self, hl]
  · rw [AllocMap.insert_ne _ hq, AllocMap.erase_ne _ hq]

private theorem allocMap_erase_insert_comm {live : AllocMap} {p p2 : BitVec 64} {newCap : Nat}
    (hne : p2 ≠ p) : (live.insert p2 newCap).erase p = (live.erase p).insert p2 newCap := by
  funext q
  by_cases hqp : q = p
  · subst hqp
    rw [AllocMap.erase_self, AllocMap.insert_ne _ (Ne.symm hne), AllocMap.erase_self]
  · by_cases hqp2 : q = p2
    · subst hqp2
      rw [AllocMap.erase_ne _ hne, AllocMap.insert_self, AllocMap.insert_self]
    · rw [AllocMap.erase_ne _ hqp, AllocMap.insert_ne _ hqp2, AllocMap.insert_ne _ hqp2,
        AllocMap.erase_ne _ hqp]

private theorem sep_swap12_ra (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem ra_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by rwa [sep_assoc] at h

private theorem ra_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := by rwa [← sep_assoc] at h

private theorem ra_to_copy {Inv Reg B1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ Reg ⋆ (B1 ⋆ R)) m) : (B1 ⋆ Reg ⋆ (Inv ⋆ R)) m := by
  have h0 : (Inv ⋆ (Reg ⋆ (B1 ⋆ R))) m := by simpa only [sep_assoc] using h
  rw [sep_swap12_ra Reg B1, sep_swap12_ra Inv B1, sep_swap12_ra Inv Reg] at h0
  simpa only [sep_assoc] using h0

private theorem ra_from_copy {B1 B2 Inv R : Mem 64 → Prop} {m : Mem 64}
    (h : (B1 ⋆ B2 ⋆ (Inv ⋆ R)) m) : (Inv ⋆ B1 ⋆ (B2 ⋆ R)) m := by
  have h0 : (B1 ⋆ (B2 ⋆ (Inv ⋆ R))) m := by simpa only [sep_assoc] using h
  rw [sep_swap12_ra B2 Inv, sep_swap12_ra B1 Inv] at h0
  simpa only [sep_assoc] using h0

private theorem bytes_sep_to_region {p : BitVec 64} {bs : List UInt8} {cap : Nat}
    {P R : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs.length = cap) (hm : (P ⋆ bytes p bs ⋆ R) m) :
    (P ⋆ region p cap ⋆ R) m := by
  have hm1 : (bytes p bs ⋆ (P ⋆ R)) m := by rwa [sep_comm P (bytes p bs), sep_assoc] at hm
  have hm2 : (region p cap ⋆ (P ⋆ R)) m :=
    sep_mono (fun _ hx => by rw [← hlen]; exact bytes_to_region hx) hm1
  rwa [← sep_assoc, sep_comm (region p cap) P] at hm2

public section

/-- Canonical `Γ`-parametric WP soundness proof for `c0_realloc`. -/
theorem c0_realloc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_malloc" c0MallocSpec)
    (hFree : Γ.Has "c0_free" c0FreeSpec)
    (hUsable : Γ.Has "c0_malloc_usable_size" c0MallocUsableSizeSpec)
    (hSizeToClass : Γ.Has "c0_size_to_class" c0SizeToClassSpec)
    (hStride : Γ.Has "c0_slab_stride" c0SlabStrideSpec)
    (hCopy : Γ.Has "c0_copy_bytes" c0CopyBytesSpec) :
    ∀ (xs : Tup Val c0_realloc.as) (m : Mem 64) (Q : Post c0_realloc.rs) (X : XPost),
    c0ReallocSpec xs m Q X → Func.wp Γ c0_realloc.body xs m Q X := by
  dsimp [c0_realloc]
  rintro ⟨h, p, newSz, ⟨⟩⟩ m Q X hspec
  dsimp only [c0ReallocSpec] at hspec
  unfold Func.wp c0_realloc_body
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hspec
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        exact hspec
  · rw [ite_eq_right hp0] at hspec
    rcases hspec with ⟨poolBase, poolCap, live, R, oldCap, bs, hlive, hbs_len, hm, hbranch⟩
    by_cases hsz0 : newSz = 0#64
    · rw [ite_eq_left hsz0] at hbranch
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, live, R, ?_⟩
          rw [ite_eq_right hp0]
          refine ⟨oldCap, hlive, bytes_sep_to_region hbs_len hm, fun m1 hm1 => ?_⟩
          sym => fsteps; tactic => exact hm1
    · rw [ite_eq_right hsz0] at hbranch
      have ⟨_, hp_al, hold16, hold_al, hfit64⟩ :
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ 16 ≤ oldCap ∧ oldCap % 16 = 0 ∧
            p.toNat + oldCap < 2 ^ 64 := by
        have hm' := ra_assoc_r hm
        rcases sep_ex_l.mp hm' with ⟨st, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hawf, hm1⟩
        rcases sep_pure_l.mp hm1 with ⟨hlive_st, _⟩
        exact liveAt_some_bounds hawf.1 (by rw [hlive_st]; exact hlive)
      have hinplace : ∀ (hle : newSz.toNat ≤ oldCap), Q (p, ()) m := fun hle =>
        hbranch p m (Or.inr ⟨oldCap, bs, hp0, hp_al, hle, Nat.le_max_left _ _, hold16, hold_al,
          hfit64, AllocMap.erase_self live p, hbs_len, rfl,
          by rw [allocMap_insert_erase_self hlive]; exact hm⟩)
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hUsable; dsimp only [vals, Arg.val]
          refine ⟨poolBase, poolCap, live, bytes p bs ⋆ R, ra_assoc_r hm, ?_⟩
          intro oldCapBv holdBv
          have hold_eq : oldCapBv.toNat = oldCap := by
            rw [ite_eq_right hp0, hlive] at holdBv; exact holdBv
          have hold_ne0 : oldCapBv ≠ 0#64 := fun hz => by
            have := congrArg BitVec.toNat hz; rw [hold_eq] at this; simp at this; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Join point after `if (new_sz <= old_cap) { ... }` -> relocate path.
              refine wp_join_state0 (α := Unit) (fun _ m1 => m1 = m) ?_ ?_
              · intro _J _ m1 hm1_eq
                subst hm1_eq
                apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
                refine ⟨poolBase, poolCap, live, bytes p bs ⋆ R, ra_assoc_r hm, ?_⟩
                intro p2 m1 hres
                rcases hres with ⟨rfl, hoom, hm1⟩ |
                    ⟨newCap, hp2_ne, hp2_al, hnew_ge, hnew_ac, hnew16, hnew_al, hnew_fit,
                      hp2_none, hm1⟩
                · sym =>
                    fsteps
                    tactic => exact hbranch 0#64 m1 (Or.inl ⟨rfl, hoom, ra_assoc_l hm1⟩)
                · have hp2_ne_p : p2 ≠ p := fun heq => by
                    rw [heq, hlive] at hp2_none; nomatch hp2_none
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun cl => cl)
                        (fun cl m' => m' = m1 ∧ cl.toNat = min oldCap newSz.toNat) ?_ ?_
                      · intro _J copyLen m' ⟨hm'_eq, hcl⟩
                        subst hm'_eq
                        apply wp_call_of_spec; apply hCopy; dsimp only [vals, Arg.val]
                        refine ⟨bs, newCap,
                          AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 newCap) ⋆ R,
                          by rw [hcl, hbs_len]; exact Nat.min_le_left _ _,
                          by rw [hcl]; exact Nat.le_trans (Nat.min_le_right _ _) hnew_ge,
                          by omega, by omega, ra_to_copy hm1, ?_⟩
                        intro bs2 m2 hbs2_len hbs2_take hm2
                        rw [hcl] at hbs2_take
                        have hm2_free :
                            (AllocHeapInv h poolBase poolCap (AllocMap.insert live p2 newCap) ⋆
                              region p oldCap ⋆ (bytes p2 bs2 ⋆ R)) m2 :=
                          bytes_sep_to_region hbs_len (ra_from_copy hm2)
                        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                        refine ⟨poolBase, poolCap, AllocMap.insert live p2 newCap, bytes p2 bs2 ⋆ R,
                          ?_⟩
                        rw [ite_eq_right hp0]
                        refine ⟨oldCap,
                          by rw [AllocMap.insert_ne _ (Ne.symm hp2_ne_p)]; exact hlive,
                          hm2_free, fun m3 hm3 => ?_⟩
                        rw [allocMap_erase_insert_comm hp2_ne_p] at hm3
                        sym =>
                          fsteps
                          tactic =>
                            exact hbranch p2 m3 (Or.inr ⟨newCap, bs2, hp2_ne, hp2_al, hnew_ge,
                              hnew_ac ▸ Nat.le_max_right _ _, hnew16, hnew_al, hnew_fit,
                              by rw [AllocMap.erase_ne _ hp2_ne_p]; exact hp2_none,
                              hbs2_len, hbs2_take, ra_assoc_l hm3⟩)
                      · intro J hJ
                        sym =>
                          fsteps
                          · tactic => exact ⟨rfl, by rw [hold_eq] at hc; omega⟩
                          · tactic => exact ⟨rfl, by rw [hold_eq] at hc ⊢; omega⟩
              · intro J hJ
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hle_nat : newSz.toNat ≤ oldCap := by rw [hold_eq] at hc; exact hc
                      refine wp_join_state0 (α := Unit) (fun _ m1 => m1 = m)
                        (fun _ _ m1 hm1 => by rw [hm1]; sym => fsteps; tactic => exact hJ () m rfl)
                        ?_
                      intro J2 hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            apply wp_call_of_spec; apply hSizeToClass
                            dsimp only [vals, Arg.val, c0SizeToClassSpec]
                            intro newSc _ _
                            apply wp_call_of_spec; apply hStride
                            dsimp only [vals, Arg.val, c0SlabStrideSpec]
                            sym =>
                              fsteps
                              · tactic => exact hinplace hle_nat
                              · tactic => exact hJ2 () m rfl
                        · ftactic => exact hinplace hle_nat
                        · ftactic => exact hJ2 () m rfl
                  · ftactic => exact hJ () m rfl

end

end LeanQbe.T.Std.Alloc.Proofs.Slab
