/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_read_u32
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_count_atoms
public import LeanQbe.T.Examples.Bitblast.Spec.Validate.bv_validate_node
public import LeanQbe.T.Examples.Bitblast.Src.Validate
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Bvp1
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `bv_validate` (`Proofs.Validate.bv_validate`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Validate

open LeanQbe.T LeanQbe.T.FC Std.ExtHashMap
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Validate
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

open scoped LeanQbe.T.C0Grind

c0_subexpr! valTailSub from bv_validate_body at
  [letSkip 1, jnzF, letSkip 1, jnzF,
   letSkip 2, jnzF, letSkip 2, jnzF,
   callSkip 2, letSkip 1, jnzF, letSkip 1, jnzF,
   callSkip 4, letSkip 1, jnzF, letSkip 1, jnzF]

private theorem bv64_and3_eq_zero (x : BitVec 64) :
    (x &&& 3#64).toNat = 0 ↔ x.toNat % 4 = 0 := by
  have h1 : (x &&& 3#64).toNat = x.toNat % 4 := by
    rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [h1]

private theorem u64max_sub_bv (p : BitVec 64) :
    (18446744073709551615 : BitVec 64) - p = BitVec.ofNat 64 (2 ^ 64 - 1 - p.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hp := p.isLt
  have hmax : (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  have hle : p ≤ (18446744073709551615 : BitVec 64) := by
    rw [BitVec.le_def, hmax]; generalize (2 ^ 64 : Nat) = M at *; c0_grind
  have hlt : 2 ^ 64 - 1 - p.toNat < 2 ^ 64 := by generalize (2 ^ 64 : Nat) = M at *; c0_grind
  rw [BitVec.toNat_sub_of_le hle, hmax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem val_u32_zext64 (x : Nat) (hx : x < 2 ^ 32) :
    ((BitVec.ofNat 32 x).setWidth 64).toNat = x := by
  rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

private theorem val_nodesOff_eq (nv nc : Nat) (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) :
    ((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
      (BitVec.ofNat 32 nc).setWidth 64).toNat = nodesOff nv nc := by
  unfold nodesOff
  have hsh : ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)).toNat = 2 * nv := by
    rw [BitVec.toNat_shiftLeft, val_u32_zext64 nv hnv, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by c0_grind)]; c0_grind
  rw [BitVec.toNat_add, BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, hsh,
    val_u32_zext64 nc hnc, Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]

private theorem val_rootOff_eq (nv nc rt : Nat)
    (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) (hrt : rt < 2 ^ 32) :
    (((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 rt).setWidth 64 * (5 : BitVec 64)).toNat = nodesOff nv nc + 5 * rt := by
  have hm : ((BitVec.ofNat 32 rt).setWidth 64 * (5 : BitVec 64)).toNat = 5 * rt := by
    rw [BitVec.toNat_mul, val_u32_zext64 rt hrt, show (5 : BitVec 64).toNat = 5 from rfl,
      Nat.mod_eq_of_lt (by c0_grind)]; c0_grind
  rw [BitVec.toNat_add, val_nodesOff_eq nv nc hnv hnc, hm,
    Nat.mod_eq_of_lt (by unfold nodesOff; c0_grind)]

private theorem val_tot_words_bv (nv nn nc : Nat)
    (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32) (hnc : nc < 2 ^ 32) :
    ((((8 : BitVec 64) + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
        (BitVec.ofNat 32 nc).setWidth 64) +
      (BitVec.ofNat 32 nn).setWidth 64 * (5 : BitVec 64)) <<< (2 : Nat)) =
      BitVec.ofNat 64 (4 * (8 + 2 * nv + nc + 5 * nn)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, val_rootOff_eq nv nc nn hnv hnc hnn, Nat.shiftLeft_eq,
    BitVec.toNat_ofNat]
  unfold nodesOff
  have hlt : (8 + 2 * nv + nc + 5 * nn) * 2 ^ 2 < 2 ^ 64 := by c0_grind
  have hlt' : 4 * (8 + 2 * nv + nc + 5 * nn) < 2 ^ 64 := by c0_grind
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt']; c0_grind

private theorem val_read_const_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec) {progPtr : BitVec 64} {progBytes : List UInt8}
    {R : Mem 64 → Prop} {args : Tup (Arg Val) [i64, i64]}
    (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ R) m) (k : Nat)
    (hp : (vals args).1 = progPtr) (hk : (vals args).2.1.toNat = k)
    (hlen : 4 * (k + 1) ≤ progBytes.length)
    {cont : Tup Val [i32] → Expr Val Cont rs}
    (hcont : wp Γ Q X (cont (BitVec.ofNat 32 (u32At progBytes k), ())) m) :
    wp Γ Q X (.call "bv_read_u32" args cont) m := by
  dsimp only [vals] at hp hk; subst hp
  refine wp_call_of_spec args cont (hRead _ _ _ _ ⟨progBytes, R, hfit, ?_, hm, ?_⟩)
  · rwa [hk]
  · rwa [hk]

private theorem bv_validate_tail_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost} {m : Mem 64}
    {progPtr progLen : BitVec 64} {progBytes : List UInt8} {R : Mem 64 → Prop}
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hCount : Γ.Has "bv_count_atoms" bvCountAtomsSpec)
    (hNode : Γ.Has "bv_validate_node" bvValidateNodeSpec)
    (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ R) m)
    (hQ : ∀ ok : Bool, (ok = true ↔
      progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧ ValidBVP1 progBytes) →
      Q (ok, ()) m)
    (hpptr : progPtr ≠ 0#64) (hlen32 : 32 ≤ progBytes.length)
    (hmod4 : progBytes.length % 4 = 0) (hfit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hmagic : u32At progBytes 0 = bvMagic) (hver : u32At progBytes 1 = bvVersion)
    (hnn_pos : 0 < u32At progBytes 3) (hrt_lt : u32At progBytes 5 < u32At progBytes 3) :
    wp Γ Q X (valTailSub progPtr progLen
      (BitVec.ofNat 32 (u32At progBytes 2)) (BitVec.ofNat 32 (u32At progBytes 3))
      (BitVec.ofNat 32 (u32At progBytes 4)) (BitVec.ofNat 32 (u32At progBytes 5))) m := by
  have h2_lt : u32At progBytes 2 < 2 ^ 32 := u32At_lt progBytes 2
  have h3_lt : u32At progBytes 3 < 2 ^ 32 := u32At_lt progBytes 3
  have h4_lt : u32At progBytes 4 < 2 ^ 32 := u32At_lt progBytes 4
  have h5_lt : u32At progBytes 5 < 2 ^ 32 := u32At_lt progBytes 5
  have hretF : ¬ (progPtr ≠ 0#64 ∧ progPtr.toNat + progBytes.length < 2 ^ 64 ∧
      ValidBVP1 progBytes) → Q (false, ()) m :=
    fun hno => hQ false ⟨fun h => Bool.noConfusion h, fun hv => False.elim (hno hv)⟩
  dsimp only [valTailSub]
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
      rw [val_tot_words_bv (u32At progBytes 2) (u32At progBytes 3) (u32At progBytes 4)
        h2_lt h3_lt h4_lt]
      have htot_lt : 4 * (8 + 2 * u32At progBytes 2 + u32At progBytes 4 +
          5 * u32At progBytes 3) < 2 ^ 64 := by c0_grind
      sym =>
        fstep; fstep
        · fstep
          ftactic =>
            refine hretF fun ⟨_, _, hv⟩ => hc ?_
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt, hv.total_len, hplen]
        · ftactic =>
            have htot : 4 * (8 + 2 * u32At progBytes 2 + u32At progBytes 4 +
                5 * u32At progBytes 3) = progBytes.length := by
              have ht := congrArg BitVec.toNat hc
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot_lt, hplen] at ht
              exact ht
            clear hc htot_lt
            refine wp_call_of_spec _ _ (hCount _ _ _ _ ?_)
            refine ⟨progBytes, R, hfit, by
              dsimp only [Arg.val]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2_lt]; c0_grind, hm, ?_⟩
            dsimp only [Arg.val]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2_lt]
            have hca : countAtoms progBytes (u32At progBytes 2) < 2 ^ 64 :=
              Nat.lt_trans (countAtoms_lt progBytes (u32At progBytes 2))
                (by unfold bvDimacsBound; decide)
            sym =>
              fstep; fstep
              · fstep
                ftactic =>
                  refine hretF fun ⟨_, _, hv⟩ => ?_
                  have ht := congrArg BitVec.toNat hc
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hca] at ht
                  exact hv.atoms_ok ht
              · ftactic =>
                  have hatoms : countAtoms progBytes (u32At progBytes 2) ≠ 0 := by
                    intro hz; exact hc (by rw [hz]; rfl)
                  clear hc hca
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_while_state (α := BitVec 32)
                        (fun i => (i, ()))
                        (fun i => u32At progBytes 3 - i.toNat)
                        (fun i ml => ml = m ∧ i.toNat ≤ u32At progBytes 3 ∧
                          ∀ k < i.toNat, validNodeAt progBytes
                            (u32At progBytes 2) (u32At progBytes 4) k = true)
                        ?_ ?_
                      · intro J hJ
                        sym =>
                          fsteps
                          ftactic =>
                            exact ⟨rfl, Nat.zero_le _, fun _ h => by simp at h⟩
                      · rintro J i ml ⟨hml, hi_le, hi_ok⟩ ih
                        subst ml
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rw [Nat.mod_eq_of_lt h3_lt] at hc
                              have hi_lt : i.toNat < u32At progBytes 3 := hc
                              clear hc
                              refine wp_call_of_spec _ _ (hNode _ _ _ _ ?_)
                              refine ⟨progBytes, R, hfit, by
                                dsimp only [Arg.val]
                                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt h2_lt, Nat.mod_eq_of_lt h4_lt]
                                exact val_nodesOff_eq _ _ h2_lt h4_lt, by
                                dsimp only [Arg.val]
                                rw [val_nodesOff_eq _ _ h2_lt h4_lt]
                                unfold nodesOff; c0_grind, hm, ?_⟩
                              dsimp only [Arg.val]
                              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt h2_lt, Nat.mod_eq_of_lt h4_lt]
                              have hi1 : (i + (1 : BitVec 32)).toNat = i.toNat + 1 := by
                                rw [BitVec.toNat_add,
                                  show (1 : BitVec 32).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by c0_grind)]
                              sym =>
                                fsteps
                                · ftactic => rw [hi1]; c0_grind
                                · ftactic =>
                                    refine ⟨rfl, by rw [hi1]; c0_grind, fun k hk => ?_⟩
                                    rw [hi1] at hk
                                    by_cases hki : k = i.toNat
                                    · subst hki; assumption
                                    · exact hi_ok k (by c0_grind)
                                · ftactic =>
                                    refine hretF fun ⟨_, _, hv⟩ => ?_
                                    have hok := hv.nodes_ok i.toNat hi_lt
                                    rw [hok] at hc; contradiction
                          · ftactic =>
                              rw [Nat.mod_eq_of_lt h3_lt] at hc
                              have hi_eq : i.toNat = u32At progBytes 3 := by c0_grind
                              clear hc
                              refine wp_call_of_spec _ _ (hRead _ _ _ _ ?_)
                              refine ⟨progBytes, R, hfit, by
                                dsimp only [Arg.val]
                                rw [val_rootOff_eq _ _ _ h2_lt h4_lt h5_lt]
                                unfold nodesOff; c0_grind, hm, ?_⟩
                              dsimp only [Arg.val]
                              rw [val_rootOff_eq _ _ _ h2_lt h4_lt h5_lt]
                              sym =>
                                fsteps
                                ftactic =>
                                  have hro : u32At progBytes
                                      (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
                                        5 * u32At progBytes 5) < 2 ^ 32 :=
                                    u32At_lt progBytes _
                                  have h22 : (22 : BitVec 32).toNat = 22 := rfl
                                  refine hQ _ ⟨fun h => ?_, fun ⟨_, _, hv⟩ => ?_⟩
                                  · refine ⟨hpptr, hfit,
                                      ⟨hlen32, hmod4, hmagic, hver, hnn_pos, hrt_lt,
                                        htot, hatoms,
                                        fun k hk => hi_ok k (hi_eq ▸ hk), ?_⟩⟩
                                    unfold opEq
                                    rw [BitVec.ule, decide_eq_true_eq,
                                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hro, h22] at h
                                    exact h
                                  · have hrb := hv.root_bool
                                    unfold opEq at hrb
                                    rw [BitVec.ule, decide_eq_true_eq,
                                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hro, h22]
                                    exact hrb

/-- WP soundness proof for `bv_validate` against `bvValidateSpec`. -/
public theorem bv_validate_wp (Γ : Env)
    (hRead : Γ.Has "bv_read_u32" bvReadU32Spec)
    (hCount : Γ.Has "bv_count_atoms" bvCountAtomsSpec)
    (hNode : Γ.Has "bv_validate_node" bvValidateNodeSpec) :
    ∀ xs m Q X, bvValidateSpec xs m Q X → Func.wp Γ bv_validate_body xs m Q X := by
  rintro ⟨progPtr, progLen, ⟨⟩⟩ m Q X ⟨progBytes, R, hplen, hm, hQ⟩
  have h0_lt : u32At progBytes 0 < 2 ^ 32 := u32At_lt progBytes 0
  have h1_lt : u32At progBytes 1 < 2 ^ 32 := u32At_lt progBytes 1
  have h3_lt : u32At progBytes 3 < 2 ^ 32 := u32At_lt progBytes 3
  have h5_lt : u32At progBytes 5 < 2 ^ 32 := u32At_lt progBytes 5
  unfold Func.wp bv_validate_body
  sym =>
    fstep; fstep
    · fsteps
      ftactic => exact ⟨fun h => Bool.noConfusion h, fun ⟨hne, _⟩ => False.elim (hne hc)⟩
    · fstep; fstep
      · fsteps
        ftactic =>
          simp only [BitVec.reduceToNat] at hc
          refine ⟨fun h => Bool.noConfusion h, fun ⟨_, _, hv⟩ => ?_⟩
          have := hv.len_ge; c0_grind
      · fstep; fstep; fstep
        · fsteps
          ftactic =>
            have hne3 : (progLen &&& 3#64).toNat ≠ 0 := fun hz =>
              hc (BitVec.eq_of_toNat_eq hz)
            exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, hv⟩ =>
              False.elim (hne3 ((bv64_and3_eq_zero progLen).mpr (hplen ▸ hv.len_mod4)))⟩
        · fstep
          ftactic =>
            rw [u64max_sub_bv progPtr]
            have hsub_lt : 2 ^ 64 - 1 - progPtr.toNat < 2 ^ 64 := by
              have hp := progPtr.isLt; generalize (2 ^ 64 : Nat) = M at *; c0_grind
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [Nat.mod_eq_of_lt hsub_lt] at hc
                  refine ⟨fun h => Bool.noConfusion h, fun ⟨_, hfit, _⟩ => ?_⟩
                  generalize (2 ^ 64 : Nat) = M at *; c0_grind
              · ftactic =>
                  rename_i hc_p0 hc_ge32 hc_mod4
                  simp only [BitVec.reduceToNat] at hc_ge32
                  rw [Nat.mod_eq_of_lt hsub_lt] at hc
                  have hpptr : progPtr ≠ 0#64 := hc_p0
                  have hlen32 : 32 ≤ progBytes.length := by c0_grind
                  have hmod4 : progBytes.length % 4 = 0 := by
                    rw [← hplen]
                    exact (bv64_and3_eq_zero progLen).mp (congrArg BitVec.toNat hc_mod4)
                  have hfit : progPtr.toNat + progBytes.length < 2 ^ 64 := by
                    have hp := progPtr.isLt
                    generalize (2 ^ 64 : Nat) = M at *; c0_grind
                  clear hc hc_p0 hc_ge32 hc_mod4 hsub_lt
                  refine val_read_const_step hRead hfit hm 0 rfl rfl (by c0_grind) ?_
                  refine val_read_const_step hRead hfit hm 1 rfl rfl (by c0_grind) ?_
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ⟨fun h => Bool.noConfusion h, fun ⟨_, _, hv⟩ => ?_⟩
                        exact False.elim (hc (by rw [hv.magic_eq]; rfl))
                    · ftactic =>
                        refine ⟨fun h => Bool.noConfusion h, fun ⟨_, _, hv⟩ => ?_⟩
                        exact False.elim (hc (by rw [hv.ver_eq]; rfl))
                    · ftactic =>
                        rename_i hc_mag
                        have hmagic : u32At progBytes 0 = bvMagic := by
                          have ht := congrArg BitVec.toNat hc_mag
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0_lt] at ht; exact ht
                        have hver : u32At progBytes 1 = bvVersion := by
                          have ht := congrArg BitVec.toNat hc
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt] at ht; exact ht
                        clear hc hc_mag
                        refine val_read_const_step hRead hfit hm 2 rfl rfl (by c0_grind) ?_
                        refine val_read_const_step hRead hfit hm 3 rfl rfl (by c0_grind) ?_
                        refine val_read_const_step hRead hfit hm 4 rfl rfl (by c0_grind) ?_
                        refine val_read_const_step hRead hfit hm 5 rfl rfl (by c0_grind) ?_
                        sym =>
                          fstep; fstep
                          · fsteps
                            ftactic =>
                              refine ⟨fun h => Bool.noConfusion h, fun ⟨_, _, hv⟩ => ?_⟩
                              have ht := congrArg BitVec.toNat hc
                              simp only [BitVec.reduceToNat] at ht
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3_lt] at ht
                              have := hv.nodes_pos; c0_grind
                          · fstep; fstep
                            · fsteps
                              ftactic =>
                                refine ⟨fun h => Bool.noConfusion h, fun ⟨_, _, hv⟩ => ?_⟩
                                rw [Nat.mod_eq_of_lt h3_lt, Nat.mod_eq_of_lt h5_lt] at hc
                                have := hv.root_lt; c0_grind
                            · ftactic =>
                                rename_i hc_nn
                                have hnn_pos : 0 < u32At progBytes 3 :=
                                  Classical.byContradiction fun h0 => by
                                    have hz : u32At progBytes 3 = 0 := by c0_grind
                                    exact hc_nn (by rw [hz]; rfl)
                                have hrt_lt : u32At progBytes 5 < u32At progBytes 3 := by
                                  rw [Nat.mod_eq_of_lt h3_lt, Nat.mod_eq_of_lt h5_lt] at hc
                                  c0_grind
                                clear hc hc_nn
                                exact bv_validate_tail_wp hRead hCount hNode hplen hm hQ hpptr
                                  hlen32 hmod4 hfit hmagic hver hnn_pos hrt_lt

end LeanQbe.T.Examples.Bitblast.Proofs.Validate
