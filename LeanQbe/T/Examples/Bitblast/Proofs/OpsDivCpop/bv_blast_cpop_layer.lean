/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_cpop_layer
public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop.bv_blast_add_into
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `bv_blast_cpop_layer` (`Proofs.OpsDivCpop.bv_blast_cpop_layer`)

Proves `bv_blast_cpop_layer_wp`
(`bvBlastCpopLayerSpec.Le (Func.wp Γ bv_blast_cpop_layer_body)`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

open scoped LeanQbe.T.C0Grind

private theorem layer_op1_toNat (in_off w : BitVec 32) {i : Nat}
    (hi : i < 2 ^ 32) (hfit : in_off.toNat + 2 * i * w.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 in_off +
      (2 : BitVec 64) * BitVec.setWidth 64 (BitVec.ofNat 32 i) *
        BitVec.setWidth 64 w)).toNat = in_off.toNat + 2 * i * w.toNat := by
  have hi64 : (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by wnf_omega
  have hin64 : (BitVec.setWidth 64 in_off).toNat = in_off.toNat := by wnf_omega
  have hw64 : (BitVec.setWidth 64 w).toNat = w.toNat := by wnf_omega
  have h2i : 2 * i < 2 ^ 64 := by c0_grind
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, hin64, BitVec.toNat_mul, BitVec.toNat_mul,
    hi64, hw64, show ((2 : BitVec 64)).toNat = 2 from rfl, Nat.mod_eq_of_lt h2i,
    Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]

private theorem layer_dst_toNat (out_off w : BitVec 32) {i : Nat}
    (hi : i < 2 ^ 32) (hfit : out_off.toNat + i * w.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 out_off +
      BitVec.setWidth 64 (BitVec.ofNat 32 i) *
        BitVec.setWidth 64 w)).toNat = out_off.toNat + i * w.toNat := by
  have hi64 : (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by wnf_omega
  have hout64 : (BitVec.setWidth 64 out_off).toNat = out_off.toNat := by wnf_omega
  have hw64 : (BitVec.setWidth 64 w).toNat = w.toNat := by wnf_omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, hout64, BitVec.toNat_mul, hi64, hw64,
    Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]

private theorem layer_op2_toNat (in_off w : BitVec 32) {i : Nat}
    (hi : i < 2 ^ 32) (hfit : in_off.toNat + (2 * i + 1) * w.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 in_off +
      ((2 : BitVec 64) * BitVec.setWidth 64 (BitVec.ofNat 32 i) + (1 : BitVec 64)) *
        BitVec.setWidth 64 w)).toNat = in_off.toNat + (2 * i + 1) * w.toNat := by
  have hi64 : (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by wnf_omega
  have hin64 : (BitVec.setWidth 64 in_off).toNat = in_off.toNat := by wnf_omega
  have hw64 : (BitVec.setWidth 64 w).toNat = w.toNat := by wnf_omega
  have h2i : 2 * i < 2 ^ 64 := by c0_grind
  have h2i1 : 2 * i + 1 < 2 ^ 64 := by c0_grind
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, hin64, BitVec.toNat_mul, BitVec.toNat_add,
    BitVec.toNat_mul, hi64, hw64,
    show ((2 : BitVec 64)).toNat = 2 from rfl, show ((1 : BitVec 64)).toNat = 1 from rfl,
    Nat.mod_eq_of_lt h2i, Nat.mod_eq_of_lt h2i1,
    Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]

private abbrev cpopLayerLoopInv (h : BitVec 64) (in_off out_off in_len w : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32))
    (ml : Mem 64) : Prop :=
  let (i, hdr, g, aw, ht, lp) := st
  i ≤ (in_len.toNat + 1) / 2 ∧ hdr0.AigFrame hdr ∧ g0 ≤ g ∧
    g.nodes.size ≤ g0.nodes.size + min i (in_len.toNat / 2) * (9 * w.toNat) ∧
    AigInv hdr g aw ht ∧ lp.length = lp0.length ∧ hdr.oom = 0#32 ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + i * w.toNat ≤ p → lp.getD p 0#32 = lp0.getD p 0#32) ∧
    SliceLitsWf hdr lp out_off.toNat (i * w.toNat) ∧
    (∀ k, k < i → ∀ ρ,
      if 2 * k + 1 < in_len.toNat then
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat +
            sliceVal g0 ρ lp0 (in_off.toNat + (2 * k + 1) * w.toNat) w.toNat
      else
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) ml

private theorem cpop_layer_pair_inv {h : BitVec 64}
    {in_off out_off in_len w op1 op2 dst : BitVec 32}
    {i : Nat} {hdr0 hdr hdr' : BVHdrState} {g0 g g' : Aig}
    {aw0 aw aw' : List (BitVec 64)} {ht0 ht ht' lp0 lp lp' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hlt : i < (in_len.toNat + 1) / 2) (hpair : 2 * i + 1 < in_len.toNat)
    (hi21w : (2 * i + 1) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat)
    (hiw : i * w.toNat + w.toNat ≤ ((in_len.toNat + 1) / 2) * w.toNat)
    (hout : out_off.toNat + ((in_len.toNat + 1) / 2) * w.toNat ≤ hdr0.lits_len.toNat)
    (hop1 : op1.toNat = in_off.toNat + 2 * i * w.toNat)
    (hop2 : op2.toNat = in_off.toNat + (2 * i + 1) * w.toNat)
    (hdst : dst.toNat = out_off.toNat + i * w.toNat)
    (hdisj : DisjointSlice out_off.toNat (((in_len.toNat + 1) / 2) * w.toNat)
      in_off.toNat (in_len.toNat * w.toNat))
    (hinv0 : AigInv hdr0 g0 aw0 ht0) (hinv : AigInv hdr g aw ht) (hinv' : AigInv hdr' g' aw' ht')
    (hf : hdr0.AigFrame hdr) (hf' : hdr.AigFrame hdr') (hg : g0 ≤ g) (hg' : g ≤ g')
    (hsz : g.nodes.size ≤ g0.nodes.size + min i (in_len.toNat / 2) * (9 * w.toNat))
    (hsz' : g'.nodes.size ≤ g.nodes.size + 9 * w.toNat)
    (hlen : lp.length = lp0.length) (hlen' : lp'.length = lp.length) (ho' : hdr'.oom = 0#32)
    (hwf_in : SliceLitsWf hdr0 lp0 in_off.toNat (in_len.toNat * w.toNat))
    (hwf_out : SliceLitsWf hdr lp out_off.toNat (i * w.toNat))
    (hwf_c : SliceLitsWf hdr' lp' dst.toNat w.toNat)
    (hval_c : ∀ ρ, sliceVal g' ρ lp' dst.toNat w.toNat =
      sliceVal g ρ lp op1.toNat w.toNat + sliceVal g ρ lp op2.toNat w.toNat)
    (hpres : ∀ p, p < out_off.toNat ∨ out_off.toNat + i * w.toNat ≤ p →
      lp.getD p 0#32 = lp0.getD p 0#32)
    (hpres' : ∀ p, p < dst.toNat ∨ dst.toNat + w.toNat ≤ p → lp'.getD p 0#32 = lp.getD p 0#32)
    (hstep : ∀ k, k < i → ∀ ρ,
      if 2 * k + 1 < in_len.toNat then
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat +
            sliceVal g0 ρ lp0 (in_off.toNat + (2 * k + 1) * w.toNat) w.toNat
      else
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat)
    (hm' : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m') :
    cpopLayerLoopInv h in_off out_off in_len w hdr0 g0 lp0 R
      (i + 1, hdr', g', aw', ht', lp') m' := by
  have hf0' := hf.trans hf'
  have hmin : min i (in_len.toNat / 2) = i := Nat.min_eq_left (by c0_grind)
  have hmin1 : min (i + 1) (in_len.toNat / 2) = i + 1 := Nat.min_eq_left (by c0_grind)
  rw [hmin] at hsz
  have hmul_step : i * (9 * w.toNat) + 9 * w.toNat = (i + 1) * (9 * w.toNat) := by
    rw [Nat.add_mul, Nat.one_mul]
  have haig1 := aigLen_le_of_inv_le hinv hinv' hg'
  refine ⟨by c0_grind, hf0', Aig.extends_trans hg hg', by rw [hmin1]; c0_grind, hinv',
    hlen'.trans hlen, ho',
    fun p hp => (hpres' p (by
      rw [hdst]; rcases hp with hp | hp
      · exact Or.inl (by c0_grind)
      · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by c0_grind))).trans
      (hpres p (by
        rcases hp with hp | hp
        · exact Or.inl hp
        · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by c0_grind))),
    ?_, ?_, hm'⟩
  · rw [Nat.add_mul, Nat.one_mul]
    refine ⟨by rw [hf0'.lits_len]; c0_grind, fun j hj => ?_⟩
    by_cases hjlt : j < i * w.toNat
    · rw [hpres' (out_off.toNat + j) (Or.inl (by rw [hdst]; c0_grind))]
      exact Nat.lt_of_lt_of_le (hwf_out.2 j hjlt) haig1
    · rw [show out_off.toNat + j = dst.toNat + (j - i * w.toNat) from by c0_grind]
      exact hwf_c.2 (j - i * w.toNat) (by c0_grind)
  · intro k hk ρ
    by_cases hki : k = i
    · subst k; simp only [hpair, ↓reduceIte]
      have hi2w : 2 * i * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
        rw [Nat.add_mul, Nat.one_mul] at hi21w; c0_grind
      rw [← hdst, hval_c ρ, hop1, hop2,
        sliceVal_eq_of_agree (fun p _ _ => hpres p (by unfold DisjointSlice at hdisj; c0_grind)),
        sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by c0_grind, by c0_grind⟩),
        sliceVal_eq_of_agree (fun p _ _ => hpres p (by unfold DisjointSlice at hdisj; c0_grind)),
        sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by c0_grind, by c0_grind⟩)]
    · have hklt : k < i := by c0_grind
      have hk_old := hstep k hklt ρ
      have hm_le : k * w.toNat + w.toNat ≤ i * w.toNat := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by c0_grind)
      have hk_agree : sliceVal g' ρ lp' (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat := by
        rw [sliceVal_eq_of_agree (fun p _ _ => hpres' p (Or.inl (by rw [hdst]; c0_grind)))]
        exact sliceVal_extend_aig hinv hg' (sliceLitsWf_sub hwf_out ⟨by c0_grind, by c0_grind⟩)
      split <;> simp only [*] at hk_old <;> rwa [hk_agree]

private theorem cpop_layer_odd_inv {h : BitVec 64} {in_off out_off in_len w op1 dst : BitVec 32}
    {i : Nat} {hdr0 hdr : BVHdrState} {g0 g : Aig}
    {aw0 aw : List (BitVec 64)} {ht0 ht lp0 lp lpc : List (BitVec 32)}
    {R : Mem 64 → Prop} {mc : Mem 64}
    (hlt : i < (in_len.toNat + 1) / 2) (hnpair : ¬ (2 * i + 1 < in_len.toNat))
    (hi2w : 2 * i * w.toNat + w.toNat ≤ in_len.toNat * w.toNat)
    (hiw : i * w.toNat + w.toNat ≤ ((in_len.toNat + 1) / 2) * w.toNat)
    (hout : out_off.toNat + ((in_len.toNat + 1) / 2) * w.toNat ≤ hdr0.lits_len.toNat)
    (hop1 : op1.toNat = in_off.toNat + 2 * i * w.toNat)
    (hdst : dst.toNat = out_off.toNat + i * w.toNat)
    (hdisj : DisjointSlice out_off.toNat (((in_len.toNat + 1) / 2) * w.toNat)
      in_off.toNat (in_len.toNat * w.toNat))
    (hinv0 : AigInv hdr0 g0 aw0 ht0) (hinv : AigInv hdr g aw ht)
    (hf : hdr0.AigFrame hdr) (hg : g0 ≤ g)
    (hsz : g.nodes.size ≤ g0.nodes.size + min i (in_len.toNat / 2) * (9 * w.toNat))
    (hlen : lp.length = lp0.length) (hc_len : lpc.length = lp.length) (ho : hdr.oom = 0#32)
    (hwf_in : SliceLitsWf hdr0 lp0 in_off.toNat (in_len.toNat * w.toNat))
    (hwf_out : SliceLitsWf hdr lp out_off.toNat (i * w.toNat))
    (hwf_a : SliceLitsWf hdr lp (in_off.toNat + 2 * i * w.toNat) w.toNat)
    (hpres : ∀ p, p < out_off.toNat ∨ out_off.toNat + i * w.toNat ≤ p →
      lp.getD p 0#32 = lp0.getD p 0#32)
    (hc_pres : ∀ p, p < dst.toNat ∨ dst.toNat + w.toNat ≤ p → lpc.getD p 0#32 = lp.getD p 0#32)
    (hc_cp : ∀ j, j < w.toNat → lpc.getD (dst.toNat + j) 0#32 = lp.getD (op1.toNat + j) 0#32)
    (hstep : ∀ k, k < i → ∀ ρ,
      if 2 * k + 1 < in_len.toNat then
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat +
            sliceVal g0 ρ lp0 (in_off.toNat + (2 * k + 1) * w.toNat) w.toNat
      else
        sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat)
    (hc_m : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lpc ⋆ R) mc) :
    cpopLayerLoopInv h in_off out_off in_len w hdr0 g0 lp0 R
      (i + 1, hdr, g, aw, ht, lpc) mc := by
  have hmin : min i (in_len.toNat / 2) = in_len.toNat / 2 := Nat.min_eq_right (by c0_grind)
  have hmin1 : min (i + 1) (in_len.toNat / 2) = in_len.toNat / 2 := Nat.min_eq_right (by c0_grind)
  rw [hmin] at hsz
  refine ⟨by c0_grind, hf, hg, by rwa [hmin1], hinv, hc_len.trans hlen, ho,
    fun p hp => (hc_pres p (by
      rw [hdst]; rcases hp with hp | hp
      · exact Or.inl (by c0_grind)
      · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by c0_grind))).trans
      (hpres p (by
        rcases hp with hp | hp
        · exact Or.inl hp
        · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by c0_grind))),
    ?_, ?_, hc_m⟩
  · rw [Nat.add_mul, Nat.one_mul]
    refine ⟨by rw [hf.lits_len]; c0_grind, fun j hj => ?_⟩
    by_cases hjlt : j < i * w.toNat
    · rw [hc_pres (out_off.toNat + j) (Or.inl (by rw [hdst]; c0_grind))]; exact hwf_out.2 j hjlt
    · rw [show out_off.toNat + j = dst.toNat + (j - i * w.toNat) from by c0_grind,
        hc_cp _ (by c0_grind), hop1]
      exact hwf_a.2 (j - i * w.toNat) (by c0_grind)
  · intro k hk ρ
    by_cases hki : k = i
    · subst k; simp only [hnpair, ↓reduceIte]
      have hval_c : sliceVal g ρ lpc (out_off.toNat + i * w.toNat) w.toNat =
          sliceVal g ρ lp (in_off.toNat + 2 * i * w.toNat) w.toNat := by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        rw [sliceVal_getLsbD hb, sliceVal_getLsbD hb, ← hdst, ← hop1, hc_cp b hb]
      rw [hval_c,
        sliceVal_eq_of_agree (fun p _ _ => hpres p (by unfold DisjointSlice at hdisj; c0_grind)),
        sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by c0_grind, by c0_grind⟩)]
    · have hklt : k < i := by c0_grind
      have hk_old := hstep k hklt ρ
      have hm_le : k * w.toNat + w.toNat ≤ i * w.toNat := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by c0_grind)
      have hk_agree : sliceVal g ρ lpc (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat :=
        sliceVal_eq_of_agree fun p _ _ => hc_pres p (Or.inl (by rw [hdst]; c0_grind))
      split <;> simp only [*] at hk_old <;> rwa [hk_agree]

/-- WP soundness proof for `bv_blast_cpop_layer` against `bvBlastCpopLayerSpec`. -/
public theorem bv_blast_cpop_layer_wp (Γ : Env)
    (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_add : Γ.Has "bv_blast_add_into" bvBlastAddIntoSpec) :
    bvBlastCpopLayerSpec.Le (Func.wp Γ bv_blast_cpop_layer_body) := by
  intro ⟨h, in_off, out_off, in_len, w, ⟨⟩⟩ m0 Q X
  rintro ⟨hdr0, g0, aw0, ht0, lp0, R, hinv0, hcaplen, hwf, hmem, hpost⟩
  have hw_lt32 : w.toNat < 2 ^ 32 := w.isLt
  have hin_lt64 : in_len.toNat < 2 ^ 64 := Nat.lt_trans in_len.isLt (by decide)
  have hw_lt64 : w.toNat < 2 ^ 64 := Nat.lt_trans w.isLt (by decide)
  have hin1_lt64 : in_len.toNat + 1 < 2 ^ 64 := by have := in_len.isLt; c0_grind
  have hprod1_lt64 : in_len.toNat * w.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' in_len.isLt w.isLt) (by decide)
  have hprod2_lt64 : (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul''
      (show (in_len.toNat + 1) / 2 < 2 ^ 32 by have := in_len.isLt; c0_grind) w.isLt) (by decide)
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join0 (fun ml => ml = m0 ∧ (hdr0.oom ≠ 0#32 ∨
        ¬(hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧
          in_len.toNat * w.toNat < 2 ^ 32 ∧ (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32 ∧
          (0 < in_len.toNat * w.toNat → hdr0.lits_ptr ≠ 0#64) ∧
          (0 < (in_len.toNat + 1) / 2 * w.toNat → hdr0.lits_ptr ≠ 0#64) ∧
          in_off.toNat + in_len.toNat * w.toNat ≤ hdr0.lits_len.toNat ∧
          out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ hdr0.lits_len.toNat)))
        (fun _ ml ⟨hml, hbad⟩ => by
          subst hml
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hpost false { hdr0 with oom := 1#32 } g0 aw0 ht0 lp0 _ hdr_with_oom_aigFrame
                (Aig.extends_rfl g0) (by c0_grind) { hinv0 with } rfl (fun _ _ => rfl)
                (fun _ => by simp) (by simp)
                (fun ho hl h32a h32b hpa hpb ha hb _ _ =>
                  False.elim (hbad.elim (fun hne => hne ho)
                    (fun hnot => hnot ⟨hl, h32a, h32b, hpa, hpb, ha, hb⟩)))
                (fun h => by simp at h) (sep_cast ‹_› (by ac_rfl))) ?_
      intro J hJ
    fsteps_nogrp
    · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
    · ftactic =>
        simp only [BitVec.reduceToNat, Nat.reducePow,
          Nat.mod_eq_of_lt hin_lt64, Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hprod1_lt64] at hc
        exact ⟨rfl, Or.inr fun ⟨_, h32a, _⟩ => by c0_grind⟩
    · ftactic =>
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
          FC.bv32_setWidth64_toNat, BitVec.reduceToNat, Nat.reducePow,
          Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hin1_lt64,
          Nat.pow_one, Nat.mod_eq_of_lt hprod2_lt64] at hc
        exact ⟨rfl, Or.inr fun ⟨_, _, h32b, _⟩ => by c0_grind⟩
    · ftactic =>
        have ho0 : hdr0.oom = 0#32 := by c0_grind
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
          FC.bv32_setWidth64_toNat, BitVec.reduceToNat, Nat.reducePow,
          Nat.mod_eq_of_lt hin_lt64, Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hin1_lt64,
          Nat.pow_one, Nat.mod_eq_of_lt hprod1_lt64, Nat.mod_eq_of_lt hprod2_lt64] at *
        have hin32 : in_len.toNat * w.toNat < 2 ^ 32 := by c0_grind
        have hout32 : (in_len.toNat + 1) / 2 * w.toNat < 2 ^ 32 := by c0_grind
      fcall! hΓ_ok
      fsteps_nogrp
      · fcall! hΓ_ok
        fsteps_nogrp
        · ftactic =>
            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
              FC.bv32_setWidth64_toNat, BitVec.reduceToNat, Nat.reducePow,
              Nat.mod_eq_of_lt hin_lt64, Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hin1_lt64,
              Nat.pow_one, Nat.mod_eq_of_lt hprod1_lt64, Nat.mod_eq_of_lt hprod2_lt64,
              Nat.mod_eq_of_lt hin32, Nat.mod_eq_of_lt hout32] at *
            have hlencap : hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat := by assumption
            have hp1 : 0 < in_len.toNat * w.toNat → hdr0.lits_ptr ≠ 0#64 := by assumption
            have hp2 : 0 < (in_len.toNat + 1) / 2 * w.toNat → hdr0.lits_ptr ≠ 0#64 := by
              assumption
            have hin : in_off.toNat + in_len.toNat * w.toNat ≤ hdr0.lits_len.toNat := by c0_grind
            have hout :
                out_off.toNat + (in_len.toNat + 1) / 2 * w.toNat ≤ hdr0.lits_len.toNat := by
                  c0_grind
            obtain ⟨hwf_in, hdisj⟩ := hwf ho0 hlencap hin32 hout32 hp1 hp2 hin hout
            have hcap32 : hdr0.lits_cap.toNat < 2 ^ 32 := hdr0.lits_cap.isLt
            let outLen : Nat := (in_len.toNat + 1) / 2
            have hout_32 : outLen < 2 ^ 32 := by have := in_len.isLt; dsimp [outLen]; c0_grind
            refine wp_while_state1
              (fun st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) ×
                  List (BitVec 32) => BitVec.ofNat 32 st.1)
              (fun st => outLen - st.1)
              (cpopLayerLoopInv h in_off out_off in_len w hdr0 g0 lp0 R)
              (fun J2 hJ2 => hJ2 (0, hdr0, g0, aw0, ht0, lp0) m0
                ⟨Nat.zero_le _, Modifies.refl _ _, Aig.extends_rfl g0, by simp, hinv0, rfl, ho0,
                  fun _ _ => rfl, by simpa using sliceLitsWf_zero out_off.toNat (by c0_grind),
                  fun _ hk => False.elim (Nat.not_lt_zero _ hk), hmem⟩) ?_
            rintro J2 ⟨i, hdr, g, aw, ht, lp⟩ ml
              ⟨hle, hf, hg, hsz, hinv, hlen, ho, hpres, hwf_out, hstep, hml⟩ hIH
            have hi_lt32 : i < 2 ^ 32 := by dsimp [outLen] at hout_32; c0_grind
            have hi32 : (BitVec.ofNat 32 i).toNat = i := bv32_ofNat_toNat hi_lt32
            have hlptr : hdr.lits_ptr = hdr0.lits_ptr := hf.lits_ptr
          fsteps_nogrp
          · ftactic =>
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
                BitVec.toNat_add, FC.bv32_setWidth64_toNat] at hc
              simp only [BitVec.reduceToNat] at hc
              have hlt : i < outLen := by have := in_len.isLt; dsimp [outLen]; c0_grind
              have hi2_lt : 2 * i < in_len.toNat := by dsimp [outLen] at hlt; c0_grind
              have hi2w_lt : (2 * i) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
                have hm := Nat.mul_le_mul_right w.toNat (show 2 * i + 1 ≤ in_len.toNat by c0_grind)
                rwa [Nat.add_mul, Nat.one_mul] at hm
              have hiw_lt : i * w.toNat + w.toNat ≤ outLen * w.toNat := by
                have hm := Nat.mul_le_mul_right w.toNat (show i + 1 ≤ outLen by c0_grind)
                rwa [Nat.add_mul, Nat.one_mul] at hm
              have hop1_nat := layer_op1_toNat in_off w hi_lt32
                (by dsimp [outLen] at hiw_lt; c0_grind)
              have hdst_nat := layer_dst_toNat out_off w hi_lt32
                (by dsimp [outLen] at hiw_lt; c0_grind)
              have haig0 := aigLen_le_of_inv_le hinv0 hinv hg
              have hwf_a : SliceLitsWf hdr lp (in_off.toNat + 2 * i * w.toNat) w.toNat := by
                refine ⟨by rw [hf.lits_len]; c0_grind, fun j hj => ?_⟩
                have hlt_w := hwf_in.2 (2 * i * w.toNat + j) (by c0_grind)
                rw [show in_off.toNat + (2 * i * w.toNat + j) =
                  in_off.toNat + 2 * i * w.toNat + j from by c0_grind] at hlt_w
                rw [hpres _ (by unfold DisjointSlice at hdisj; dsimp [outLen] at *; c0_grind)]
                exact Nat.lt_of_lt_of_le hlt_w haig0
              refine wp_join0
                (fun ms => ∃ hdr' g' aw' ht' lp',
                  cpopLayerLoopInv h in_off out_off in_len w hdr0 g0 lp0 R
                    (i + 1, hdr', g', aw', ht', lp') ms)
                (fun _ ms ⟨hdr', g', aw', ht', lp', hinvNext⟩ => by
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      erw [bv32_ofNat_add1 (by c0_grind)]
                      exact hIH (i + 1, hdr', g', aw', ht', lp') ms (by c0_grind) hinvNext) ?_
              intro J1 hJ1
            fsteps_nogrp
            · ftactic =>
                simp only [BitVec.reduceToNat] at hc
                have hpair : 2 * i + 1 < in_len.toNat := by have := in_len.isLt; c0_grind
                have hi21w_lt : (2 * i + 1) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
                  have hm := Nat.mul_le_mul_right w.toNat
                    (show 2 * i + 1 + 1 ≤ in_len.toNat by c0_grind)
                  rwa [Nat.add_mul, Nat.one_mul] at hm
                have hop2_nat := layer_op2_toNat in_off w hi_lt32 (by c0_grind)
                have hwf_b : SliceLitsWf hdr lp (in_off.toNat + (2 * i + 1) * w.toNat) w.toNat := by
                  refine ⟨by rw [hf.lits_len]; c0_grind, fun j hj => ?_⟩
                  have hlt_w := hwf_in.2 ((2 * i + 1) * w.toNat + j) (by c0_grind)
                  rw [show in_off.toNat + ((2 * i + 1) * w.toNat + j) =
                    in_off.toNat + (2 * i + 1) * w.toNat + j from by c0_grind] at hlt_w
                  rw [hpres _ (by unfold DisjointSlice at hdisj; dsimp [outLen] at *; c0_grind)]
                  exact Nat.lt_of_lt_of_le hlt_w haig0
                apply call_spec hΓ_add
                dsimp only [vals, Arg.val]
                refine ⟨hdr, g, aw, ht, lp, R, hinv,
                  by rw [hf.lits_cap, hlen]; exact hcaplen,
                  fun _ _ _ _ _ _ => ⟨by rwa [hop1_nat], by rwa [hop2_nat],
                    by rw [hop1_nat, hdst_nat]
                       unfold DisjointSlice at hdisj ⊢; dsimp [outLen] at *; c0_grind,
                    by rw [hop2_nat, hdst_nat]
                       unfold DisjointSlice at hdisj ⊢; dsimp [outLen] at *; c0_grind⟩,
                  hml, ?_⟩
                intro ret hdr' g' aw' ht' lp' m' hf' hg' hsz' hinv' hlen' hpres' _ hret_iff
                  hbound' hval' hm'
              fsteps_nogrp
              · ftactic =>
                  exact ⟨hdr', g', aw', ht', lp',
                    cpop_layer_pair_inv hlt hpair hi21w_lt hiw_lt hout hop1_nat hop2_nat hdst_nat
                      hdisj hinv0 hinv hinv' hf hf' hg hg' hsz hsz' hlen hlen' (hret_iff.mp hc)
                      hwf_in hwf_out (hval' hc).1 (hval' hc).2 hpres hpres' hstep hm'⟩
              · ftactic =>
                  have hoom' : hdr'.oom ≠ 0#32 := fun h0 => by
                    have := hret_iff.mpr h0; simp [hc] at this
                  have hmin : min i (in_len.toNat / 2) = i := Nat.min_eq_left (by c0_grind)
                  rw [hmin] at hsz
                  have hmul_tot : (i + 1) * (9 * w.toNat) ≤ (in_len.toNat / 2) * (9 * w.toNat) :=
                    Nat.mul_le_mul_right _ (by c0_grind)
                  have hmul_step : i * (9 * w.toNat) + 9 * w.toNat = (i + 1) * (9 * w.toNat) := by
                    rw [Nat.add_mul, Nat.one_mul]
                  have hpres0_all : ∀ p, p < out_off.toNat ∨ out_off.toNat + outLen * w.toNat ≤ p →
                      lp'.getD p 0#32 = lp0.getD p 0#32 := fun p hp => by
                    have := Nat.mul_le_mul_right w.toNat hlt
                    rw [hpres' p (by
                      rw [hdst_nat]; rcases hp with hp | hp
                      · exact Or.inl (by c0_grind)
                      · exact Or.inr (by c0_grind))]
                    exact hpres p (hp.elim Or.inl fun h => Or.inr (by c0_grind))
                  refine hpost false hdr' g' aw' ht' lp' m' (hf.trans hf')
                    (Aig.extends_trans hg hg') (by c0_grind) hinv' (hlen'.trans hlen) hpres0_all
                    (fun hne => absurd ho0 hne)
                    ⟨fun h => absurd h (by decide), fun hz => absurd hz hoom'⟩
                    (fun _ _ _ _ _ _ _ _ ha hb => by
                      have hA : g0.A = g.A := hg.1
                      exact absurd (hbound' ho (by rw [hf.lits_cap, hf.lits_len]; exact hlencap)
                        (fun hw => hf.lits_ptr ▸ hp1 (Nat.mul_pos (by c0_grind) hw))
                        (by rw [hf.lits_len, hop1_nat]; c0_grind)
                        (by rw [hf.lits_len, hop2_nat]; c0_grind)
                        (by rw [hf.lits_len, hdst_nat]; dsimp [outLen] at *; c0_grind)
                        (by rw [hf.aig_cap, ← hA]; c0_grind) (by c0_grind)) hoom')
                    (fun h => absurd h (by decide)) hm'
            · ftactic =>
                simp only [BitVec.reduceToNat] at hc
                have hnpair : ¬ (2 * i + 1 < in_len.toNat) := by have := in_len.isLt; c0_grind
                let op1_bv := BitVec.setWidth 32 (BitVec.setWidth 64 in_off +
                  (2 : BitVec 64) * BitVec.setWidth 64 (BitVec.ofNat 32 i) * BitVec.setWidth 64 w)
                let dst_bv := BitVec.setWidth 32 (BitVec.setWidth 64 out_off +
                  BitVec.setWidth 64 (BitVec.ofNat 32 i) * BitVec.setWidth 64 w)
                have hop1_eq : op1_bv.toNat = in_off.toNat + 2 * i * w.toNat := hop1_nat
                have hdst_eq : dst_bv.toNat = out_off.toNat + i * w.toNat := hdst_nat
                refine wp_while_state1
                  (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
                  (fun st => w.toNat - st.1)
                  (fun st mc =>
                    st.1 ≤ w.toNat ∧ st.2.length = lp.length ∧
                    (∀ p, p < dst_bv.toNat ∨ dst_bv.toNat + st.1 ≤ p →
                      st.2.getD p 0#32 = lp.getD p 0#32) ∧
                    (∀ j, j < st.1 →
                      st.2.getD (dst_bv.toNat + j) 0#32 = lp.getD (op1_bv.toNat + j) 0#32) ∧
                    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
                      array (t := i32) hdr.lits_ptr st.2 ⋆ R) mc)
                  (fun Jc hJc => hJc (0, lp) ml ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
                    fun _ hk => False.elim (Nat.not_lt_zero _ hk), hml⟩) ?_
                rintro Jc ⟨idx, lpc⟩ mc ⟨hc_le, hc_len, hc_pres, hc_cp, hc_m⟩ hIHc
                dsimp only at hc_le hc_len hc_pres hc_cp hc_m
                have hidx32 : (BitVec.ofNat 32 idx).toNat = idx :=
                  bv32_ofNat_toNat (by have := w.isLt; c0_grind)
              fsteps_nogrp
              · ftactic =>
                  have hidx_lt : idx < w.toNat := by c0_grind
                  have hsi_lt : in_off.toNat + 2 * i * w.toNat + idx < lpc.length := by c0_grind
                  have hdi_lt : out_off.toNat + i * w.toNat + idx < lpc.length := by
                    dsimp [outLen] at *; c0_grind
                fsteps_nogrp
                ftactic =>
                  erw [bv32_ofNat_add1 (by have := w.isLt; c0_grind)]
                  have hsrc_get :
                      lpc[in_off.toNat + 2 * i * w.toNat + idx]'hsi_lt =
                        lp.getD (op1_bv.toNat + idx) 0#32 := by
                    rw [getElem_eq_getD lpc 0#32 hsi_lt, ← hop1_eq]
                    apply hc_pres; unfold DisjointSlice at hdisj; dsimp [outLen] at *; c0_grind
                  let lpc1 := lpc.set (dst_bv.toNat + idx) (lp.getD (op1_bv.toNat + idx) 0#32)
                  refine hIHc (idx + 1, lpc1) _ (by c0_grind)
                    ⟨by c0_grind, by simp [lpc1, hc_len], ?_, ?_, ?_⟩
                  · intro p hp; dsimp only [lpc1]; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
                    exact hc_pres p (hp.elim Or.inl fun h => Or.inr (by c0_grind))
                  · intro j hj; dsimp only [lpc1]
                    by_cases hji : j = idx
                    · subst hji; exact getD_set_self lpc 0#32 _ (by dsimp [outLen] at *; c0_grind)
                    · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hc_cp j (by c0_grind)
                  · rename_i pk pk_h _ hm_st
                    rw [hsrc_get, ← hdst_eq] at pk_h
                    change pk = lpc1 at pk_h
                    rw [pk_h] at hm_st
                    exact sep_cast hm_st (by ac_rfl)
              · ftactic =>
                  have hid : idx = w.toNat := by c0_grind
                  subst hid
                  exact ⟨hdr, g, aw, ht, lpc,
                    cpop_layer_odd_inv hlt hnpair hi2w_lt hiw_lt hout hop1_eq hdst_eq hdisj
                      hinv0 hinv hf hg hsz hlen hc_len ho hwf_in hwf_out hwf_a hpres hc_pres
                      hc_cp hstep hc_m⟩
          · ftactic =>
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one,
                BitVec.toNat_add, FC.bv32_setWidth64_toNat] at hc
              simp only [BitVec.reduceToNat] at hc
              have hid : i = outLen := by have := in_len.isLt; dsimp [outLen] at *; c0_grind
              subst hid
              have hmin : min outLen (in_len.toNat / 2) = in_len.toNat / 2 :=
                Nat.min_eq_right (by dsimp [outLen]; c0_grind)
              rw [hmin] at hsz
              refine hpost true hdr g aw ht lp ml hf hg hsz hinv hlen hpres
                (fun hne => absurd ho0 hne) ⟨fun _ => ho, fun _ => rfl⟩
                (fun _ _ _ _ _ _ _ _ _ _ => ho) (fun _ => ⟨hwf_out, fun ρ => ?_⟩) hml
              rw [← sliceSum_extend_aig hinv0 hg hwf_in]
              refine sliceSum_cpop_step_layer fun k hk => ?_
              have hk_s := hstep k hk ρ
              have h2kw : (2 * k) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
                have hm := Nat.mul_le_mul_right w.toNat (show 2 * k + 1 ≤ in_len.toNat by c0_grind)
                rwa [Nat.add_mul, Nat.one_mul] at hm
              split at hk_s
              · rename_i h2p
                have h21kw : (2 * k + 1) * w.toNat + w.toNat ≤ in_len.toNat * w.toNat := by
                  have hm := Nat.mul_le_mul_right w.toNat
                    (show 2 * k + 1 + 1 ≤ in_len.toNat by c0_grind)
                  rwa [Nat.add_mul, Nat.one_mul] at hm
                simp only [h2p, ↓reduceIte, hk_s]
                rw [sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by c0_grind, by
                  c0_grind⟩),
                  sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by c0_grind, by c0_grind⟩)]
              · rename_i h2np
                simp only [h2np, ↓reduceIte, hk_s]
                rw [sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨by c0_grind, by
                  c0_grind⟩)]
        · ftactic =>
            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
              FC.bv32_setWidth64_toNat, BitVec.reduceToNat, Nat.reducePow,
              Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hin1_lt64,
              Nat.pow_one, Nat.mod_eq_of_lt hprod2_lt64, Nat.mod_eq_of_lt hout32] at hc
            exact ⟨rfl, Or.inr fun ⟨hl, _, _, _, hp2, _, hb⟩ => hc ⟨hl, hp2, by omega, by omega⟩⟩
      · ftactic =>
          simp only [Nat.reducePow, Nat.mod_eq_of_lt hin_lt64,
            Nat.mod_eq_of_lt hw_lt64, Nat.mod_eq_of_lt hprod1_lt64, Nat.mod_eq_of_lt hin32] at hc
          exact ⟨rfl, Or.inr fun ⟨hl, _, _, hp1, _, ha, _⟩ => hc ⟨hl, hp1, by omega, by omega⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
