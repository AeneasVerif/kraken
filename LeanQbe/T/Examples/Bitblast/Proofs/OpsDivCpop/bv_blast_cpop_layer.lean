/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
public import LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# WP Soundness Proof for `bv_blast_cpop_layer` (`Proofs.OpsDivCpop.bv_blast_cpop_layer`)

Proves `bv_blast_cpop_layer_wp`
(`bvBlastCpopLayerSpec.Le (Func.wp Γ bv_blast_cpop_layer_body)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open Std Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop LeanQbe.T.Examples.Bitblast.Src.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

/-! ## 1. Pure Arithmetic, Separation, & Header/Lits Micro-Kit -/

private theorem lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem zext64_nat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt64_of_lt32 x.isLt)]
private theorem ofNat_zext64 {i : Nat} (hi : i < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 i)).toNat = i := by rw [zext64_nat, bv32_ofNat_toNat hi]
private theorem add_assoc_le {a b c d : Nat} (h : b + c ≤ d) : a + b + c ≤ a + d := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left h a
private theorem mul_step_le {a b w : Nat} (h : a < b) : a * w + w ≤ b * w := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w h
private theorem div2_add1_lt32 {n : Nat} (h : n < 2 ^ 32) : (n + 1) / 2 < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h 1) (by decide))
private theorem two_mul_lt_out {i n : Nat} (h : i < (n + 1) / 2) : 2 * i < n := by
  have h1 := Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.mul_div_le (n + 1) 2)
  rw [Nat.mul_succ] at h1; exact Nat.lt_of_succ_le (Nat.le_of_succ_le_succ h1)
private theorem succ_le_div2 {i n : Nat} (h : 2 * i + 1 < n) : i + 1 ≤ n / 2 :=
  (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [Nat.mul_comm, Nat.mul_succ]; exact h)
private theorem div2_le_not_pair {i n : Nat} (h : ¬ 2 * i + 1 < n) : n / 2 ≤ i :=
  Nat.le_of_not_lt fun hlt => h <| by
    have h1 := Nat.le_trans (Nat.mul_le_mul_left 2 hlt) (Nat.mul_div_le n 2)
    rw [Nat.mul_succ] at h1; exact Nat.lt_of_succ_le h1
private theorem add_sub_ge {x a b : Nat} (h : b ≤ a) : x + a = x + b + (a - b) := by
  rw [Nat.add_assoc, Nat.add_sub_of_le h]
private theorem lt64_2m {i : Nat} (h : i < 2 ^ 32) : 2 * i < 2 ^ 64 :=
  Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide)) (by decide)
private theorem lt64_2m1 {i : Nat} (h : i < 2 ^ 32) : 2 * i + 1 < 2 ^ 64 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by decide)) 1) (by decide)
private theorem z3264 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {va : BitVec 32} {k : K1 rs i64} (ha : a.val = va)
    (h : wp Γ Q X (k (va.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m := head_wp_zext ha (by decide) h
private theorem t6432 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {va : BitVec 64} {k : K1 rs i32} (ha : a.val = va)
    (h : wp Γ Q X (k (va.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (a, ())) k) m := head_wp_trunc ha (by decide) h
private theorem sep5_hdr {H A B C R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ B ⋆ C ⋆ R) m) : (H ⋆ (A ⋆ B ⋆ C ⋆ R)) m := by
  rw [sep_assoc H A B, sep_assoc H (A ⋆ B) C, sep_assoc H (A ⋆ B ⋆ C) R] at hm; exact hm
private theorem sep5_hdr_inv {H A B C R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ B ⋆ C ⋆ R)) m) : (H ⋆ A ⋆ B ⋆ C ⋆ R) m := by
  rw [← sep_assoc H (A ⋆ B ⋆ C) R, ← sep_assoc H (A ⋆ B) C, ← sep_assoc H A B] at hm; exact hm
private theorem sep5_lits {H A B C R : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ A ⋆ B ⋆ C ⋆ R) m) : (C ⋆ (H ⋆ A ⋆ B ⋆ R)) m := by
  rw [sep_assoc (H ⋆ A ⋆ B) C R, sep_comm C R, ← sep_assoc (H ⋆ A ⋆ B) R C, sep_comm _ C] at hm
  exact hm
private theorem sep5_lits_inv {H A B C R : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (H ⋆ A ⋆ B ⋆ R)) m) : (H ⋆ A ⋆ B ⋆ C ⋆ R) m := by
  rw [sep_comm C, sep_assoc (H ⋆ A ⋆ B) R C, sep_comm R C, ← sep_assoc (H ⋆ A ⋆ B) C R] at hm
  exact hm
private theorem hdr_load_oom {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bvHdrMem h s ⋆ R) m) : loadVal m i32 (h + 120#64) = some s.oom := by
  unfold bvHdrMem at hm; rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  have hl := loadVal_array (t := i32) (xs := s.u32s) (i := 10) (by decide) (show 10 < 12 by decide)
    hm; rw [BitVec.add_assoc] at hl; exact hl
private theorem hdr_store_oom {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop} {m : Mem 64}
    (v : BitVec 32) (hm : (bvHdrMem h s ⋆ R) m) :
    storeOk m i32 (h + 120#64) ∧
      (bvHdrMem h { s with oom := v } ⋆ R) (storeMem m i32 (h + 120#64) v) := by
  unfold bvHdrMem at hm ⊢; rw [sep_comm (array64 h s.u64s), sep_assoc] at hm
  have hs := store_array (t := i32) (xs := s.u32s) (i := 10) v (by decide) (show 10 < 12 by decide)
    hm; rw [BitVec.add_assoc] at hs
  exact ⟨hs.1, by rw [sep_comm (array64 h _), sep_assoc]; exact hs.2⟩
private theorem hdr_load_lits_ptr {h : BitVec 64} {s : BVHdrState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (bvHdrMem h s ⋆ R) m) : loadVal m i64 (h + 56#64) = some s.lits_ptr := by
  unfold bvHdrMem at hm; rw [sep_assoc] at hm
  exact loadVal_array64 (xs := s.u64s) (i := 7) (show 7 < 10 by decide) hm
private theorem addr_off_i32 (base : BitVec 64) (x : BitVec 32) :
    base + x.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (4 * x.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, zext64_nat, show (4#64 : BitVec 64).toNat = 4 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm]
private theorem layer_off_toNat (off : BitVec 32) (e : BitVec 64) {k : Nat}
    (he : e.toNat = k) (hfit : off.toNat + k < 2 ^ 32) :
    (BitVec.setWidth 32 (off.setWidth 64 + e)).toNat = off.toNat + k := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, zext64_nat, he,
    Nat.mod_eq_of_lt (lt64_of_lt32 hfit), Nat.mod_eq_of_lt hfit]
private theorem disj_to_pres {o1 l1 o2 l2 i w p : Nat}
    (hdisj : DisjointSlice o1 l1 o2 l2) (hi : i * w ≤ l1) (h2 : o2 ≤ p) (h3 : p < o2 + l2) :
    p < o1 ∨ o1 + i * w ≤ p :=
  hdisj.elim (fun h => Or.inr (Nat.le_trans (Nat.add_le_add_left hi o1) (Nat.le_trans h h2)))
    (fun h => Or.inl (Nat.lt_of_lt_of_le h3 h))
private theorem disj_sub {o1 l1 o2 l2 a1 w1 a2 w2 : Nat} (hdisj : DisjointSlice o1 l1 o2 l2)
    (h1a : o1 ≤ a1) (h1b : a1 + w1 ≤ o1 + l1) (h2a : o2 ≤ a2) (h2b : a2 + w2 ≤ o2 + l2) :
    DisjointSlice a2 w2 a1 w1 :=
  hdisj.elim (fun h => Or.inr (Nat.le_trans h1b (Nat.le_trans h h2a)))
    (fun h => Or.inl (Nat.le_trans h2b (Nat.le_trans h h1a)))

/-! ## 2. Loop Invariant & Step Preservation Lemmas -/

private def cpopElemOk (in_off out_off in_len w : BitVec 32) (g0 g : Aig)
    (lp0 lp : List (BitVec 32)) (k : Nat) (ρ : Nat → Bool) : Prop :=
  if 2 * k + 1 < in_len.toNat then
    sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
      sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat +
        sliceVal g0 ρ lp0 (in_off.toNat + (2 * k + 1) * w.toNat) w.toNat
  else sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat =
    sliceVal g0 ρ lp0 (in_off.toNat + (2 * k) * w.toNat) w.toNat

private def cpopLayerLoopInv (h : BitVec 64) (in_off out_off in_len w : BitVec 32)
    (hdr0 : BVHdrState) (g0 : Aig) (lp0 : List (BitVec 32)) (R : Mem 64 → Prop)
    (i : Nat) (hdr : BVHdrState) (g : Aig) (aw : List (BitVec 64))
    (ht lp : List (BitVec 32)) (ml : Mem 64) : Prop :=
  i ≤ (in_len.toNat + 1) / 2 ∧ hdr0.AigFrame hdr ∧ g0 ≤ g ∧
    g.nodes.size ≤ g0.nodes.size + min i (in_len.toNat / 2) * (9 * w.toNat) ∧
    AigInv hdr g aw ht ∧ lp.length = lp0.length ∧ hdr.oom = 0#32 ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + i * w.toNat ≤ p → lp.getD p 0#32 = lp0.getD p 0#32) ∧
    SliceLitsWf hdr lp out_off.toNat (i * w.toNat) ∧
    (∀ k, k < i → ∀ ρ, cpopElemOk in_off out_off in_len w g0 g lp0 lp k ρ) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) ml

private theorem pres_step {out_off dst i w : Nat} {lp0 lp lp' : List (BitVec 32)}
    (hdst : dst = out_off + i * w)
    (hpres : ∀ p, p < out_off ∨ out_off + i * w ≤ p → lp.getD p 0#32 = lp0.getD p 0#32)
    (hpres' : ∀ p, p < dst ∨ dst + w ≤ p → lp'.getD p 0#32 = lp.getD p 0#32) :
    ∀ p, p < out_off ∨ out_off + (i + 1) * w ≤ p → lp'.getD p 0#32 = lp0.getD p 0#32 := by
  intro p hp
  have h1 : p < dst ∨ dst + w ≤ p := by
    rw [hdst]; exact hp.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
      fun h => by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at h; exact Or.inr h
  have h2 : p < out_off ∨ out_off + i * w ≤ p := hp.elim Or.inl fun h => by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at h
    exact Or.inr (Nat.le_trans (Nat.le_add_right _ _) h)
  exact (hpres' p h1).trans (hpres p h2)

private theorem sliceLitsWf_in_sub {hdr0 hdr : BVHdrState} {g0 g : Aig}
    {aw0 aw : List (BitVec 64)} {ht0 ht lp0 lp : List (BitVec 32)}
    {in_off out_off outLen i w k : Nat} (hinv0 : AigInv hdr0 g0 aw0 ht0)
    (hinv : AigInv hdr g aw ht) (hf : hdr0.AigFrame hdr) (hg : g0 ≤ g)
    (hin : in_off + k * w + w ≤ hdr0.lits_len.toNat) (hsub : k * w + w ≤ outLen)
    (hdisj : DisjointSlice out_off (i * w) in_off outLen)
    (hwf_in : SliceLitsWf hdr0 lp0 in_off outLen)
    (hpres : ∀ p, p < out_off ∨ out_off + i * w ≤ p → lp.getD p 0#32 = lp0.getD p 0#32) :
    SliceLitsWf hdr lp (in_off + k * w) w := by
  refine ⟨by rw [hf.lits_len]; exact hin, fun j hj => ?_⟩
  have hkj : k * w + j < outLen := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hsub
  have hlt_w := hwf_in.2 (k * w + j) hkj; rw [← Nat.add_assoc] at hlt_w
  rw [hpres _ (disj_to_pres hdisj (Nat.le_refl _) (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_add_right _ _)) (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left hkj _))]
  exact Nat.lt_of_lt_of_le hlt_w (aigLen_le_of_inv_le hinv0 hinv hg)

private theorem sliceVal_in_eq {hdr0 : BVHdrState} {g0 g : Aig} {aw0 : List (BitVec 64)}
    {ht0 lp0 lp : List (BitVec 32)} {in_off out_off l1 l2 i w k : Nat} {ρ : Nat → Bool}
    (hinv0 : AigInv hdr0 g0 aw0 ht0) (hg : g0 ≤ g) (hdisj : DisjointSlice out_off l1 in_off l2)
    (hiw : i * w ≤ l1) (hsub : k * w + w ≤ l2) (hwf_in : SliceLitsWf hdr0 lp0 in_off l2)
    (hpres : ∀ p, p < out_off ∨ out_off + i * w ≤ p → lp.getD p 0#32 = lp0.getD p 0#32) :
    sliceVal g ρ lp (in_off + k * w) w = sliceVal g0 ρ lp0 (in_off + k * w) w := by
  have hb := add_assoc_le (a := in_off) hsub
  rw [sliceVal_eq_of_agree (fun p hp1 hp2 => hpres p (disj_to_pres hdisj hiw
      (Nat.le_trans (Nat.le_add_right _ _) hp1) (Nat.lt_of_lt_of_le hp2 hb))),
    sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨Nat.le_add_right _ _, hb⟩)]

private theorem cpop_step_inv {h : BitVec 64} {in_off out_off in_len w dst : BitVec 32} {i : Nat}
    {hdr0 hdr hdr' : BVHdrState} {g0 g g' : Aig} {aw aw' : List (BitVec 64)}
    {ht ht' lp0 lp lp' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hlt : i < (in_len.toNat + 1) / 2)
    (hiw : i * w.toNat + w.toNat ≤ ((in_len.toNat + 1) / 2) * w.toNat)
    (hout : out_off.toNat + ((in_len.toNat + 1) / 2) * w.toNat ≤ hdr0.lits_len.toNat)
    (hdst : dst.toNat = out_off.toNat + i * w.toNat)
    (hinv : AigInv hdr g aw ht) (hinv' : AigInv hdr' g' aw' ht')
    (hf : hdr0.AigFrame hdr) (hf' : hdr.AigFrame hdr') (hg : g0 ≤ g) (hg' : g ≤ g')
    (hsz_next : g'.nodes.size ≤ g0.nodes.size + min (i + 1) (in_len.toNat / 2) * (9 * w.toNat))
    (hlen : lp.length = lp0.length) (hlen' : lp'.length = lp.length) (ho' : hdr'.oom = 0#32)
    (hwf_out : SliceLitsWf hdr lp out_off.toNat (i * w.toNat))
    (hwf_c : SliceLitsWf hdr' lp' dst.toNat w.toNat)
    (hpres : ∀ p, p < out_off.toNat ∨ out_off.toNat + i * w.toNat ≤ p →
      lp.getD p 0#32 = lp0.getD p 0#32)
    (hpres' : ∀ p, p < dst.toNat ∨ dst.toNat + w.toNat ≤ p → lp'.getD p 0#32 = lp.getD p 0#32)
    (hstep : ∀ k, k < i → ∀ ρ, cpopElemOk in_off out_off in_len w g0 g lp0 lp k ρ)
    (hcur : ∀ ρ, cpopElemOk in_off out_off in_len w g0 g' lp0 lp' i ρ)
    (hm' : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m') :
    cpopLayerLoopInv h in_off out_off in_len w hdr0 g0 lp0 R (i + 1) hdr' g' aw' ht' lp' m' := by
  have hf0' := hf.trans hf'
  refine ⟨hlt, hf0', Aig.extends_trans hg hg', hsz_next, hinv', hlen'.trans hlen, ho',
    pres_step hdst hpres hpres', ?_, ?_, hm'⟩
  · rw [Nat.add_mul, Nat.one_mul]
    refine ⟨by rw [hf0'.lits_len]; exact Nat.le_trans (Nat.add_le_add_left hiw _) hout,
      fun j hj => ?_⟩
    by_cases hjlt : j < i * w.toNat
    · rw [hpres' (out_off.toNat + j) (Or.inl (by rw [hdst]; exact Nat.add_lt_add_left hjlt _))]
      exact Nat.lt_of_lt_of_le (hwf_out.2 j hjlt) (aigLen_le_of_inv_le hinv hinv' hg')
    · rw [add_sub_ge (Nat.le_of_not_lt hjlt), ← hdst]
      exact hwf_c.2 (j - i * w.toNat) (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hjlt) hj)
  · intro k hk ρ
    by_cases hki : k = i
    · subst k; exact hcur ρ
    · have hklt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki
      have hk_old := hstep k hklt ρ; unfold cpopElemOk at hk_old ⊢
      have hsub_k := add_assoc_le (a := out_off.toNat) (mul_step_le (w := w.toNat) hklt)
      have hk_agree : sliceVal g' ρ lp' (out_off.toNat + k * w.toNat) w.toNat =
          sliceVal g ρ lp (out_off.toNat + k * w.toNat) w.toNat := by
        rw [sliceVal_eq_of_agree (fun p _ hp2 =>
          hpres' p (Or.inl (by rw [hdst]; exact Nat.lt_of_lt_of_le hp2 hsub_k)))]
        exact sliceVal_extend_aig hinv hg' (sliceLitsWf_sub hwf_out ⟨Nat.le_add_right _ _, hsub_k⟩)
      by_cases h2k : 2 * k + 1 < in_len.toNat <;> simp only [h2k, ↓reduceIte] at hk_old ⊢ <;>
        rwa [hk_agree]

/-! ## 3. `bv_blast_cpop_layer_wp` -/

/-- WP soundness proof for `bv_blast_cpop_layer` against `bvBlastCpopLayerSpec`. -/
public theorem bv_blast_cpop_layer_wp (Γ : Env)
    (hΓ_ok : Γ.Has "bv_slice_ok" bvSliceOkSpec)
    (hΓ_add : Γ.Has "bv_blast_add_into" bvBlastAddIntoSpec) :
    bvBlastCpopLayerSpec.Le (Func.wp Γ bv_blast_cpop_layer_body) := by
  intro ⟨h, in_off, out_off, in_len, w, ⟨⟩⟩ m0 Q X
  rintro ⟨hdr0, g0, aw0, ht0, lp0, R, hinv0, hcaplen, hwf, hmem, hpost⟩
  dsimp only [Func.wp, bv_blast_cpop_layer_body]
  let outLen : Nat := (in_len.toNat + 1) / 2
  have hout_32 : outLen < 2 ^ 32 := div2_add1_lt32 in_len.isLt
  have hcur_nat : (in_len.setWidth 64 * w.setWidth 64).toNat = in_len.toNat * w.toNat := by
    rw [BitVec.toNat_mul, zext64_nat, zext64_nat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' in_len.isLt w.isLt) (by decide))]
  have hnew_nat : ((in_len.setWidth 64 + 1) >>> 1).toNat = outLen := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, BitVec.toNat_add,
      zext64_nat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right in_len.isLt 1) (by decide))]
  have hnxt_nat : (((in_len.setWidth 64 + 1) >>> 1) * w.setWidth 64).toNat = outLen * w.toNat := by
    rw [BitVec.toNat_mul, hnew_nat, zext64_nat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' hout_32 w.isLt) (by decide))]
  refine z3264 rfl <| z3264 rfl <| head_wp_mul rfl rfl <| z3264 rfl <| head_wp_add rfl rfl <|
    head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl (c := 1) rfl <| z3264 rfl <|
    head_wp_mul rfl rfl ?_
  dsimp only [Arg.val]
  refine wp_join0 (fun ml => ml = m0 ∧ (hdr0.oom ≠ 0#32 ∨
    ¬(hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧ in_len.toNat * w.toNat < 2 ^ 32 ∧
      outLen * w.toNat < 2 ^ 32 ∧ (0 < in_len.toNat * w.toNat → hdr0.lits_ptr ≠ 0#64) ∧
      (0 < outLen * w.toNat → hdr0.lits_ptr ≠ 0#64) ∧
      in_off.toNat + in_len.toNat * w.toNat ≤ hdr0.lits_len.toNat ∧
      out_off.toNat + outLen * w.toNat ≤ hdr0.lits_len.toNat)))
    (fun _ ml ⟨hml, hbad⟩ => by
      subst hml
      exact head_wp_add rfl rfl <|
        head_wp_store rfl rfl (hdr_store_oom 1#32 (sep5_hdr hmem)) fun m1 hm1 =>
          head_wp_ret rfl <| hpost false { hdr0 with oom := 1#32 } g0 aw0 ht0 lp0 m1
            hdr_with_oom_aigFrame (Aig.extends_rfl g0) (Nat.le_add_right _ _) { hinv0 with } rfl
            (fun _ _ => rfl) (fun _ h => absurd (show (1#32 : BitVec 32) = 0#32 from h) (by decide))
            ⟨fun h => absurd h (by decide),
              fun h => absurd (show (1#32 : BitVec 32) = 0#32 from h) (by decide)⟩
            (fun ho hl h32a h32b hpa hpb ha hb _ _ => False.elim (hbad.elim (fun hne => hne ho)
              (fun hnot => hnot ⟨hl, h32a, h32b, hpa, hpb, ha, hb⟩)))
            (fun h => absurd h (by decide)) (sep5_hdr_inv hm1)) ?_
  intro J hJ
  apply head_wp_add rfl rfl; apply head_wp_load rfl (hdr_load_oom (sep5_hdr hmem))
  apply head_wp_cmp_ne rfl rfl
  refine wp_jnz_decide (hdr0.oom ≠ 0#32)
    (by dsimp only [Arg.val]; by_cases h : hdr0.oom = 0#32 <;> simp [h])
    (fun ho => head_wp_jump rfl rfl (hJ m0 ⟨rfl, Or.inl ho⟩)) fun ho_n => ?_
  have ho0 : hdr0.oom = 0#32 := Classical.not_not.mp ho_n
  apply head_wp_cmp_ugt rfl rfl
  refine wp_jnz_decide (4294967295 < in_len.toNat * w.toNat)
    (by dsimp only [Arg.val]; rw [BitVec.ult, hcur_nat]; rfl)
    (fun hgt => head_wp_jump rfl rfl (hJ m0 ⟨rfl, Or.inr fun ⟨_, h32a, _⟩ =>
      Nat.not_lt.mpr (Nat.le_of_lt_succ h32a) hgt⟩)) fun hle1 => ?_
  have hin32 : in_len.toNat * w.toNat < 2 ^ 32 := Nat.lt_succ_of_le (Nat.not_lt.mp hle1)
  apply head_wp_cmp_ugt rfl rfl
  refine wp_jnz_decide (4294967295 < outLen * w.toNat)
    (by dsimp only [Arg.val]; rw [BitVec.ult, hnxt_nat]; rfl)
    (fun hgt => head_wp_jump rfl rfl (hJ m0 ⟨rfl, Or.inr fun ⟨_, _, h32b, _⟩ =>
      Nat.not_lt.mpr (Nat.le_of_lt_succ h32b) hgt⟩)) fun hle2 => ?_
  have hout32 : outLen * w.toNat < 2 ^ 32 := Nat.lt_succ_of_le (Nat.not_lt.mp hle2)
  have hcur32 : ((in_len.setWidth 64 * w.setWidth 64).setWidth 32).toNat =
      in_len.toNat * w.toNat := by rw [BitVec.toNat_setWidth, hcur_nat, Nat.mod_eq_of_lt hin32]
  have hnxt32 : ((((in_len.setWidth 64 + 1) >>> 1) * w.setWidth 64).setWidth 32).toNat =
      outLen * w.toNat := by rw [BitVec.toNat_setWidth, hnxt_nat, Nat.mod_eq_of_lt hout32]
  apply t6432 rfl; dsimp only [Arg.val]
  refine head_wp_call rfl (hΓ_ok _ m0 _ _ ⟨hdr0, _, sep5_hdr hmem, ?_⟩); dsimp only [vals, Arg.val]
  refine wp_jnz_decide (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧
      (0 < in_len.toNat * w.toNat → hdr0.lits_ptr ≠ 0#64) ∧ in_off.toNat ≤ hdr0.lits_len.toNat ∧
      in_len.toNat * w.toNat ≤ hdr0.lits_len.toNat - in_off.toNat)
    (by simp only [Arg.val, hcur32]) ?_
    (fun hok1_n => head_wp_jump rfl rfl (hJ m0 ⟨rfl, Or.inr fun ⟨hl, _, _, hp1, _, ha, _⟩ =>
      hok1_n ⟨hl, hp1, Nat.le_trans (Nat.le_add_right _ _) ha, Nat.le_sub_of_add_le' ha⟩⟩))
  intro ⟨hlencap, hp1, hin_a, hin_b⟩; have hin := (Nat.le_sub_iff_add_le' hin_a).mp hin_b
  apply t6432 rfl; dsimp only [Arg.val]
  refine head_wp_call rfl (hΓ_ok _ m0 _ _ ⟨hdr0, _, sep5_hdr hmem, ?_⟩); dsimp only [vals, Arg.val]
  refine wp_jnz_decide (hdr0.lits_len.toNat ≤ hdr0.lits_cap.toNat ∧
      (0 < outLen * w.toNat → hdr0.lits_ptr ≠ 0#64) ∧ out_off.toNat ≤ hdr0.lits_len.toNat ∧
      outLen * w.toNat ≤ hdr0.lits_len.toNat - out_off.toNat) (by simp only [Arg.val, hnxt32]) ?_
    (fun hok2_n => head_wp_jump rfl rfl (hJ m0 ⟨rfl, Or.inr fun ⟨hl, _, _, _, hp2, _, hb⟩ =>
      hok2_n ⟨hl, hp2, Nat.le_trans (Nat.le_add_right _ _) hb, Nat.le_sub_of_add_le' hb⟩⟩))
  intro ⟨_, hp2, hout_a, hout_b⟩; have hout := (Nat.le_sub_iff_add_le' hout_a).mp hout_b
  obtain ⟨hwf_in, hdisj⟩ := hwf ho0 hlencap hin32 hout32 hp1 hp2 hin hout
  have hlen_le_lp0 : hdr0.lits_len.toNat ≤ lp0.length := Nat.le_trans hlencap hcaplen
  have hlen_lt32 : hdr0.lits_len.toNat < 2 ^ 32 := hdr0.lits_len.isLt
  apply head_wp_add rfl rfl; apply head_wp_load rfl (hdr_load_lits_ptr (sep5_hdr hmem))
  refine wp_while_state1
    (fun st : Nat × BVHdrState × Aig × List (BitVec 64) × List (BitVec 32) × List (BitVec 32) =>
      BitVec.ofNat 32 st.1) (fun st => outLen - st.1)
    (fun st ml => cpopLayerLoopInv h in_off out_off in_len w hdr0 g0 lp0 R
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2 ml)
    (fun J2 hJ2 => head_wp_jump rfl rfl (hJ2 (0, hdr0, g0, aw0, ht0, lp0) m0
      ⟨Nat.zero_le _, Modifies.refl _ _, Aig.extends_rfl g0, by simp, hinv0, rfl, ho0,
        fun _ _ => rfl, by simpa using sliceLitsWf_zero out_off.toNat hout_a,
        fun _ hk => False.elim (Nat.not_lt_zero _ hk), hmem⟩)) ?_
  rintro J2 ⟨i, hdr, g, aw, ht, lp⟩ ml
    ⟨hle, hf, hg, hsz, hinv, hlen, ho, hpres, hwf_out, hstep, hml⟩ hIH
  dsimp only [Blocks.get]
  have hi_lt32 : i < 2 ^ 32 := Nat.lt_of_le_of_lt hle hout_32
  have hi32 : (BitVec.ofNat 32 i).toNat = i := bv32_ofNat_toNat hi_lt32
  apply z3264 rfl; apply head_wp_cmp_ult rfl rfl
  refine wp_jnz_decide (i < outLen)
    (by dsimp only [Arg.val]; rw [BitVec.ult, zext64_nat, hi32, hnew_nat]) ?_ ?_
  · intro hlt
    have hi2_lt : 2 * i < in_len.toNat := two_mul_lt_out hlt
    have hi2w_lt := mul_step_le (w := w.toNat) hi2_lt; have hiw_lt := mul_step_le (w := w.toNat) hlt
    have hop1_fit := Nat.le_trans (add_assoc_le (a := in_off.toNat) hi2w_lt) hin
    have hdst_fit := Nat.le_trans (add_assoc_le (a := out_off.toNat) hiw_lt) hout
    have hop1_lt32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hop1_fit) hlen_lt32
    have hdst_lt32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hdst_fit) hlen_lt32
    let op1_bv := BitVec.setWidth 32 (in_off.setWidth 64 +
      (2 : BitVec 64) * (BitVec.ofNat 32 i).setWidth 64 * w.setWidth 64)
    let dst_bv := BitVec.setWidth 32 (out_off.setWidth 64 +
      (BitVec.ofNat 32 i).setWidth 64 * w.setWidth 64)
    have hop1_nat : op1_bv.toNat = in_off.toNat + 2 * i * w.toNat :=
      layer_off_toNat in_off _ (by
        rw [BitVec.toNat_mul, BitVec.toNat_mul, ofNat_zext64 hi_lt32, zext64_nat,
          show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (lt64_2m hi_lt32),
          Nat.mod_eq_of_lt (lt64_of_lt32 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hop1_lt32))])
        hop1_lt32
    have hdst_nat : dst_bv.toNat = out_off.toNat + i * w.toNat :=
      layer_off_toNat out_off _ (by
        rw [BitVec.toNat_mul, ofNat_zext64 hi_lt32, zext64_nat,
          Nat.mod_eq_of_lt (lt64_of_lt32 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hdst_lt32))])
        hdst_lt32
    have hiw_le : i * w.toNat ≤ outLen * w.toNat := Nat.le_trans (Nat.le_add_right _ _) hiw_lt
    have hdisj_i :
        DisjointSlice out_off.toNat (i * w.toNat) in_off.toNat (in_len.toNat * w.toNat) :=
      hdisj.elim (fun h1 => Or.inl (Nat.le_trans (Nat.add_le_add_left hiw_le _) h1)) Or.inr
    have hwf_a := sliceLitsWf_in_sub hinv0 hinv hf hg hop1_fit hi2w_lt hdisj_i hwf_in hpres
    refine z3264 rfl <| z3264 rfl <| head_wp_mul rfl rfl <| z3264 rfl <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <| t6432 rfl <| z3264 rfl <| z3264 rfl <| z3264 rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| t6432 rfl ?_
    refine wp_join0 (fun ms => ∃ hdr' g' aw' ht' lp',
        cpopLayerLoopInv h in_off out_off in_len w hdr0 g0 lp0 R (i + 1) hdr' g' aw' ht' lp' ms)
      (fun _ ms ⟨hdr', g', aw', ht', lp', hinvNext⟩ => by
        apply head_wp_add rfl rfl
        exact head_wp_jump rfl
          (by dsimp only [vals, Arg.val]; rw [bv32_ofNat_add1 (Nat.lt_of_le_of_lt hlt hout_32)])
          (hIH (i + 1, hdr', g', aw', ht', lp') ms
            (Nat.sub_lt_sub_left hlt (Nat.lt_succ_self i)) hinvNext)) ?_
    intro J1 hJ1
    have h2i1_bv : ((2 : BitVec 64) * (BitVec.ofNat 32 i).setWidth 64 + 1).toNat = 2 * i + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, ofNat_zext64 hi_lt32,
        show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (lt64_2m hi_lt32), Nat.mod_eq_of_lt (lt64_2m1 hi_lt32)]
    refine z3264 rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| z3264 rfl <|
      head_wp_cmp_ult rfl rfl ?_
    refine wp_jnz_decide (2 * i + 1 < in_len.toNat)
      (by dsimp only [Arg.val]; rw [BitVec.ult, h2i1_bv, zext64_nat]) ?_ fun hnpair => ?_
    · intro hpair
      have hi21w_lt := mul_step_le (w := w.toNat) hpair
      have hop2_fit := Nat.le_trans (add_assoc_le (a := in_off.toNat) hi21w_lt) hin
      have hop2_lt32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hop2_fit) hlen_lt32
      have hop2_nat := layer_off_toNat in_off
        (((2 : BitVec 64) * (BitVec.ofNat 32 i).setWidth 64 + 1) * w.setWidth 64)
        (k := (2 * i + 1) * w.toNat) (by
          rw [BitVec.toNat_mul, h2i1_bv, zext64_nat,
            Nat.mod_eq_of_lt (lt64_of_lt32 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hop2_lt32))])
        hop2_lt32
      have hwf_b := sliceLitsWf_in_sub hinv0 hinv hf hg hop2_fit hi21w_lt hdisj_i hwf_in hpres
      refine z3264 rfl <| z3264 rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        z3264 rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <| t6432 rfl ?_
      dsimp only [Arg.val]; refine head_wp_call rfl (hΓ_add _ ml _ _ ?_); dsimp only [vals, Arg.val]
      refine ⟨hdr, g, aw, ht, lp, R, hinv, by rw [hf.lits_cap, hlen]; exact hcaplen,
        fun _ _ _ _ _ _ => ⟨by rwa [hop1_nat], by rwa [hop2_nat],
          by rw [hop1_nat, hdst_nat]; exact disj_sub (hdisj.elim Or.inr Or.inl)
               (Nat.le_add_right _ _) (add_assoc_le hi2w_lt)
               (Nat.le_add_right _ _) (add_assoc_le hiw_lt),
          by rw [hop2_nat, hdst_nat]; exact disj_sub (hdisj.elim Or.inr Or.inl)
               (Nat.le_add_right _ _) (add_assoc_le hi21w_lt)
               (Nat.le_add_right _ _) (add_assoc_le hiw_lt)⟩, hml, ?_⟩
      intro ret hdr' g' aw' ht' lp' m' hf' hg' hsz' hinv' hlen' hpres' _ hret_iff hbound' hval' hm'
      have hi1_div : i + 1 ≤ in_len.toNat / 2 := succ_le_div2 hpair
      have hsz_i : g.nodes.size ≤ g0.nodes.size + i * (9 * w.toNat) := by
        rwa [Nat.min_eq_left (Nat.le_of_succ_le hi1_div)] at hsz
      have hsz_step : g'.nodes.size ≤ g0.nodes.size + (i + 1) * (9 * w.toNat) := by
        rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
        exact Nat.le_trans hsz' (Nat.add_le_add_right hsz_i _)
      refine head_wp_jnz rfl ?_ ?_
      · intro hr
        refine head_wp_jump rfl rfl (hJ1 m' ⟨hdr', g', aw', ht', lp',
          cpop_step_inv hlt hiw_lt hout hdst_nat hinv hinv' hf hf' hg hg'
            (by rwa [Nat.min_eq_left hi1_div]) hlen hlen' (hret_iff.mp hr) hwf_out (hval' hr).1
            hpres hpres' hstep (fun ρ => ?_) hm'⟩)
        unfold cpopElemOk; simp only [hpair, ↓reduceIte]
        rw [← hdst_nat, (hval' hr).2 ρ, hop1_nat, hop2_nat,
          sliceVal_in_eq hinv0 hg hdisj hiw_le hi2w_lt hwf_in hpres,
          sliceVal_in_eq hinv0 hg hdisj hiw_le hi21w_lt hwf_in hpres]
      · intro hr
        have hoom' : hdr'.oom ≠ 0#32 :=
          fun h0 => Bool.false_ne_true (hr.symm.trans (hret_iff.mpr h0))
        have hpres0_all : ∀ p, p < out_off.toNat ∨ out_off.toNat + outLen * w.toNat ≤ p →
            lp'.getD p 0#32 = lp0.getD p 0#32 := fun p hp =>
          (hpres' p (hdst_nat.symm ▸ hp.elim
            (fun h1 => Or.inl (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
            (fun h1 => Or.inr (Nat.le_trans (add_assoc_le hiw_lt) h1)))).trans
          (hpres p (hp.elim Or.inl fun h1 =>
            Or.inr (Nat.le_trans (Nat.add_le_add_left hiw_le _) h1)))
        refine head_wp_ret rfl (hpost false hdr' g' aw' ht' lp' m' (hf.trans hf')
          (Aig.extends_trans hg hg')
          (Nat.le_trans hsz_step (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi1_div) _))
          hinv' (hlen'.trans hlen) hpres0_all (fun hne => absurd ho0 hne)
          ⟨fun h => absurd h (by decide), fun hz => absurd hz hoom'⟩
          (fun _ _ _ _ _ _ _ _ ha hb => by
            have hrem : i * (9 * w.toNat) + 9 * w.toNat ≤ in_len.toNat / 2 * (9 * w.toNat) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi1_div
            have hsz_a : g.A + 1 + g.nodes.size + 9 * w.toNat ≤ hdr.aig_cap.toNat := by
              rw [hf.aig_cap, ← hg.1]
              have h1 := Nat.add_le_add_right (Nat.add_le_add_left hsz_i (g0.A + 1)) (9 * w.toNat)
              rw [← Nat.add_assoc (g0.A + 1), Nat.add_assoc (g0.A + 1 + g0.nodes.size)] at h1
              exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_left hrem _) ha)
            have hsz_b : g.nodes.size + 9 * w.toNat ≤ bvMaxGates := by
              have h1 := Nat.add_le_add_right hsz_i (9 * w.toNat); rw [Nat.add_assoc] at h1
              exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_left hrem _) hb)
            exact absurd (hbound' ho (by rw [hf.lits_cap, hf.lits_len]; exact hlencap)
              (fun hw => hf.lits_ptr ▸ hp1 (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _)
                hi2_lt) hw))
              (by rw [hf.lits_len, hop1_nat]; exact hop1_fit)
              (by rw [hf.lits_len, hop2_nat]; exact hop2_fit)
              (by rw [hf.lits_len, hdst_nat]; exact hdst_fit) hsz_a hsz_b) hoom')
          (fun h => absurd h (by decide)) hm')
    · refine wp_while_state1 (fun st : Nat × List (BitVec 32) => BitVec.ofNat 32 st.1)
        (fun st => w.toNat - st.1)
        (fun st mc => st.1 ≤ w.toNat ∧ st.2.length = lp.length ∧
          (∀ p, p < dst_bv.toNat ∨ dst_bv.toNat + st.1 ≤ p → st.2.getD p 0#32 = lp.getD p 0#32) ∧
          (∀ j, j < st.1 → st.2.getD (dst_bv.toNat + j) 0#32 = lp.getD (op1_bv.toNat + j) 0#32) ∧
          (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
            array (t := i32) hdr.lits_ptr st.2 ⋆ R) mc)
        (fun Jc hJc => head_wp_jump rfl rfl (hJc (0, lp) ml ⟨Nat.zero_le _, rfl, fun _ _ => rfl,
          fun _ hk => False.elim (Nat.not_lt_zero _ hk), hml⟩)) ?_
      rintro Jc ⟨idx, lpc⟩ mc ⟨hc_le, hc_len, hc_pres, hc_cp, hc_m⟩ hIHc; dsimp only [Blocks.get]
      have hidx32 := bv32_ofNat_toNat (Nat.lt_of_le_of_lt hc_le w.isLt)
      apply head_wp_cmp_ult rfl rfl
      refine wp_jnz_decide (idx < w.toNat) (by simp [Arg.val, BitVec.ult, hidx32]) ?_ fun hge => ?_
      · intro hidx_lt
        have hsi_len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx_lt _) hop1_fit
        have hdi_len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx_lt _) hdst_fit
        have hlp_ge : hdr0.lits_len.toNat ≤ lpc.length := by rw [hc_len, hlen]; exact hlen_le_lp0
        have hsi_lt : op1_bv.toNat + idx < lpc.length := by
          rw [hop1_nat]; exact Nat.lt_of_lt_of_le hsi_len hlp_ge
        have hdi_lt : dst_bv.toNat + idx < lpc.length := by
          rw [hdst_nat]; exact Nat.lt_of_lt_of_le hdi_len hlp_ge
        have hld_a : hdr0.lits_ptr + (op1_bv + BitVec.ofNat 32 idx).setWidth 64 * 4#64 =
            hdr.lits_ptr + BitVec.ofNat 64 (4 * (op1_bv.toNat + idx)) := by
          rw [hf.lits_ptr, addr_off_i32,
            bv32_add_ofNat_toNat op1_bv (by rw [hop1_nat]; exact Nat.lt_trans hsi_len hlen_lt32)]
        have hst_a : hdr0.lits_ptr + (dst_bv + BitVec.ofNat 32 idx).setWidth 64 * 4#64 =
            hdr.lits_ptr + BitVec.ofNat 64 (4 * (dst_bv.toNat + idx)) := by
          rw [hf.lits_ptr, addr_off_i32,
            bv32_add_ofNat_toNat dst_bv (by rw [hdst_nat]; exact Nat.lt_trans hdi_len hlen_lt32)]
        have hsrc_get : lpc[op1_bv.toNat + idx]'hsi_lt = lp.getD (op1_bv.toNat + idx) 0#32 := by
          rw [getElem_eq_getD lpc 0#32 hsi_lt]; apply hc_pres
          have hdisj_d : DisjointSlice dst_bv.toNat w.toNat op1_bv.toNat w.toNat := by
            rw [hdst_nat, hop1_nat]; exact disj_sub (hdisj.elim Or.inr Or.inl)
              (Nat.le_add_right _ _) (add_assoc_le hi2w_lt)
              (Nat.le_add_right _ _) (add_assoc_le hiw_lt)
          exact hdisj_d.elim (fun h1 => Or.inr (Nat.le_trans (Nat.add_le_add_left hc_le _)
            (Nat.le_trans h1 (Nat.le_add_right _ _))))
            (fun h1 => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidx_lt _) h1))
        refine head_wp_add rfl rfl <| z3264 rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
          head_wp_add rfl rfl <| z3264 rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl ?_
        dsimp only [Arg.val]
        refine head_wp_load rfl (hld_a.symm ▸ loadVal_array (t := i32) (by decide) hsi_lt
          (sep5_lits hc_m)) ?_
        rw [hsrc_get]
        refine head_wp_store rfl rfl (hst_a.symm ▸ store_array (t := i32)
          (lp.getD (op1_bv.toNat + idx) 0#32) (by decide) hdi_lt (sep5_lits hc_m)) fun m1 hm1 => ?_
        refine head_wp_add rfl rfl <| head_wp_jump rfl
          (by dsimp only [vals, Arg.val]; rw [bv32_ofNat_add1 (Nat.lt_of_le_of_lt hidx_lt w.isLt)])
          (hIHc (idx + 1, lpc.set (dst_bv.toNat + idx) (lp.getD (op1_bv.toNat + idx) 0#32)) m1
            (Nat.sub_lt_sub_left hidx_lt (Nat.lt_succ_self idx))
            ⟨hidx_lt, by simp [hc_len], ?_, ?_, sep5_lits_inv hm1⟩)
        · intro p hp
          rw [getD_set_ne _ _ _ _ _ (hp.elim
            (fun h1 => Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
            (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1)))]
          exact hc_pres p (hp.elim Or.inl fun h2 => Or.inr (Nat.le_of_succ_le h2))
        · intro j hj
          by_cases hji : j = idx
          · subst hji; exact getD_set_self lpc 0#32 _ hdi_lt
          · rw [getD_set_ne _ _ _ _ _ (fun heq => hji (Nat.add_left_cancel heq))]
            exact hc_cp j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hji)
      · have hid : idx = w.toNat := Nat.le_antisymm hc_le (Nat.le_of_not_lt hge); subst hid
        have hdiv_le := div2_le_not_pair hnpair
        have hwf_c : SliceLitsWf hdr lpc dst_bv.toNat w.toNat :=
          ⟨by rw [hf.lits_len, hdst_nat]; exact hdst_fit,
            fun j hj => by rw [hc_cp j hj, hop1_nat]; exact hwf_a.2 j hj⟩
        refine head_wp_jump rfl rfl (hJ1 mc ⟨hdr, g, aw, ht, lpc,
          cpop_step_inv hlt hiw_lt hout hdst_nat hinv hinv hf (Modifies.refl _ _) hg
            (Aig.extends_rfl g)
            (by rw [Nat.min_eq_right (Nat.le_succ_of_le hdiv_le)]
                rwa [Nat.min_eq_right hdiv_le] at hsz)
            hlen hc_len ho hwf_out hwf_c hpres hc_pres hstep (fun ρ => ?_) hc_m⟩)
        unfold cpopElemOk; simp only [hnpair, ↓reduceIte]
        have hval_c : sliceVal g ρ lpc (out_off.toNat + i * w.toNat) w.toNat =
            sliceVal g ρ lp (in_off.toNat + 2 * i * w.toNat) w.toNat := by
          apply BitVec.eq_of_getLsbD_eq; intro b hb
          rw [sliceVal_getLsbD hb, sliceVal_getLsbD hb, ← hdst_nat, ← hop1_nat, hc_cp b hb]
        rw [hval_c, sliceVal_in_eq hinv0 hg hdisj hiw_le hi2w_lt hwf_in hpres]
  · intro hge
    have hid : i = outLen := Nat.le_antisymm hle (Nat.le_of_not_lt hge); subst hid
    rw [Nat.min_eq_right (Nat.div_le_div_right (Nat.le_succ _))] at hsz
    refine head_wp_ret rfl (hpost true hdr g aw ht lp ml hf hg hsz hinv hlen hpres
      (fun hne => absurd ho0 hne) ⟨fun _ => ho, fun _ => rfl⟩
      (fun _ _ _ _ _ _ _ _ _ _ => ho) (fun _ => ⟨hwf_out, fun ρ => ?_⟩) hml)
    rw [← sliceSum_extend_aig hinv0 hg hwf_in]
    refine sliceSum_cpop_step_layer fun k hk => ?_
    have hk_s := hstep k hk ρ; unfold cpopElemOk at hk_s
    have hsub1 := add_assoc_le (a := in_off.toNat) (mul_step_le (w := w.toNat) (two_mul_lt_out hk))
    by_cases h2p : 2 * k + 1 < in_len.toNat
    · have hsub2 := add_assoc_le (a := in_off.toNat) (mul_step_le (w := w.toNat) h2p)
      simp only [h2p, ↓reduceIte] at hk_s ⊢
      rw [hk_s, sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨Nat.le_add_right _ _, hsub1⟩),
        sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨Nat.le_add_right _ _, hsub2⟩)]
    · simp only [h2p, ↓reduceIte] at hk_s ⊢
      rw [hk_s, sliceVal_extend_aig hinv0 hg (sliceLitsWf_sub hwf_in ⟨Nat.le_add_right _ _, hsub1⟩)]

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
