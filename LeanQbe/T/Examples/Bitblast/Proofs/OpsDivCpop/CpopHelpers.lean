/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsDivCpopExterns
public import LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop.Basic
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpopHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# Pure Loop Invariant & Postcondition Helpers for `bv_blast_cpop` (`Proofs.OpsDivCpop.CpopHelpers`)

Pure arithmetic, loop-invariant preservation, and postcondition lemmas for `bv_blast_cpop`
(`0` hand-copied C0 ASTs).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsDivCpop
open LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsDivCpop

open scoped LeanQbe.T.C0Grind

private theorem mul_w_sub_one_le (w : Nat) : 9 * (w - 1) * w ≤ 9 * w * w := by
  have h1 : 9 * (w - 1) ≤ 9 * w := Nat.mul_le_mul_left 9 (by c0_grind)
  exact Nat.mul_le_mul_right w h1

public theorem cpop_ww_trunc_toNat {w : BitVec 32} (hw2 : w.toNat * w.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 w * BitVec.setWidth 64 w)).toNat =
      w.toNat * w.toNat := by
  have hw2_64 : w.toNat * w.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' w.isLt w.isLt) (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, FC.bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt hw2_64, Nat.mod_eq_of_lt hw2]

public theorem cpop_half_trunc_toNat {w : BitVec 32} (hwh : (w.toNat + 1) / 2 * w.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 (((BitVec.setWidth 64 w + (1 : BitVec 64)) >>> (1 : Nat)) *
      BitVec.setWidth 64 w)).toNat = (w.toNat + 1) / 2 * w.toNat := by
  have hw1_64 : w.toNat + 1 < 2 ^ 64 := by have := w.isLt; c0_grind
  have hwh_64 : (w.toNat + 1) / 2 * w.toNat < 2 ^ 64 := Nat.lt_trans hwh (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    FC.bv32_setWidth64_toNat, show ((1 : BitVec 64)).toNat = 1 from rfl,
    Nat.mod_eq_of_lt hw1_64, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.mod_eq_of_lt hwh_64, Nat.mod_eq_of_lt hwh]

public theorem cpop_halve_next_bv {curLen : Nat} (hcl : curLen < 2 ^ 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 (BitVec.ofNat 32 curLen) + (1 : BitVec 64)) >>>
      (1 : Nat)) = BitVec.ofNat 32 ((curLen + 1) / 2) := by
  apply BitVec.eq_of_toNat_eq
  have hze : (BitVec.setWidth 64 (BitVec.ofNat 32 curLen)).toNat = curLen := by wnf_omega
  have hcur1 : curLen + 1 < 2 ^ 64 := by c0_grind
  have hhalf : (curLen + 1) / 2 < 2 ^ 32 := by c0_grind
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, hze,
    show ((1 : BitVec 64)).toNat = 1 from rfl, Nat.mod_eq_of_lt hcur1,
    Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt hhalf,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhalf]

private theorem cpop_row_mul_toNat {i : Nat} {w : BitVec 32}
    (hw2 : w.toNat * w.toNat < 2 ^ 32) (hi : i < w.toNat) :
    (BitVec.ofNat 32 i * w).toNat = i * w.toNat := by
  have hiw : i * w.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) hw2
  rw [BitVec.toNat_mul, bv32_ofNat_toNat (by have := w.isLt; c0_grind), Nat.mod_eq_of_lt hiw]

public theorem cpop_row_add_k_toNat (buf0 w : BitVec 32) {i k : Nat}
    (hi : i < w.toNat) (hk : k < w.toNat)
    (hw2 : w.toNat * w.toNat < 2 ^ 32)
    (hfit : buf0.toNat + w.toNat * w.toNat < 2 ^ 32) :
    (buf0 + BitVec.ofNat 32 i * w + BitVec.ofNat 32 k).toNat =
      buf0.toNat + i * w.toNat + k := by
  have hiw_lt : i * w.toNat + w.toNat ≤ w.toNat * w.toNat := by
    have hm := Nat.mul_le_mul_right w.toNat (show i + 1 ≤ w.toNat by c0_grind)
    rwa [Nat.add_mul, Nat.one_mul] at hm
  rw [BitVec.toNat_add, BitVec.toNat_add, cpop_row_mul_toNat hw2 hi,
    bv32_ofNat_toNat (by have := w.isLt; c0_grind),
    Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)]

/-! ## Postcondition Closers -/

public abbrev CpopPostFn (h : Val i64) (a_off w : BitVec 32) (hdr : BVHdrState) (g : Aig)
    (litsPool : List (BitVec 32)) (R : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  ∀ ret hdr' g' aigWords' htSlots' litsPool' m',
    hdr.DcBlastFrame hdr' →
    g ≤ g' →
    g'.nodes.size ≤ g.nodes.size + 9 * w.toNat * w.toNat →
    AigInv hdr' g' aigWords' htSlots' →
    litsPool'.length = litsPool.length →
    (∀ p, p < hdr.lits_len.toNat → litsPool'.getD p 0#32 = litsPool.getD p 0#32) →
    (hdr.oom ≠ 0#32 → hdr'.oom ≠ 0#32) →
    (hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) →
      a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
      w.toNat * w.toNat < 2 ^ 32 →
      (w.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
      w.toNat + (if w.toNat ≤ 1 then 0 else
        w.toNat * w.toNat + (w.toNat + 1) / 2 * w.toNat) ≤
        hdr.lits_cap.toNat - hdr.lits_len.toNat →
      g.A + 1 + g.nodes.size + 9 * w.toNat * w.toNat ≤ hdr.aig_cap.toNat →
      g.nodes.size + 9 * w.toNat * w.toNat ≤ bvMaxGates → hdr'.oom = 0#32) →
    (hdr'.oom ≠ 0#32 →
      ret = 0xFFFFFFFF#32 ∧ hdr.lits_len.toNat ≤ hdr'.lits_len.toNat ∧
      (w.toNat * w.toNat < 2 ^ 32 → (w.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
        hdr'.lits_len = hdr.lits_len)) →
    (hdr'.oom = 0#32 →
      ret = hdr.lits_len ∧
      hdr'.lits_len = hdr.lits_len + w ∧
      hdr'.lits_len.toNat ≤ hdr'.lits_cap.toNat ∧
      SliceLitsWf hdr' litsPool' ret.toNat w.toNat ∧
      ∀ ρ, sliceVal g' ρ litsPool' ret.toNat w.toNat =
        (sliceVal g ρ litsPool a_off.toNat w.toNat).cpop) →
    (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aigWords' ⋆
      array (t := i32) hdr'.ht_ptr htSlots' ⋆
      array (t := i32) hdr'.lits_ptr litsPool' ⋆ R) m' →
    Q (ret, ⟨⟩) m'

public theorem cpop_oom_post {h : Val i64} {a_off w : BitVec 32} {Q : Post [i32]}
    {hdr hdr' : BVHdrState} {g g' : Aig} {aw' : List (BitVec 64)}
    {ht' lp lp' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hf : hdr.DcBlastFrame hdr') (hg : g ≤ g')
    (hsz : g'.nodes.size ≤ g.nodes.size + 9 * w.toNat * w.toNat)
    (hinv' : AigInv hdr' g' aw' ht') (hlen' : lp'.length = lp.length)
    (hpres' : ∀ p, p < hdr.lits_len.toNat → lp'.getD p 0#32 = lp.getD p 0#32)
    (hoom' : hdr'.oom ≠ 0#32) (hlits_le : hdr.lits_len.toNat ≤ hdr'.lits_len.toNat)
    (hlits_eq : w.toNat * w.toNat < 2 ^ 32 → (w.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
      hdr'.lits_len = hdr.lits_len)
    (hnofit : hdr.oom = 0#32 → hdr.lits_len.toNat ≤ hdr.lits_cap.toNat →
      (0 < w.toNat → hdr.lits_ptr ≠ 0#64) → a_off.toNat + w.toNat ≤ hdr.lits_len.toNat →
      w.toNat * w.toNat < 2 ^ 32 → (w.toNat + 1) / 2 * w.toNat < 2 ^ 32 →
      (w.toNat + if w.toNat ≤ 1 then 0 else w.toNat * w.toNat + (w.toNat + 1) / 2 * w.toNat) ≤
        hdr.lits_cap.toNat - hdr.lits_len.toNat →
      g.A + 1 + g.nodes.size + 9 * w.toNat * w.toNat ≤ hdr.aig_cap.toNat →
      g.nodes.size + 9 * w.toNat * w.toNat ≤ bvMaxGates → False)
    (hm' : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m')
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    Q (0xFFFFFFFF#32, ⟨⟩) m' :=
  hpost 0xFFFFFFFF#32 hdr' g' aw' ht' lp' m' hf hg hsz hinv' hlen' hpres'
    (fun _ => hoom')
    (fun a b c d e f g1 g2 g3 => False.elim (hnofit a b c d e f g1 g2 g3))
    (fun _ => ⟨rfl, hlits_le, hlits_eq⟩)
    (fun hz => absurd hz hoom') hm'

public theorem cpop_alloc_rel_oom_post {h : Val i64} {a_off w : BitVec 32} {Q : Post [i32]}
    {hdr hdrK : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hw1_gt : 1 < w.toNat) (hf : hdr.DcBlastFrame hdrK) (haig : hdrK.aig_len = hdr.aig_len)
    (hinv : AigInv hdr g aw ht)
    (hnofit : (w.toNat + (w.toNat * w.toNat + (w.toNat + 1) / 2 * w.toNat)) ≤
      hdr.lits_cap.toNat - hdr.lits_len.toNat → False)
    (hm' : (bvHdrMem h { hdrK with lits_len := hdr.lits_len, oom := 1#32 } ⋆
      array64 hdrK.aig_ptr aw ⋆ array (t := i32) hdrK.ht_ptr ht ⋆
      array (t := i32) hdrK.lits_ptr lp ⋆ R) m')
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    Q (0xFFFFFFFF#32, ⟨⟩) m' := by
  have hinvK : AigInv hdrK g aw ht := aigInv_of_dcBlastFrame hinv hf haig
  refine cpop_oom_post (hf.with_lits_len_oom hdr.lits_len 1#32) (Aig.extends_rfl g) (by c0_grind)
    { hinvK with } rfl (fun _ _ => rfl) (by simp) (Nat.le_refl _) (fun _ _ => rfl) ?_ hm' hpost
  intro _ _ _ _ _ _ hcap _ _
  have hle1 : ¬ w.toNat ≤ 1 := by c0_grind
  simp only [hle1, ↓reduceIte] at hcap
  exact hnofit hcap

public theorem cpop_w1_post {h : Val i64} {a_off w : BitVec 32} {Q : Post [i32]}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (ho : hdr.oom = 0#32) (hw1_eq : w = 1#32)
    (ha_lp : a_off.toNat < lp.length) (hout_lp : hdr.lits_len.toNat < lp.length)
    (hl1_nat : ({ hdr with lits_len := hdr.lits_len + w } : BVHdrState).lits_len.toNat =
      hdr.lits_len.toNat + w.toNat)
    (hl1_cap : ({ hdr with lits_len := hdr.lits_len + w } : BVHdrState).lits_len.toNat ≤
      hdr.lits_cap.toNat)
    (hinv : AigInv hdr g aw ht) (hwf_a : SliceLitsWf hdr lp a_off.toNat w.toNat)
    (hm' : (bvHdrMem h { hdr with lits_len := hdr.lits_len + w } ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr (lp.set hdr.lits_len.toNat (lp[a_off.toNat]'ha_lp)) ⋆ R) m')
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    Q (hdr.lits_len, ⟨⟩) m' := by
  have hw1_n : w.toNat = 1 := by rw [hw1_eq]; rfl
  let lp1 := lp.set hdr.lits_len.toNat (lp[a_off.toNat]'ha_lp)
  have hget_a : lp1.getD hdr.lits_len.toNat 0#32 = lp.getD a_off.toNat 0#32 := by
    dsimp [lp1]; rw [getD_set_self lp 0#32 _ hout_lp, getElem_eq_getD lp 0#32]
  refine hpost hdr.lits_len { hdr with lits_len := hdr.lits_len + w } g aw ht lp1 m'
    (blastFrame_with_lits_len hdr _) (Aig.extends_rfl g) (by c0_grind) { hinv with } (by simp [lp1])
    (fun p hp => by dsimp [lp1]; exact getD_set_ne _ _ _ _ _ (by c0_grind))
    (fun hne => absurd ho hne) (fun _ _ _ _ _ _ _ _ _ => ho) (fun hne => absurd ho hne)
    (fun _ => ⟨rfl, rfl, hl1_cap,
      ⟨by c0_grind, fun j hj => by
        obtain rfl : j = 0 := by c0_grind
        rw [Nat.add_zero, hget_a]; exact hwf_a.2 0 (by c0_grind)⟩, fun ρ => ?_⟩) hm'
  rw [hw1_n, cpop_w1]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  obtain rfl : k = 0 := by c0_grind
  rw [sliceVal_getLsbD (by c0_grind), sliceVal_getLsbD (by c0_grind),
    Nat.add_zero, Nat.add_zero, hget_a]

/-! ## Init Loops Invariants & Step Lemmas -/

public abbrev cpopInitOuterInv (h : BitVec 64) (a_off w buf0 : BitVec 32)
    (hdr : BVHdrState) (g : Aig) (aw : List (BitVec 64)) (ht lp0 : List (BitVec 32))
    (R : Mem 64 → Prop) (st : Nat × List (BitVec 32)) (ml : Mem 64) : Prop :=
  st.1 ≤ w.toNat ∧ st.2.length = lp0.length ∧
    (∀ p, p < buf0.toNat ∨ buf0.toNat + st.1 * w.toNat ≤ p → st.2.getD p 0#32 = lp0.getD p 0#32) ∧
    SliceLitsWf hdr st.2 buf0.toNat (st.1 * w.toNat) ∧
    (∀ j, j < st.1 → ∀ ρ, sliceVal g ρ st.2 (buf0.toNat + j * w.toNat) w.toNat =
      BitVec.ofNat w.toNat ((sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD j).toNat) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) ml

public abbrev cpopInitInnerInv (h : BitVec 64) (w buf0 : BitVec 32) (i : Nat)
    (hdr : BVHdrState) (aw : List (BitVec 64)) (ht lpPrev lpInit : List (BitVec 32))
    (R : Mem 64 → Prop) (st : Nat × List (BitVec 32)) (ml : Mem 64) : Prop :=
  1 ≤ st.1 ∧ st.1 ≤ w.toNat ∧ st.2.length = lpPrev.length ∧
    (∀ p, p < buf0.toNat + i * w.toNat ∨ buf0.toNat + i * w.toNat + st.1 ≤ p →
      st.2.getD p 0#32 = lpPrev.getD p 0#32) ∧
    (∀ j, 0 < j → j < st.1 → st.2.getD (buf0.toNat + i * w.toNat + j) 0#32 = 0#32) ∧
    st.2.getD (buf0.toNat + i * w.toNat) 0#32 = lpInit.getD (buf0.toNat + i * w.toNat) 0#32 ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) ml

public theorem cpop_init_outer_bounds {a_off w buf0 : BitVec 32} {i : Nat}
    {hdr3 : BVHdrState} {lp lpk : List (BitVec 32)}
    (hi_lt : i < w.toNat) (hw2_32 : w.toNat * w.toNat < 2 ^ 32)
    (haw_ok : a_off.toNat + w.toNat ≤ buf0.toNat)
    (hbuf : buf0.toNat + w.toNat * w.toNat ≤ hdr3.lits_len.toNat)
    (_ : hdr3.lits_len.toNat < 2 ^ 32)
    (hcap_lp : hdr3.lits_len.toNat ≤ lpk.length)
    (hk_pres : ∀ p, p < buf0.toNat ∨ buf0.toNat + i * w.toNat ≤ p →
      lpk.getD p 0#32 = lp.getD p 0#32) :
    (a_off + BitVec.ofNat 32 i).toNat = a_off.toNat + i ∧
      (buf0 + BitVec.ofNat 32 i * w).toNat = buf0.toNat + i * w.toNat ∧
      (a_off + BitVec.ofNat 32 i).toNat < lpk.length ∧
      (buf0 + BitVec.ofNat 32 i * w).toNat < lpk.length ∧
      ∀ (hlt : (a_off + BitVec.ofNat 32 i).toNat < lpk.length),
        lpk[(a_off + BitVec.ofNat 32 i).toNat]'hlt = lp.getD (a_off.toNat + i) 0#32 := by
  have hiw_lt : i * w.toNat + w.toNat ≤ w.toNat * w.toNat := by
    have hm := Nat.mul_le_mul_right w.toNat (show i + 1 ≤ w.toNat by c0_grind)
    rwa [Nat.add_mul, Nat.one_mul] at hm
  have hs := bv32_add_ofNat_toNat a_off (j := i) (by c0_grind)
  have hd : (buf0 + BitVec.ofNat 32 i * w).toNat = buf0.toNat + i * w.toNat := by
    rw [BitVec.toNat_add, cpop_row_mul_toNat hw2_32 hi_lt, Nat.mod_eq_of_lt (by c0_grind)]
  refine ⟨hs, hd, by c0_grind, by c0_grind, fun hlt => ?_⟩
  rw [getElem_eq_getD lpk 0#32 hlt, hs]
  exact hk_pres _ (Or.inl (by c0_grind))

public theorem cpop_init_inner_step {h : BitVec 64} {w buf0 : BitVec 32} {i k : Nat}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lpPrev lpInit lpj : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hk1 : 1 ≤ k) (hk_lt : k < w.toNat) (hdst_lt : buf0.toNat + i * w.toNat + k < lpj.length)
    (hj_len : lpj.length = lpPrev.length)
    (hj_pres : ∀ p, p < buf0.toNat + i * w.toNat ∨ buf0.toNat + i * w.toNat + k ≤ p →
      lpj.getD p 0#32 = lpPrev.getD p 0#32)
    (hj_zero : ∀ j, 0 < j → j < k → lpj.getD (buf0.toNat + i * w.toNat + j) 0#32 = 0#32)
    (hj_bit0 : lpj.getD (buf0.toNat + i * w.toNat) 0#32 =
      lpInit.getD (buf0.toNat + i * w.toNat) 0#32)
    (hm' : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr (lpj.set (buf0.toNat + i * w.toNat + k) 0#32) ⋆ R) m') :
    cpopInitInnerInv h w buf0 i hdr aw ht lpPrev lpInit R
      (k + 1, lpj.set (buf0.toNat + i * w.toNat + k) 0#32) m' := by
  refine ⟨by c0_grind, by c0_grind, by simp [hj_len], ?_, ?_, ?_, hm'⟩
  · intro p hp; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
    exact hj_pres p (hp.elim Or.inl fun h => Or.inr (by c0_grind))
  · intro j hj0 hjlt
    by_cases hjk : j = k
    · subst hjk; exact getD_set_self lpj 0#32 _ hdst_lt
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hj_zero j hj0 (by c0_grind)
  · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hj_bit0

public theorem cpop_init_outer_step {h : BitVec 64} {a_off w buf0 : BitVec 32} {i : Nat}
    {hdr : BVHdrState} {g : Aig} {aw : List (BitVec 64)} {ht lp0 lp lp' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hpos_aig : 0 < hdr.aig_len.toNat) (hlt : i < w.toNat)
    (hbuf : buf0.toNat + w.toNat * w.toNat ≤ hdr.lits_len.toNat)
    (hlencap : hdr.lits_len.toNat ≤ hdr.lits_cap.toNat)
    (hcaplen : hdr.lits_cap.toNat ≤ lp0.length)
    (hwf_a : SliceLitsWf hdr lp0 a_off.toNat w.toNat)
    (hlen : lp.length = lp0.length)
    (hpres : ∀ p, p < buf0.toNat ∨ buf0.toNat + i * w.toNat ≤ p → lp.getD p 0#32 = lp0.getD p 0#32)
    (hwf_cur : SliceLitsWf hdr lp buf0.toNat (i * w.toNat))
    (hval_cur : ∀ j, j < i → ∀ ρ, sliceVal g ρ lp (buf0.toNat + j * w.toNat) w.toNat =
      BitVec.ofNat w.toNat ((sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD j).toNat)
    (hinner : cpopInitInnerInv h w buf0 i hdr aw ht lp
      (lp.set (buf0.toNat + i * w.toNat) (lp0.getD (a_off.toNat + i) 0#32)) R (w.toNat, lp') m') :
    cpopInitOuterInv h a_off w buf0 hdr g aw ht lp0 R (i + 1, lp') m' := by
  dsimp only [cpopInitInnerInv, cpopInitOuterInv] at hinner ⊢
  rcases hinner with ⟨_, _, hlen', hpres', hzero, hbit0, hm'⟩
  have hiw_lt : i * w.toNat + w.toNat ≤ w.toNat * w.toNat := by
    have hm := Nat.mul_le_mul_right w.toNat (show i + 1 ≤ w.toNat by c0_grind)
    rwa [Nat.add_mul, Nat.one_mul] at hm
  have hbit0' : lp'.getD (buf0.toNat + i * w.toNat) 0#32 = lp0.getD (a_off.toNat + i) 0#32 := by
    rw [hbit0, getD_set_self lp 0#32 _ (by c0_grind)]
  have hpres0' : ∀ p, p < buf0.toNat ∨ buf0.toNat + (i + 1) * w.toNat ≤ p →
      lp'.getD p 0#32 = lp0.getD p 0#32 := fun p hp => by
    rw [hpres' p (by
      rcases hp with hp | hp
      · exact Or.inl (by c0_grind)
      · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by c0_grind))]
    exact hpres p (by
      rcases hp with hp | hp
      · exact Or.inl hp
      · rw [Nat.add_mul, Nat.one_mul] at hp; exact Or.inr (by c0_grind))
  have hwf' : SliceLitsWf hdr lp' buf0.toNat ((i + 1) * w.toNat) := by
    rw [Nat.add_mul, Nat.one_mul]
    refine ⟨by c0_grind, fun j hj => ?_⟩
    by_cases hji : j < i * w.toNat
    · rw [hpres' (buf0.toNat + j) (Or.inl (by c0_grind))]
      exact hwf_cur.2 j hji
    · rcases Nat.eq_or_lt_of_le (show i * w.toNat ≤ j by c0_grind) with heq | hgt
      · rw [← heq, hbit0']; exact hwf_a.2 i hlt
      · rw [show buf0.toNat + j = buf0.toNat + i * w.toNat + (j - i * w.toNat) from by c0_grind,
          hzero _ (by c0_grind) (by c0_grind)]
        simpa using hpos_aig
  refine ⟨by c0_grind, hlen'.trans hlen, hpres0', hwf', ?_, hm'⟩
  intro j hj ρ
  by_cases hji : j = i
  · subst j
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [sliceVal_getLsbD hb, BitVec.getLsbD_ofNat]
    by_cases hb0 : b = 0
    · subst b; rw [Nat.add_zero, hbit0', ← sliceVal_getLsbD hlt]
      cases (sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD i <;> simp [show 0 < w.toNat by c0_grind]
    · rw [hzero b (Nat.pos_of_ne_zero hb0) hb, evalLit_zero]
      have hdiv : ((sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD i).toNat / 2 ^ b = 0 := by
        apply Nat.div_eq_of_lt
        have := Nat.one_lt_two_pow (show b ≠ 0 from hb0)
        cases (sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD i <;>
          simp only [Bool.toNat_true, Bool.toNat_false] <;> c0_grind
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · have hjlt : j < i := by c0_grind
    refine (sliceVal_eq_of_agree fun p _ _ => ?_).trans (hval_cur j hjlt ρ)
    have hm := Nat.mul_le_mul_right w.toNat (show j + 1 ≤ i by c0_grind)
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact hpres' p (Or.inl (by c0_grind))

public theorem cpop_init_sum_eq {g : Aig} {a_off w buf0 : BitVec 32}
    {lp0 lp : List (BitVec 32)}
    (hval_cur : ∀ j, j < w.toNat → ∀ ρ, sliceVal g ρ lp (buf0.toNat + j * w.toNat) w.toNat =
      BitVec.ofNat w.toNat ((sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD j).toNat)
    (ρ : Nat → Bool) :
    sliceSum g ρ lp buf0.toNat w.toNat w.toNat =
      (sliceVal g ρ lp0 a_off.toNat w.toNat).cpop := by
  dsimp only [sliceSum]
  have hfold := sliceSum_cpop_init_aux (sliceVal g ρ lp0 a_off.toNat w.toNat) w.toNat
  have hcongr : ∀ (l : List Nat),
      (∀ k ∈ l, sliceVal g ρ lp (buf0.toNat + k * w.toNat) w.toNat =
        BitVec.ofNat w.toNat ((sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD k).toNat) →
      ∀ acc,
        List.foldl (fun a k => a + sliceVal g ρ lp (buf0.toNat + k * w.toNat) w.toNat) acc l =
        List.foldl (fun a k => a +
          BitVec.ofNat w.toNat ((sliceVal g ρ lp0 a_off.toNat w.toNat).getLsbD k).toNat) acc l := by
    intro l hl acc
    induction l generalizing acc with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.foldl_cons, hl k (by simp)]
      exact ih (fun x hx => hl x (by simp [hx])) _
  rw [hcongr _ (fun k hk => hval_cur k (List.mem_range.mp hk) ρ) _, hfold]
  rfl

/-! ## Halving & Copy-Out Invariants & Step Lemmas -/

public abbrev cpopHalveInv (h : BitVec 64) (w buf0 buf1 : BitVec 32)
    (hdr0 hdrInit : BVHdrState) (gInit : Aig) (lpInit lpOrig : List (BitVec 32))
    (R : Mem 64 → Prop)
    (st : BitVec 32 × BitVec 32 × Nat × BVHdrState × Aig × List (BitVec 64) ×
      List (BitVec 32) × List (BitVec 32))
    (ml : Mem 64) : Prop :=
  let (curIn, curOut, curLen, hdr, g, aw, ht, lp) := st
  1 ≤ curLen ∧ curLen ≤ w.toNat ∧
    hdrInit.AigFrame hdr ∧ gInit ≤ g ∧
    g.nodes.size + 9 * (curLen - 1) * w.toNat ≤ gInit.nodes.size + 9 * (w.toNat - 1) * w.toNat ∧
    AigInv hdr g aw ht ∧ lp.length = lpOrig.length ∧ hdr.oom = 0#32 ∧
    (∀ p, p < hdr0.lits_len.toNat → lp.getD p 0#32 = lpOrig.getD p 0#32) ∧
    ((curIn = buf0 ∧ curOut = buf1) ∨
      (curIn = buf1 ∧ curOut = buf0 ∧ curLen ≤ (w.toNat + 1) / 2)) ∧
    SliceLitsWf hdr lp curIn.toNat (curLen * w.toNat) ∧
    (∀ ρ, sliceSum g ρ lp curIn.toNat curLen w.toNat =
      sliceSum gInit ρ lpInit buf0.toNat w.toNat w.toNat) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr lp ⋆ R) ml

public theorem cpop_halve_bounds {w buf0 buf1 curIn curOut : BitVec 32} {curLen : Nat}
    {hdrInit hdr : BVHdrState}
    (hlew : curLen ≤ w.toNat)
    (hw2_32 : w.toNat * w.toNat < 2 ^ 32)
    (hwh_32 : (w.toNat + 1) / 2 * w.toNat < 2 ^ 32)
    (hbuf0_w : buf0.toNat + w.toNat * w.toNat ≤ buf1.toNat)
    (hbuf1_w : buf1.toNat + (w.toNat + 1) / 2 * w.toNat ≤ hdrInit.lits_len.toNat)
    (hf : hdrInit.AigFrame hdr)
    (hbufs : (curIn = buf0 ∧ curOut = buf1) ∨
      (curIn = buf1 ∧ curOut = buf0 ∧ curLen ≤ (w.toNat + 1) / 2)) :
    curLen * w.toNat < 2 ^ 32 ∧
      (curLen + 1) / 2 * w.toNat < 2 ^ 32 ∧
      curIn.toNat + curLen * w.toNat ≤ hdr.lits_len.toNat ∧
      curOut.toNat + (curLen + 1) / 2 * w.toNat ≤ hdr.lits_len.toNat ∧
      DisjointSlice curOut.toNat ((curLen + 1) / 2 * w.toNat) curIn.toNat (curLen * w.toNat) := by
  have hm1 : curLen * w.toNat ≤ w.toNat * w.toNat := Nat.mul_le_mul_right _ hlew
  have hm2 : (curLen + 1) / 2 * w.toNat ≤ (w.toNat + 1) / 2 * w.toNat :=
    Nat.mul_le_mul_right _ (by c0_grind)
  have hm3 : (curLen + 1) / 2 * w.toNat ≤ w.toNat * w.toNat :=
    Nat.mul_le_mul_right _ (by c0_grind)
  refine ⟨by c0_grind, by c0_grind, ?_, ?_, ?_⟩
  · rw [hf.lits_len]
    rcases hbufs with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hhl⟩
    · c0_grind
    · have := Nat.mul_le_mul_right w.toNat hhl; c0_grind
  · rw [hf.lits_len]
    rcases hbufs with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;> c0_grind
  · unfold DisjointSlice
    rcases hbufs with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
    · exact Or.inr (by c0_grind)
    · exact Or.inl (by c0_grind)

private theorem cpop_gates_budget (curLen w : Nat) (hge1 : 1 ≤ curLen) :
    (curLen / 2) * (9 * w) + 9 * ((curLen + 1) / 2 - 1) * w = 9 * (curLen - 1) * w := by
  have hid := cpop_gates_halving curLen hge1
  rw [← Nat.mul_assoc (curLen / 2) 9 w, Nat.mul_comm (curLen / 2) 9,
    Nat.mul_assoc 9 (curLen / 2) w, Nat.mul_assoc 9 ((curLen + 1) / 2 - 1) w,
    Nat.mul_assoc 9 (curLen - 1) w, ← Nat.mul_add, ← Nat.add_mul, hid]

public theorem cpop_halve_ok_step {h : BitVec 64} {w buf0 buf1 curIn curOut : BitVec 32}
    {curLen : Nat} {hdr hdr3 hdrH hdr' : BVHdrState} {g gH g' : Aig}
    {aw' : List (BitVec 64)} {ht' lpk lp lpH lp' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hgt1 : 1 < curLen) (hlew : curLen ≤ w.toNat)
    (hout_le : hdr.lits_len.toNat ≤ curOut.toNat)
    (hfH : hdr3.AigFrame hdrH) (hf' : hdrH.AigFrame hdr')
    (hgH : g ≤ gH) (hg' : gH ≤ g')
    (hszH : gH.nodes.size + 9 * (curLen - 1) * w.toNat ≤ g.nodes.size + 9 * (w.toNat - 1) * w.toNat)
    (hsz' : g'.nodes.size ≤ gH.nodes.size + (curLen / 2) * (9 * w.toNat))
    (hinv' : AigInv hdr' g' aw' ht')
    (hlenH : lpH.length = lp.length) (hlen' : lp'.length = lpH.length)
    (ho' : hdr'.oom = 0#32)
    (hpresH : ∀ p, p < hdr.lits_len.toNat → lpH.getD p 0#32 = lp.getD p 0#32)
    (hpres' : ∀ p, p < curOut.toNat ∨ curOut.toNat + (curLen + 1) / 2 * w.toNat ≤ p →
      lp'.getD p 0#32 = lpH.getD p 0#32)
    (hbufs : (curIn = buf0 ∧ curOut = buf1) ∨
      (curIn = buf1 ∧ curOut = buf0 ∧ curLen ≤ (w.toNat + 1) / 2))
    (hwf_n : SliceLitsWf hdr' lp' curOut.toNat ((curLen + 1) / 2 * w.toNat))
    (hval_n : ∀ ρ, sliceSum g' ρ lp' curOut.toNat ((curLen + 1) / 2) w.toNat =
      sliceSum gH ρ lpH curIn.toNat curLen w.toNat)
    (hsumH : ∀ ρ, sliceSum gH ρ lpH curIn.toNat curLen w.toNat =
      sliceSum g ρ lpk buf0.toNat w.toNat w.toNat)
    (hm' : (bvHdrMem h hdr' ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m') :
    cpopHalveInv h w buf0 buf1 hdr hdr3 g lpk lp R
      (curOut, curIn, (curLen + 1) / 2, hdr', g', aw', ht', lp') m' := by
  have hbud := cpop_gates_budget curLen w.toNat (by c0_grind)
  refine ⟨by c0_grind, by c0_grind, hfH.trans hf', Aig.extends_trans hgH hg', by c0_grind, hinv',
    hlen'.trans hlenH, ho',
    fun p hp => (hpres' p (Or.inl (by c0_grind))).trans (hpresH p hp),
    by rcases hbufs with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
       · exact Or.inr ⟨rfl, rfl, by c0_grind⟩
       · exact Or.inl ⟨rfl, rfl⟩,
    hwf_n, fun ρ => by rw [hval_n ρ, hsumH ρ], hm'⟩

public theorem cpop_halve_oom_post {h : Val i64} {a_off w curIn curOut : BitVec 32} {curLen : Nat}
    {Q : Post [i32]} {hdr hdr3 hdrH hdr' : BVHdrState} {g gH g' : Aig}
    {aw' : List (BitVec 64)} {ht' lp lpH lp' : List (BitVec 32)} {R : Mem 64 → Prop} {m'' : Mem 64}
    (hge1 : 1 ≤ curLen) (hout_le : hdr.lits_len.toNat ≤ curOut.toNat)
    (hoH : hdrH.oom = 0#32) (hoom' : hdr'.oom ≠ 0#32)
    (hl3_cap : hdr3.lits_len.toNat ≤ hdr3.lits_cap.toNat)
    (hptr : 0 < w.toNat → hdr.lits_ptr ≠ 0#64)
    (hin32 : curLen * w.toNat < 2 ^ 32) (hout32 : (curLen + 1) / 2 * w.toNat < 2 ^ 32)
    (hin_hdr : curIn.toNat + curLen * w.toNat ≤ hdrH.lits_len.toNat)
    (hout_hdr : curOut.toNat + (curLen + 1) / 2 * w.toNat ≤ hdrH.lits_len.toNat)
    (hf03 : hdr.DcBlastFrame hdr3) (hfH : hdr3.AigFrame hdrH) (hf' : hdrH.AigFrame hdr')
    (hgH : g ≤ gH) (hg' : gH ≤ g')
    (hszH : gH.nodes.size + 9 * (curLen - 1) * w.toNat ≤ g.nodes.size + 9 * (w.toNat - 1) * w.toNat)
    (hsz' : g'.nodes.size ≤ gH.nodes.size + (curLen / 2) * (9 * w.toNat))
    (hinv' : AigInv hdr' g' aw' ht')
    (hlenH : lpH.length = lp.length) (hlen' : lp'.length = lpH.length)
    (hpresH : ∀ p, p < hdr.lits_len.toNat → lpH.getD p 0#32 = lp.getD p 0#32)
    (hpres' : ∀ p, p < curOut.toNat ∨ curOut.toNat + (curLen + 1) / 2 * w.toNat ≤ p →
      lp'.getD p 0#32 = lpH.getD p 0#32)
    (hbound' : hdrH.oom = 0#32 → hdrH.lits_len.toNat ≤ hdrH.lits_cap.toNat →
      curLen * w.toNat < 2 ^ 32 → (curLen + 1) / 2 * w.toNat < 2 ^ 32 →
      (0 < curLen * w.toNat → hdrH.lits_ptr ≠ 0#64) →
      (0 < (curLen + 1) / 2 * w.toNat → hdrH.lits_ptr ≠ 0#64) →
      curIn.toNat + curLen * w.toNat ≤ hdrH.lits_len.toNat →
      curOut.toNat + (curLen + 1) / 2 * w.toNat ≤ hdrH.lits_len.toNat →
      gH.A + 1 + gH.nodes.size + (curLen / 2) * (9 * w.toNat) ≤ hdrH.aig_cap.toNat →
      gH.nodes.size + (curLen / 2) * (9 * w.toNat) ≤ bvMaxGates → hdr'.oom = 0#32)
    (hm'' : (bvHdrMem h { hdr' with lits_len := hdr.lits_len } ⋆ array64 hdr'.aig_ptr aw' ⋆
      array (t := i32) hdr'.ht_ptr ht' ⋆ array (t := i32) hdr'.lits_ptr lp' ⋆ R) m'')
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    Q (0xFFFFFFFF#32, ⟨⟩) m'' := by
  have hbud := cpop_gates_budget curLen w.toNat hge1
  have := mul_w_sub_one_le w.toNat
  refine cpop_oom_post ((hf03.trans (hfH.trans hf').mono).with_lits_len hdr.lits_len)
    (Aig.extends_trans hgH hg') (by c0_grind)
    (aigInv_with_lits_len_oom hinv' hdr.lits_len hdr'.oom) (hlen'.trans hlenH)
    (fun p hp => (hpres' p (Or.inl (by c0_grind))).trans (hpresH p hp))
    hoom' (Nat.le_refl _) (fun _ _ => rfl) ?_ hm'' hpost
  intro _ _ _ _ _ _ _ haig hgm
  have hA : g.A = gH.A := hgH.1
  exact hoom' (hbound' hoH (by rw [hfH.lits_cap, hfH.lits_len]; exact hl3_cap) hin32 hout32
    (fun hp => by rw [hfH.lits_ptr, hf03.lits_ptr]; exact hptr (Nat.pos_of_mul_pos_left hp))
    (fun hp => by rw [hfH.lits_ptr, hf03.lits_ptr]; exact hptr (Nat.pos_of_mul_pos_left hp))
    hin_hdr hout_hdr (by rw [hfH.aig_cap, hf03.aig_cap, ← hA]; c0_grind) (by c0_grind))

public abbrev cpopCopyOutInv (h : BitVec 64) (out_off w curIn : BitVec 32)
    (hdr : BVHdrState) (aw : List (BitVec 64)) (ht lpH : List (BitVec 32))
    (R : Mem 64 → Prop) (st : Nat × List (BitVec 32)) (mc : Mem 64) : Prop :=
  st.1 ≤ w.toNat ∧ st.2.length = lpH.length ∧
    (∀ p, p < out_off.toNat ∨ out_off.toNat + st.1 ≤ p → st.2.getD p 0#32 = lpH.getD p 0#32) ∧
    (∀ j, j < st.1 → st.2.getD (out_off.toNat + j) 0#32 = lpH.getD (curIn.toNat + j) 0#32) ∧
    (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆
      array (t := i32) hdr.ht_ptr ht ⋆ array (t := i32) hdr.lits_ptr st.2 ⋆ R) mc

public theorem cpop_copy_out_bounds {out_off w curIn : BitVec 32} {idx : Nat}
    {hdrH : BVHdrState} {lpH lpc : List (BitVec 32)}
    (hidx_lt : idx < w.toNat)
    (hout_w : out_off.toNat + w.toNat ≤ hdrH.lits_len.toNat)
    (hcur_w : curIn.toNat + 1 * w.toNat ≤ hdrH.lits_len.toNat)
    (hcapH : hdrH.lits_len.toNat ≤ lpc.length)
    (hdisj : DisjointSlice out_off.toNat w.toNat curIn.toNat w.toNat)
    (hc_pres : ∀ p, p < out_off.toNat ∨ out_off.toNat + idx ≤ p →
      lpc.getD p 0#32 = lpH.getD p 0#32) :
    (curIn + BitVec.ofNat 32 idx).toNat = curIn.toNat + idx ∧
      (out_off + BitVec.ofNat 32 idx).toNat = out_off.toNat + idx ∧
      (curIn + BitVec.ofNat 32 idx).toNat < lpc.length ∧
      (out_off + BitVec.ofNat 32 idx).toNat < lpc.length ∧
      ∀ (hlt : (curIn + BitVec.ofNat 32 idx).toNat < lpc.length),
        lpc[(curIn + BitVec.ofNat 32 idx).toNat]'hlt = lpH.getD (curIn.toNat + idx) 0#32 := by
  have := hdrH.lits_len.isLt
  have hs := bv32_add_ofNat_toNat curIn (j := idx) (by c0_grind)
  have hd := bv32_add_ofNat_toNat out_off (j := idx) (by c0_grind)
  refine ⟨hs, hd, by c0_grind, by c0_grind, fun hlt => ?_⟩
  rw [getElem_eq_getD lpc 0#32 hlt, hs]
  apply hc_pres; unfold DisjointSlice at hdisj; c0_grind

public theorem cpop_copy_out_step {h : BitVec 64} {out_off w curIn : BitVec 32} {idx : Nat}
    {hdr : BVHdrState} {aw : List (BitVec 64)} {ht lpH lpc : List (BitVec 32)}
    {R : Mem 64 → Prop} {mc' : Mem 64}
    (hidx_lt : idx < w.toNat) (hdi_lt : out_off.toNat + idx < lpc.length)
    (hc_len : lpc.length = lpH.length)
    (hc_pres : ∀ p, p < out_off.toNat ∨ out_off.toNat + idx ≤ p →
      lpc.getD p 0#32 = lpH.getD p 0#32)
    (hc_cp : ∀ j, j < idx → lpc.getD (out_off.toNat + j) 0#32 = lpH.getD (curIn.toNat + j) 0#32)
    (hm' : (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aw ⋆ array (t := i32) hdr.ht_ptr ht ⋆
      array (t := i32) hdr.lits_ptr
        (lpc.set (out_off.toNat + idx) (lpH.getD (curIn.toNat + idx) 0#32)) ⋆ R) mc') :
    cpopCopyOutInv h out_off w curIn hdr aw ht lpH R
      (idx + 1, lpc.set (out_off.toNat + idx) (lpH.getD (curIn.toNat + idx) 0#32)) mc' := by
  refine ⟨by c0_grind, by simp [hc_len], ?_, ?_, hm'⟩
  · intro p hp; rw [getD_set_ne _ _ _ _ _ (by c0_grind)]
    exact hc_pres p (hp.elim Or.inl fun h => Or.inr (by c0_grind))
  · intro j hj
    by_cases hji : j = idx
    · subst hji; exact getD_set_self lpc 0#32 _ hdi_lt
    · rw [getD_set_ne _ _ _ _ _ (by c0_grind)]; exact hc_cp j (by c0_grind)

public theorem cpop_done_post {h : Val i64} {a_off w buf0 curIn : BitVec 32} {Q : Post [i32]}
    {hdr hdr3 hdrH : BVHdrState} {g gH : Aig} {awH : List (BitVec 64)}
    {htH lp lpk lpH lpc : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64}
    (ho : hdr.oom = 0#32) (hoH : hdrH.oom = 0#32)
    (hl1_nat : (hdr.lits_len + w).toNat = hdr.lits_len.toNat + w.toNat)
    (hl1_cap : (hdr.lits_len + w).toNat ≤ hdr.lits_cap.toNat)
    (hf03 : hdr.DcBlastFrame hdr3) (hfH : hdr3.AigFrame hdrH) (hgH : g ≤ gH)
    (hszH : gH.nodes.size ≤ g.nodes.size + 9 * (w.toNat - 1) * w.toNat)
    (hinvH : AigInv hdrH gH awH htH)
    (hlenH : lpH.length = lp.length) (hc_len : lpc.length = lpH.length)
    (hpresH : ∀ p, p < hdr.lits_len.toNat → lpH.getD p 0#32 = lp.getD p 0#32)
    (hc_pres : ∀ p, p < hdr.lits_len.toNat ∨ hdr.lits_len.toNat + w.toNat ≤ p →
      lpc.getD p 0#32 = lpH.getD p 0#32)
    (hc_cp : ∀ j, j < w.toNat →
      lpc.getD (hdr.lits_len.toNat + j) 0#32 = lpH.getD (curIn.toNat + j) 0#32)
    (hwfH : SliceLitsWf hdrH lpH curIn.toNat (1 * w.toNat))
    (hsumH : ∀ ρ, sliceSum gH ρ lpH curIn.toNat 1 w.toNat =
      sliceSum g ρ lpk buf0.toNat w.toNat w.toNat)
    (hsumInit : ∀ ρ, sliceSum g ρ lpk buf0.toNat w.toNat w.toNat =
      (sliceVal g ρ lp a_off.toNat w.toNat).cpop)
    (hmF : (bvHdrMem h { hdrH with lits_len := hdr.lits_len + w } ⋆ array64 hdrH.aig_ptr awH ⋆
      array (t := i32) hdrH.ht_ptr htH ⋆ array (t := i32) hdrH.lits_ptr lpc ⋆ R) mF)
    (hpost : CpopPostFn h a_off w hdr g lp R Q) :
    Q (hdr.lits_len, ⟨⟩) mF := by
  have := mul_w_sub_one_le w.toNat
  refine hpost hdr.lits_len { hdrH with lits_len := hdr.lits_len + w } gH awH htH lpc mF
    ((hf03.trans hfH.mono).with_lits_len (hdr.lits_len + w)) hgH (by c0_grind) { hinvH with }
    (hc_len.trans hlenH) (fun p hp => (hc_pres p (Or.inl hp)).trans (hpresH p hp))
    (fun hne => absurd ho hne) (fun _ _ _ _ _ _ _ _ _ => hoH) (fun hne => absurd hoH hne)
    (fun _ => ⟨rfl, rfl,
      by dsimp only; rw [hfH.lits_cap, hf03.lits_cap]; exact hl1_cap,
      ⟨by dsimp only; c0_grind, fun j hj => by rw [hc_cp j hj]; exact hwfH.2 j (by c0_grind)⟩,
      fun ρ => ?_⟩) hmF
  rw [← hsumInit ρ, ← hsumH ρ, sliceSum_one]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [sliceVal_getLsbD hb, sliceVal_getLsbD hb, hc_cp b hb]

end LeanQbe.T.Examples.Bitblast.Proofs.OpsDivCpop
