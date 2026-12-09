/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_check_output_sat
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fold_miter_xor
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `cec_check_output_sat` (`Cec.Proofs.ConeSat.cec_check_output_sat`)

Proves `cec_check_output_sat_wp` (`Γ`-parametric `Func.wp` soundness for `cec_check_output_sat`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure Layout & Equivalence Helpers -/

private theorem cos_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem layout_dimacs_lt {s : CecCtxState} {b : CecBufs} (hlay : CecLayoutInv s b) :
    s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 := by
  have hcb : cecCtxBytesNat = 240 := rfl
  have h5 := hlay.2.2.2.2.2
  have h_orig := h5.1
  have h_new := h5.2.1
  have h_sub := h5.2.2.1
  have h_ht := h5.2.2.2.1
  have h_out := h5.2.2.2.2.1
  have h_n2l := h5.2.2.2.2.2.1
  have h_l2n := h5.2.2.2.2.2.2.1
  have h_cone := h5.2.2.2.2.2.2.2.1
  have h_lits := h5.2.2.2.2.2.2.2.2.1
  have h_dim := h5.2.2.2.2.2.2.2.2.2.1
  have h_subw_nat := h5.2.2.2.2.2.2.2.2.2.2.2.1
  have h_subw_lt := h5.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h12 : ∀ n : Nat, 4 * n + (4 * n + 4 * n) = 12 * n := fun _ => by omega
  let D := 240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
    b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat + 16
  have h_dim_eq : s.dimacs_buf = s.work_base + BitVec.ofNat 64 D := by
    have hp1 : s.new_aig = s.work_base + BitVec.ofNat 64 (240 + 8 * s.orig_len.toNat) := by
      rw [h_new, h_orig, hcb, ptr_add_ofNat_assoc]
    have hp2 : s.subst = s.work_base +
        BitVec.ofNat 64 (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat) := by
      rw [h_sub, hp1, ptr_add_ofNat_assoc, Nat.add_assoc]
    have hp4 : s.ht = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length) := by
      rw [h_ht, hp2, ptr_add_ofNat_assoc, ← Nat.add_assoc]
    have hp5 : s.out_pairs = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat) := by
      rw [h_out, hp4, ptr_add_ofNat_assoc]
    have hp6 : s.node_to_local = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat) := by
      rw [h_n2l, hp5, ptr_add_ofNat_assoc]
    have hp9 : s.lits_buf = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 12 * s.new_cap.toNat) := by
      rw [h_lits, h_cone, h_l2n, hp6, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc,
        ptr_add_ofNat_assoc, h12]
    rw [h_dim, hp9, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_ofNat_assoc]
  have hsum_eq : s.work_base.toNat + D + s.dimacs_cap.toNat = s.sub_work.toNat := by
    rw [h_subw_nat, hcb]
    dsimp only [D]
    simp only [Nat.add_assoc]
  have hsum_lt : s.work_base.toNat + D + s.dimacs_cap.toNat < 2 ^ 64 :=
    hsum_eq ▸ Nat.lt_trans h_subw_lt s.work_end.isLt
  have hwbD_lt : s.work_base.toNat + D < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsum_lt
  have hD_lt : D < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hwbD_lt
  rw [h_dim_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hD_lt, Nat.mod_eq_of_lt hwbD_lt]
  exact hsum_lt

private theorem evalLit_zero (g : Aig) (ρ : Nat → Bool) :
    g.evalLit ρ (UInt32.ofBitVec 0#32) = false := by
  have hz : UInt32.ofBitVec 0#32 = (0 : UInt32) := rfl
  rw [hz, Aig.evalLit, show ((0 : UInt32) >>> 1).toNat = 0 from rfl,
    show (((0 : UInt32) &&& 1) != 0) = false from rfl, Aig.evalNode_zero]
  rfl

private theorem substOk_ngExtends {orig ng ng1 : Aig} {sub : Array UInt32} {cur : Nat}
    (haig1 : ng1.Wf) (hng : NgExtends ng ng1) (hsok : SubstOk orig ng sub cur) :
    SubstOk orig ng1 sub cur :=
  ⟨hsok.orig_wf, haig1, hng.1.trans hsok.atoms_eq, hsok.cur_ge, hsok.cur_le, hsok.subst_sz,
    fun n hn => Nat.lt_of_lt_of_le (hsok.subst_bd n hn) (by rw [hng.1]; have := hng.2.1; omega),
    fun n hn ρ => by
      rw [hng.2.2 _ (hsok.subst_bd n hn) ρ, hsok.subst_ok n hn ρ]⟩

private theorem substInv_mono_newLen {s s1 : CecCtxState} {sub : List (BitVec 32)}
    (hinv : SubstInv s sub)
    (hs1 : s1 = { s with new_len := s1.new_len })
    (hle : s.new_len.toNat ≤ s1.new_len.toNat) :
    SubstInv s1 sub := by
  rcases hinv with ⟨hlen, hge, hle_cur, h0, hpis, hbd⟩
  have hnpi : s1.n_pi = s.n_pi := by rw [hs1]
  have hcur : s1.cur = s.cur := by rw [hs1]
  have horig : s1.orig_len = s.orig_len := by rw [hs1]
  refine ⟨by rw [horig]; exact hlen, by rw [hnpi, hcur]; exact hge,
    by rw [hcur, horig]; exact hle_cur, h0, fun i hi1 hi2 => hpis i hi1 (by rwa [← hnpi]),
    fun i hi => by
      obtain ⟨v, hv, hvb⟩ := hbd i (by rwa [← hcur])
      exact ⟨v, hv, Nat.lt_of_lt_of_le hvb hle⟩⟩

private theorem cecModelInv_after_fold {s s1 : CecCtxState} {b : CecBufs}
    {newW1 : List (BitVec 64)} {ht1 : List (BitVec 32)} {orig ng ng1 : Aig}
    {outs : List (UInt32 × UInt32)}
    (hmod : CecModelInv s b orig ng outs)
    (haig1 : NewAigInv s1 newW1 ng1) (hht1 : HtInv s1 newW1 ht1) (hng : NgExtends ng ng1)
    (hs1 : s1 = { s with new_len := s1.new_len }) :
    CecModelInv s1 { b with newW := newW1, ht := ht1 } orig ng1 outs := by
  rcases hmod with ⟨hlay, horig, haig, _, hsub, hout, hclr⟩
  have hnew_le : s.new_len.toNat ≤ s1.new_len.toNat := by
    have := haig.2.2.1; have := haig1.2.2.1; have := hng.1; have := hng.2.1; omega
  have hlay1 : CecLayoutInv s1 { b with newW := newW1, ht := ht1 } := by
    have hL := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hnw1 : newW1.length = s.new_cap.toNat := by
      have h := haig1.2.2.2.2.2.1; rw [hs1] at h; exact h
    have hht1L : ht1.length = s.ht_cap.toNat := by
      have h := hht1.1; rw [hs1] at h; exact h
    rw [hs1]; unfold CecLayoutInv at hlay ⊢; dsimp only
    rw [hnw1.trans hL.2.1.symm, hht1L.trans hL.2.2.2.1.symm]
    exact hlay
  exact ⟨hlay1, by rw [hs1]; exact horig, haig1, hht1,
    substInv_mono_newLen hsub hs1 hnew_le, by rw [hs1]; exact hout, by rw [hs1]; exact hclr⟩

private theorem cecModelInv_after_readCone {s1 s2 : CecCtxState} {b1 : CecBufs}
    {cone2 : List (BitVec 32)} {orig ng1 : Aig} {outs : List (UInt32 × UInt32)}
    (hmod : CecModelInv s1 b1 orig ng1 outs)
    (hs2 : { s1 with hints_pos := s2.hints_pos } = s2)
    (hclen : cone2.length = b1.cone.length) :
    CecModelInv s2 { b1 with cone := cone2 } orig ng1 outs := by
  rcases hmod with ⟨hlay, horig, haig, hht, hsub, hout, hclr⟩
  have hlay2 : CecLayoutInv s2 { b1 with cone := cone2 } := by
    rw [← hs2]; unfold CecLayoutInv at hlay ⊢; dsimp only; rw [hclen]; exact hlay
  refine ⟨hlay2, ?_⟩
  rw [← hs2]
  exact ⟨horig, haig, hht, hsub, hout, hclr⟩

private theorem cecModelInv_after_refute {s2 s3 : CecCtxState} {b2 : CecBufs}
    {n2l3 l2n3 lits3 : List (BitVec 32)} {dimBs3 : List UInt8} {orig ng1 : Aig}
    {outs : List (UInt32 × UInt32)}
    (hmod : CecModelInv s2 b2 orig ng1 outs)
    (hs3 : s3 = { s2 with kissat_hdr := s3.kissat_hdr, kitten_ok := s3.kitten_ok,
                           kitten_max_v := s3.kitten_max_v })
    (hclr3 : LocalClearInv s2.new_cap.toNat n2l3)
    (hl2n3 : l2n3.length = s2.new_cap.toNat)
    (hlits3 : lits3.length = 4)
    (hdim3 : dimBs3.length = s2.dimacs_cap.toNat) :
    CecModelInv s3
      { b2 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 } orig ng1 outs := by
  rcases hmod with ⟨hlay, horig, haig, hht, hsub, hout, _⟩
  have hlay3 : CecLayoutInv s3
      { b2 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 } := by
    have hL := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hs3]; unfold CecLayoutInv at hlay ⊢; dsimp only
    rw [hclr3.1.trans hL.2.2.2.2.2.1.symm, hl2n3.trans hL.2.2.2.2.2.2.1.symm,
      hlits3.trans hL.2.2.2.2.2.2.2.2.1.symm, hdim3.trans hL.2.2.2.2.2.2.2.2.2.symm]
    exact hlay
  refine ⟨hlay3, ?_⟩
  rw [hs3]
  exact ⟨horig, haig, hht, hsub, hout, hclr3⟩

private theorem cecModelInv_after_outOk {s3 s4 : CecCtxState} {b3 : CecBufs}
    {orig ng1 : Aig} {outs : List (UInt32 × UInt32)}
    (hmod : CecModelInv s3 b3 orig ng1 outs)
    (hs4 : s4 = { s3 with out_ok := 1#32 }) :
    CecModelInv s4 b3 orig ng1 outs := by
  rw [hs4]; exact hmod

private theorem fold_refute_miter_equiv {orig ng ng1 : Aig} {s : CecCtxState}
    {b : CecBufs} {outs : List (UInt32 × UInt32)} {acc : BitVec 32}
    (horig : OrigAigInv s b.origW orig)
    (hout : OutPairsInv s b.outW outs)
    (hsok : SubstOk orig ng (b.sub.map UInt32.ofBitVec).toArray s.cur.toNat)
    (hcur : s.cur = s.orig_len)
    (hfold : ∀ ρ : Nat → Bool, ng1.evalLit ρ (UInt32.ofBitVec acc) =
      outs.any (fun p => xor
        (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.1))
        (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.2))))
    (href : ∀ ρ : Nat → Bool,
      ng1.evalLit ρ (UInt32.ofBitVec acc) = ng1.evalLit ρ (UInt32.ofBitVec 0#32)) :
    MiterEquiv ⟨orig, outs⟩ := by
  intro ρ p hp
  have h2cur : 2 * s.cur.toNat < 2 ^ 32 := by
    have ho_len := horig.2.2.2.1
    have hmax : cecMaxNodesNat = 0x04000000 := rfl
    rw [hcur]; omega
  obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
  have hj_out : j < s.n_out.toNat := by rw [← hout.2.2.1]; exact hj
  obtain ⟨p', hp', _, hp1_bd, hp2_bd⟩ := hout.2.2.2.2 j hj_out
  have hp_eq : p = p' :=
    Option.some.inj (by rw [← hpj, ← List.getElem?_eq_getElem hj, hp'])
  subst hp_eq
  have hxor_false : xor
      (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.1))
      (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.2)) = false := by
    cases hxv : xor
        (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.1))
        (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.2))
    · rfl
    · exfalso
      have hany : outs.any (fun p => xor
          (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.1))
          (ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.2))) = true :=
        List.any_eq_true.mpr ⟨p, hp, hxv⟩
      have hf := hfold ρ
      rw [hany, href ρ, evalLit_zero] at hf
      exact Bool.noConfusion hf
  have hng_eq : ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.1) =
      ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.2) := by
    cases a : ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.1) <;>
      cases b_val : ng.evalLit ρ (substLit (b.sub.map UInt32.ofBitVec).toArray p.2) <;>
      simp_all
  have hp1_lt : (p.1 >>> 1).toNat < s.cur.toNat := by
    change (p.1 >>> 1).toNat < s.cur.toNat
    have : (p.1 >>> 1).toNat = p.1.toNat / 2 := by
      rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [this, hcur]; exact hp1_bd
  have hp2_lt : (p.2 >>> 1).toNat < s.cur.toNat := by
    have : (p.2 >>> 1).toNat = p.2.toNat / 2 := by
      rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [this, hcur]; exact hp2_bd
  rw [← substLit_eval hsok p.1 hp1_lt h2cur ρ,
      ← substLit_eval hsok p.2 hp2_lt h2cur ρ]
  exact hng_eq

c0_subexpr! checkOutputPostFoldExpr from cec_check_output_sat_body at
  [ letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, loadSkip 1, letSkip 1, jnzF
  , callSkip 1 ]

c0_subexpr! checkOutputPostReadConeExpr from cec_check_output_sat_body at
  [ letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, loadSkip 1, letSkip 1, jnzF
  , callSkip 1, letSkip 1, jnzF, callSkip 1, jnzT ]

/-! ## `cec_check_output_sat_wp` -/

private theorem check_output_post_readCone_wp (Γ : Env)
    (hRefute : Γ.Has "cec_cone_refute" cecConeRefuteSpec)
    (nCone acc : BitVec 32) (s0 s2 : CecCtxState) (b0 b2 : CecBufs) (orig : Aig)
    (ng0 ng1 : Aig) (outs : List (UInt32 × UInt32)) (hintsBs : List UInt8)
    (R : Mem 64 → Prop) (m2 : Mem 64)
    (Q : Tup Val [Ty.bool] → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hmod0 : CecModelInv s0 b0 orig ng0 outs)
    (hsok0 : SubstOk orig ng0 (b0.sub.map UInt32.ofBitVec).toArray s0.cur.toNat)
    (hcur0 : s0.cur = s0.orig_len)
    (hout0 : s0.out_ok = 0#32)
    (hcex0 : s0.cex_found = 0#32)
    (hacc_eval : ∀ ρ : Nat → Bool,
      ng1.evalLit ρ (UInt32.ofBitVec acc) =
        outs.any (fun p => xor
          (ng0.evalLit ρ (substLit (b0.sub.map UInt32.ofBitVec).toArray p.1))
          (ng0.evalLit ρ (substLit (b0.sub.map UInt32.ofBitVec).toArray p.2))))
    (hmod2 : CecModelInv s2 b2 orig ng1 outs)
    (hsok2 : SubstOk orig ng1 (b2.sub.map UInt32.ofBitVec).toArray s2.cur.toNat)
    (hstr2 : StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs)
    (hs2_eq_s : s2 =
      { s0 with hints_pos := s2.hints_pos, new_len := s2.new_len,
                kissat_hdr := s2.kissat_hdr, kitten_ok := s2.kitten_ok,
                kitten_max_v := s2.kitten_max_v, out_ok := s2.out_ok })
    (hs2_outok : s2.out_ok = s0.out_ok)
    (hcbv2 : ConeBufValid s2.n_pi.toNat s2.new_len.toNat nCone.toNat b2.cone)
    (hm2 : (coneSatMem s2 b2.newW b2.n2l b2.l2n b2.cone b2.lits b2.dimBs ⋆
      (array (t := i32) s2.ht b2.ht ⋆ array (t := i32) s2.subst b2.sub ⋆
        array64 s2.out_pairs b2.outW ⋆ array64 s2.orig_aig b2.origW ⋆
        bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
        bytesMem s2.hints_ptr hintsBs ⋆ R)) m2)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
      CecModelInv s' b' orig ng' outs →
      SubstOk orig ng' (b'.sub.map UInt32.ofBitVec).toArray s'.cur.toNat →
      StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
      s' = { s0 with hints_pos := s'.hints_pos, new_len := s'.new_len,
                     kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                     kitten_max_v := s'.kitten_max_v, out_ok := s'.out_ok } →
      (cecArenaMem s' b' ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m' →
      (ok = true →
        s0.cur = s0.orig_len ∧ s0.out_ok = 0#32 ∧ s0.cex_found = 0#32 ∧
        s'.out_ok = 1#32 ∧
        ConeBufValid s'.n_pi.toNat s'.new_len.toNat nCone.toNat b'.cone ∧
        MiterEquiv ⟨orig, outs⟩) →
      (ok = false → s'.out_ok = s0.out_ok) →
      Q (ok, ()) m') :
    wp Γ Q X (checkOutputPostReadConeExpr s0.work_base nCone acc) m2 := by
  have hs2_wb : s2.work_base = s0.work_base := by rw [hs2_eq_s]
  have hdim_fit2 : s2.dimacs_buf.toNat + s2.dimacs_cap.toNat < 2 ^ 64 :=
    layout_dimacs_lt hmod2.1
  have h17 := hmod2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsw_lt2 := h17.1
  have hdim_lo2 := h17.2.1
  have hL2 := h17.2.2.2
  have hl2n_len2 := hL2.2.2.2.2.2.2.1
  have hlits_len2 := hL2.2.2.2.2.2.2.2.2.1
  have hdim_len2 := hL2.2.2.2.2.2.2.2.2.2
  unfold checkOutputPostReadConeExpr
  refine LeanQbe.T.wp_call_of_spec _ _ (hRefute _ _ _ _ ?_)
  dsimp only [vals, Arg.val]
  refine ⟨s2, b2.newW, b2.n2l, b2.l2n, b2.cone, b2.lits, b2.dimBs, ng1, _,
    hs2_wb.symm, hmod2.2.2.1, hmod2.2.2.2.2.2.2,
    hl2n_len2, hlits_len2, hdim_lo2, hdim_fit2, hdim_len2,
    Nat.le_of_lt hsw_lt2, hcbv2, hm2, ?_⟩
  intro okRef s3 n2l3 l2n3 lits3 dimBs3 m3 hs3_eq hclr3 hl2n3 hlits3 hdim3 hm3 href_ok
  let b3 : CecBufs := { b2 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 }
  have hmod3 : CecModelInv s3 b3 orig ng1 outs :=
    cecModelInv_after_refute hmod2 hs3_eq hclr3 hl2n3 hlits3 hdim3
  have hsok3 : SubstOk orig ng1 (b3.sub.map UInt32.ofBitVec).toArray s3.cur.toNat := by
    have hc : s3.cur = s2.cur := by rw [hs3_eq]
    rw [hc]; exact hsok2
  have hstr3 : StreamReadable s3.hints_ptr s3.hints_pos s3.hints_end hintsBs := by
    rw [hs3_eq]; exact hstr2
  have hs3_eq_s : s3 =
      { s0 with hints_pos := s3.hints_pos, new_len := s3.new_len,
                kissat_hdr := s3.kissat_hdr, kitten_ok := s3.kitten_ok,
                kitten_max_v := s3.kitten_max_v, out_ok := s3.out_ok } := by
    rw [hs3_eq, hs2_eq_s]
  have hm3_s3 : (coneSatMem s3 b2.newW n2l3 l2n3 b2.cone lits3 dimBs3 ⋆
      (array (t := i32) s3.ht b2.ht ⋆ array (t := i32) s3.subst b3.sub ⋆
        array64 s3.out_pairs b3.outW ⋆ array64 s3.orig_aig b3.origW ⋆
        bytesMem (s3.subst + BitVec.ofNat 64 (4 * s3.orig_len.toNat)) b3.subPad ⋆
        bytesMem s3.hints_ptr hintsBs ⋆ R)) m3 := by
    dsimp only [b3]
    rw [hs3_eq] at hm3 ⊢
    dsimp only at hm3 ⊢
    exact hm3
  clear hm3
  cases okRef
  · have hm3_ret : (cecArenaMem s3 b3 ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m3 := by
      rw [cecArenaMem_eq_coneSatMem, show s0.hints_ptr = s3.hints_ptr by rw [hs3_eq_s]]
      unfold coneSatMem at hm3_s3 ⊢
      dsimp only [b3]
      exact cos_sep_of_eq hm3_s3 (by ac_rfl)
    simp only [wp_jnz, Arg.val, Bool.false_eq_true, false_implies, true_implies, true_and, wp_ret]
    exact hQ false s3 b3 ng1 m3 hmod3 hsok3 hstr3 hs3_eq_s hm3_ret
      (fun h => False.elim (Bool.noConfusion h)) (fun _ => by rw [hs3_eq, hs2_outok])
  · have h3wb : s3.work_base = s0.work_base := by rw [hs3_eq_s]
    let R3_tail : Mem 64 → Prop :=
      array64 s3.new_aig b2.newW ⋆ array (t := i32) s3.node_to_local n2l3 ⋆
      array (t := i32) s3.local_to_node l2n3 ⋆
      array (t := i32) s3.cone_buf b2.cone ⋆
      array (t := i32) s3.lits_buf lits3 ⋆ bytesMem s3.dimacs_buf dimBs3 ⋆
      cecSubWorkMem s3.sub_work (s3.work_end.toNat - s3.sub_work.toNat)
        (s3.kitten_ok != 0#32) s3.kissat_hdr s3.kitten_max_v.toNat ⋆
      array (t := i32) s3.ht b2.ht ⋆ array (t := i32) s3.subst b3.sub ⋆
      array64 s3.out_pairs b3.outW ⋆ array64 s3.orig_aig b3.origW ⋆
      bytesMem (s3.subst + BitVec.ofNat 64 (4 * s3.orig_len.toNat)) b3.subPad ⋆
      bytesMem s3.hints_ptr hintsBs ⋆ R
    have hm3_at : (Eq ((toCecCtx s3).At s0.work_base) ⋆ R3_tail) m3 := by
      rw [← h3wb]
      unfold coneSatMem at hm3_s3
      rw [cecCtxMem_eq_At] at hm3_s3
      dsimp only [R3_tail]
      exact cos_sep_of_eq hm3_s3 (by ac_rfl)
    clear hm3_s3
    simp only [wp_jnz, Arg.val, true_implies, Bool.true_eq_false, false_implies, and_true]
    sym =>
      fsteps
      tactic =>
        rename_i m4 hm4
        let s4 : CecCtxState := { s3 with out_ok := 1#32 }
        have hs4_eq : s4 = { s3 with out_ok := 1#32 } := rfl
        have hs4_eq_s : s4 =
            { s0 with hints_pos := s4.hints_pos, new_len := s4.new_len,
                      kissat_hdr := s4.kissat_hdr, kitten_ok := s4.kitten_ok,
                      kitten_max_v := s4.kitten_max_v, out_ok := s4.out_ok } := by
          change { s3 with out_ok := 1#32 } = _; rw [hs3_eq_s]
        have hmod4 : CecModelInv s4 b3 orig ng1 outs := cecModelInv_after_outOk hmod3 hs4_eq
        have hsok4 : SubstOk orig ng1 (b3.sub.map UInt32.ofBitVec).toArray s4.cur.toNat := hsok3
        have hstr4 : StreamReadable s4.hints_ptr s4.hints_pos s4.hints_end hintsBs := hstr3
        have hm4_ret : (cecArenaMem s4 b3 ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m4 := by
          rw [toCecCtx_set_out_ok] at hm4
          rw [cecArenaMem_eq_coneSatMem, show s0.hints_ptr = s4.hints_ptr by rw [hs4_eq_s]]
          unfold coneSatMem
          rw [show s4.work_base = s0.work_base by rw [hs4_eq_s], cecCtxMem_eq_At]
          rw [show (toCecCtx s4).At s0.work_base = (toCecCtx s4).toBytes.At s0.work_base from rfl]
          dsimp only [s4, b3, R3_tail] at hm4 ⊢
          exact cos_sep_of_eq hm4 (by ac_rfl)
        have hmeq : MiterEquiv ⟨orig, outs⟩ :=
          fold_refute_miter_equiv hmod0.2.1 hmod0.2.2.2.2.2.1 hsok0 hcur0 hacc_eval (href_ok rfl)
        have hcb4 : ConeBufValid s4.n_pi.toNat s4.new_len.toNat nCone.toNat b3.cone := by
          have h4npi : s4.n_pi = s2.n_pi := by rw [hs4_eq, hs3_eq]
          have h4nl : s4.new_len = s2.new_len := by rw [hs4_eq, hs3_eq]
          rw [h4npi, h4nl]; exact hcbv2
        exact hQ true s4 b3 ng1 m4 hmod4 hsok4 hstr4 hs4_eq_s hm4_ret
          (fun _ => ⟨hcur0, hout0, hcex0, rfl, hcb4, hmeq⟩)
          (fun h => False.elim (Bool.noConfusion h))

private theorem check_output_post_fold_wp (Γ : Env)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hRefute : Γ.Has "cec_cone_refute" cecConeRefuteSpec)
    (nCone acc : BitVec 32) (s0 s1 : CecCtxState) (b0 b1 : CecBufs) (orig : Aig)
    (ng0 ng1 : Aig) (outs : List (UInt32 × UInt32)) (hintsBs : List UInt8)
    (R : Mem 64 → Prop) (m1 : Mem 64)
    (Q : Tup Val [Ty.bool] → Mem 64 → Prop)
    (X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop)
    (hmod0 : CecModelInv s0 b0 orig ng0 outs)
    (hsok0 : SubstOk orig ng0 (b0.sub.map UInt32.ofBitVec).toArray s0.cur.toNat)
    (hcur0 : s0.cur = s0.orig_len)
    (hout0 : s0.out_ok = 0#32)
    (hcex0 : s0.cex_found = 0#32)
    (hmod1 : CecModelInv s1 b1 orig ng1 outs)
    (hsok1 : SubstOk orig ng1 (b1.sub.map UInt32.ofBitVec).toArray s1.cur.toNat)
    (hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs)
    (hs1_eq : s1 = { s0 with new_len := s1.new_len })
    (haig1_len : s1.new_len.toNat ≤ b1.cone.length)
    (hacc_ok : acc ≠ cecNone32 →
      (UInt32.ofBitVec acc).toNat / 2 < s1.new_len.toNat ∧
      ∀ ρ : Nat → Bool,
        ng1.evalLit ρ (UInt32.ofBitVec acc) =
          outs.any (fun p => xor
            (ng0.evalLit ρ (substLit (b0.sub.map UInt32.ofBitVec).toArray p.1))
            (ng0.evalLit ρ (substLit (b0.sub.map UInt32.ofBitVec).toArray p.2))))
    (hm1 : (cecCtxMem s1.work_base s1 ⋆ array64 s1.new_aig b1.newW ⋆
      array (t := i32) s1.ht b1.ht ⋆ array (t := i32) s1.subst b1.sub ⋆
      array64 s1.out_pairs b1.outW ⋆
      (array64 s1.orig_aig b1.origW ⋆
        bytesMem (s1.subst + BitVec.ofNat 64 (4 * s1.orig_len.toNat)) b1.subPad ⋆
        array (t := i32) s1.node_to_local b1.n2l ⋆
        array (t := i32) s1.local_to_node b1.l2n ⋆
        array (t := i32) s1.cone_buf b1.cone ⋆ array (t := i32) s1.lits_buf b1.lits ⋆
        bytesMem s1.dimacs_buf b1.dimBs ⋆
        cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
          (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆
        (bytesMem s1.hints_ptr hintsBs ⋆ R))) m1)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (b' : CecBufs) (ng' : Aig) m',
      CecModelInv s' b' orig ng' outs →
      SubstOk orig ng' (b'.sub.map UInt32.ofBitVec).toArray s'.cur.toNat →
      StreamReadable s'.hints_ptr s'.hints_pos s'.hints_end hintsBs →
      s' = { s0 with hints_pos := s'.hints_pos, new_len := s'.new_len,
                     kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                     kitten_max_v := s'.kitten_max_v, out_ok := s'.out_ok } →
      (cecArenaMem s' b' ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m' →
      (ok = true →
        s0.cur = s0.orig_len ∧ s0.out_ok = 0#32 ∧ s0.cex_found = 0#32 ∧
        s'.out_ok = 1#32 ∧
        ConeBufValid s'.n_pi.toNat s'.new_len.toNat nCone.toNat b'.cone ∧
        MiterEquiv ⟨orig, outs⟩) →
      (ok = false → s'.out_ok = s0.out_ok) →
      Q (ok, ()) m') :
    wp Γ Q X (checkOutputPostFoldExpr s0.work_base nCone acc) m1 := by
  have hs1_outok : s1.out_ok = s0.out_ok := by rw [hs1_eq]
  have hs1_wb : s1.work_base = s0.work_base := by rw [hs1_eq]
  unfold checkOutputPostFoldExpr
  sym =>
    fsteps
    · tactic =>
        have hm1_ret : (cecArenaMem s1 b1 ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m1 := by
          rw [show s0.hints_ptr = s1.hints_ptr by rw [hs1_eq]]
          unfold cecArenaMem
          exact cos_sep_of_eq hm1 (by ac_rfl)
        exact hQ false s1 b1 ng1 m1 hmod1 hsok1 hstr1
          (by rw [hs1_eq]) hm1_ret (fun h => False.elim (Bool.noConfusion h))
          (fun _ => hs1_outok)
    · tactic =>
        have hacc_ne : acc ≠ cecNone32 := ‹¬acc = 4294967295›
        obtain ⟨_, hacc_eval⟩ := hacc_ok hacc_ne
        have hrc_pre : (cecCtxMem s0.work_base s1 ⋆ array (t := i32) s1.cone_buf b1.cone ⋆
            bytesMem s1.hints_ptr hintsBs ⋆
            (array64 s1.new_aig b1.newW ⋆ array (t := i32) s1.ht b1.ht ⋆
              array (t := i32) s1.subst b1.sub ⋆ array64 s1.out_pairs b1.outW ⋆
              array64 s1.orig_aig b1.origW ⋆
              bytesMem (s1.subst + BitVec.ofNat 64 (4 * s1.orig_len.toNat)) b1.subPad ⋆
              array (t := i32) s1.node_to_local b1.n2l ⋆
              array (t := i32) s1.local_to_node b1.l2n ⋆
              array (t := i32) s1.lits_buf b1.lits ⋆ bytesMem s1.dimacs_buf b1.dimBs ⋆
              cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆ R)) m1 := by
          rw [← hs1_wb]
          exact cos_sep_of_eq hm1 (by ac_rfl)
        clear hm1
        refine LeanQbe.T.wp_call_of_spec _ _ (hReadCone _ _ _ _ ?_)
        dsimp only [vals, Arg.val]
        refine ⟨s1, hintsBs, b1.cone, _, hstr1, haig1_len, hrc_pre, ?_⟩
        intro okRc s2 cone2 m2 hm2 hcone2_len hrc_ok hrc_fail
        let b2 : CecBufs := { b1 with cone := cone2 }
        have hsok2 : SubstOk orig ng1 (b2.sub.map UInt32.ofBitVec).toArray s2.cur.toNat := by
          have hc : s2.cur = s1.cur := by
            cases okRc
            · rw [← (hrc_fail rfl).1]
            · rw [← (hrc_ok rfl).2.1]
          rw [hc]; exact hsok1
        cases okRc
        · obtain ⟨hs2_eq, hlo, hhi⟩ := hrc_fail rfl
          have hs2_eq' : s2 = { s1 with hints_pos := s2.hints_pos } := hs2_eq.symm
          have hmod2 : CecModelInv s2 b2 orig ng1 outs :=
            cecModelInv_after_readCone hmod1 hs2_eq hcone2_len
          have hstr2 : StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs := by
            rw [hs2_eq']; exact ⟨hlo, hhi, hstr1.2.2⟩
          have hs2_eq_s : s2 =
              { s0 with hints_pos := s2.hints_pos, new_len := s2.new_len,
                        kissat_hdr := s2.kissat_hdr, kitten_ok := s2.kitten_ok,
                        kitten_max_v := s2.kitten_max_v, out_ok := s2.out_ok } := by
            rw [hs2_eq', hs1_eq]
          have hm2_ret : (cecArenaMem s2 b2 ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m2 := by
            rw [cecArenaMem_eq_coneSatMem, show s0.hints_ptr = s2.hints_ptr by rw [hs2_eq_s]]
            unfold coneSatMem
            rw [show s2.work_base = s0.work_base by rw [hs2_eq_s]]
            dsimp only [b2]
            rw [hs2_eq'] at hm2 ⊢
            dsimp only at hm2 ⊢
            exact cos_sep_of_eq hm2 (by ac_rfl)
          simp only [wp_jnz, Arg.val, Bool.false_eq_true, false_implies, true_implies, true_and,
            wp_ret]
          exact hQ false s2 b2 ng1 m2 hmod2 hsok2 hstr2 hs2_eq_s hm2_ret
            (fun h => False.elim (Bool.noConfusion h))
            (fun _ => by rw [hs2_eq', hs1_outok])
        · obtain ⟨hpos2, hs2_eq, hread2⟩ := hrc_ok rfl
          have hs2_eq' : s2 = { s1 with hints_pos := s2.hints_pos } := hs2_eq.symm
          have hmod2 : CecModelInv s2 b2 orig ng1 outs :=
            cecModelInv_after_readCone hmod1 hs2_eq hcone2_len
          have hstr2 : StreamReadable s2.hints_ptr s2.hints_pos s2.hints_end hintsBs := by
            rw [hs2_eq']; dsimp only
            have h4 : 4 * nCone.toNat < 2 ^ 64 := by have := hread2.2.1; omega
            have hpos_to : s2.hints_pos.toNat = s1.hints_pos.toNat + 4 * nCone.toNat := by
              rw [hpos2, BitVec.toNat_add, BitVec.toNat_ofNat]
              have := hread2.2.1; have := hstr1.1; have := hstr1.2.1
              have := hstr1.2.2; have := s1.hints_end.isLt
              rw [Nat.mod_eq_of_lt h4]
              exact Nat.mod_eq_of_lt (by omega)
            refine ⟨by have := hstr1.1; omega, ?_, hstr1.2.2⟩
            have := hread2.2.1; have := hstr1.1; have := hstr1.2.1
            have := hstr1.2.2; rw [hpos_to]; omega
          have hs2_outok : s2.out_ok = s0.out_ok := by rw [hs2_eq', hs1_outok]
          have hs2_eq_s : s2 =
              { s0 with hints_pos := s2.hints_pos, new_len := s2.new_len,
                        kissat_hdr := s2.kissat_hdr, kitten_ok := s2.kitten_ok,
                        kitten_max_v := s2.kitten_max_v, out_ok := s2.out_ok } := by
            rw [hs2_eq', hs1_eq]
          have href_pre : (coneSatMem s2 b2.newW b2.n2l b2.l2n b2.cone b2.lits b2.dimBs ⋆
              (array (t := i32) s2.ht b2.ht ⋆ array (t := i32) s2.subst b2.sub ⋆
                array64 s2.out_pairs b2.outW ⋆ array64 s2.orig_aig b2.origW ⋆
                bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
                bytesMem s2.hints_ptr hintsBs ⋆ R)) m2 := by
            unfold coneSatMem
            rw [show s2.work_base = s0.work_base by rw [hs2_eq_s]]
            dsimp only [b2]
            rw [hs2_eq'] at hm2 ⊢
            dsimp only at hm2 ⊢
            exact cos_sep_of_eq hm2 (by ac_rfl)
          have hcbv2 : ConeBufValid s2.n_pi.toNat s2.new_len.toNat nCone.toNat b2.cone := by
            rw [hs2_eq']; exact hread2.2.2.1
          simp only [wp_jnz, Arg.val, true_implies, Bool.true_eq_false, false_implies, and_true]
          have hrc := check_output_post_readCone_wp Γ hRefute nCone acc s0 s2 b0 b2 orig ng0 ng1
            outs hintsBs R m2 Q X hmod0 hsok0 hcur0 hout0 hcex0 hacc_eval hmod2 hsok2 hstr2
            hs2_eq_s hs2_outok hcbv2 href_pre hQ
          unfold checkOutputPostReadConeExpr at hrc
          exact hrc

/-- WP soundness proof for `cec_check_output_sat` against `cecCheckOutputSatSpec`. -/
public theorem cec_check_output_sat_wp (Γ : Env)
    (hFold : Γ.Has "cec_fold_miter_xor" cecFoldMiterXorSpec)
    (hReadCone : Γ.Has "cec_read_cone" cecReadConeSpec)
    (hRefute : Γ.Has "cec_cone_refute" cecConeRefuteSpec) :
    ∀ xs m Q X, cecCheckOutputSatSpec xs m Q X →
      Func.wp Γ cec_check_output_sat_body xs m Q X := by
  rintro ⟨cxPtr, nCone, ⟨⟩⟩ m Q X
    ⟨s, b, orig, ng, outs, hintsBs, R, hcx, hmod, hsok, hstr, hm, hQ⟩
  subst hcx
  let Rctx : Mem 64 → Prop :=
    array64 s.orig_aig b.origW ⋆ array64 s.new_aig b.newW ⋆
    array (t := i32) s.subst b.sub ⋆
    bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
    array (t := i32) s.ht b.ht ⋆ array64 s.out_pairs b.outW ⋆
    array (t := i32) s.node_to_local b.n2l ⋆ array (t := i32) s.local_to_node b.l2n ⋆
    array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
    bytesMem s.dimacs_buf b.dimBs ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
    (bytesMem s.hints_ptr hintsBs ⋆ R)
  have hm_at : (Eq ((toCecCtx s).At s.work_base) ⋆ Rctx) m := by
    have hm' := hm
    unfold cecArenaMem at hm'
    rw [cecCtxMem_eq_At] at hm'
    dsimp only [Rctx]
    exact cos_sep_of_eq hm' (by ac_rfl)
  unfold Func.wp cec_check_output_sat_body
  sym =>
    fsteps
    · tactic =>
        exact hQ false s b ng m hmod hsok hstr
          (by simp) hm (fun h => False.elim (Bool.noConfusion h)) (fun _ => rfl)
    · tactic =>
        exact hQ false s b ng m hmod hsok hstr
          (by simp) hm (fun h => False.elim (Bool.noConfusion h)) (fun _ => rfl)
    · tactic =>
        exact hQ false s b ng m hmod hsok hstr
          (by simp) hm (fun h => False.elim (Bool.noConfusion h)) (fun _ => rfl)
    · tactic =>
        have hfold_pre : (cecCtxMem s.work_base s ⋆ array64 s.new_aig b.newW ⋆
            array (t := i32) s.ht b.ht ⋆ array (t := i32) s.subst b.sub ⋆
            array64 s.out_pairs b.outW ⋆
            (array64 s.orig_aig b.origW ⋆
              bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
              array (t := i32) s.node_to_local b.n2l ⋆
              array (t := i32) s.local_to_node b.l2n ⋆
              array (t := i32) s.cone_buf b.cone ⋆ array (t := i32) s.lits_buf b.lits ⋆
              bytesMem s.dimacs_buf b.dimBs ⋆
              cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
              (bytesMem s.hints_ptr hintsBs ⋆ R))) m := by
          unfold cecArenaMem at hm
          exact cos_sep_of_eq hm (by ac_rfl)
        clear hm hm_at Rctx
        refine LeanQbe.T.wp_call_of_spec _ _ (hFold _ _ _ _ ?_)
        dsimp only [vals, Arg.val]
        refine ⟨s, b.newW, b.outW, b.sub, b.ht, ng, outs, _,
          hmod.2.2.1, hmod.2.2.2.1, hmod.2.2.2.2.1, hmod.2.2.2.2.2.1, ‹s.cur = s.orig_len›,
          hfold_pre, ?_⟩
        intro acc s1 newW1 ht1 ng1 m1 haig1 hht1 hng_ext hs1_eq hm1 hacc_ok
        let b1 : CecBufs := { b with newW := newW1, ht := ht1 }
        have hmod1 : CecModelInv s1 b1 orig ng1 outs :=
          cecModelInv_after_fold hmod haig1 hht1 hng_ext hs1_eq
        have hsok1 : SubstOk orig ng1 (b1.sub.map UInt32.ofBitVec).toArray s1.cur.toNat := by
          have hcur1 : s1.cur = s.cur := by rw [hs1_eq]
          rw [hcur1]; exact substOk_ngExtends haig1.1 hng_ext hsok
        have hstr1 : StreamReadable s1.hints_ptr s1.hints_pos s1.hints_end hintsBs := by
          rw [hs1_eq]; exact hstr
        have hm1_s1 : (cecCtxMem s1.work_base s1 ⋆ array64 s1.new_aig newW1 ⋆
            array (t := i32) s1.ht ht1 ⋆ array (t := i32) s1.subst b1.sub ⋆
            array64 s1.out_pairs b1.outW ⋆
            (array64 s1.orig_aig b1.origW ⋆
              bytesMem (s1.subst + BitVec.ofNat 64 (4 * s1.orig_len.toNat)) b1.subPad ⋆
              array (t := i32) s1.node_to_local b1.n2l ⋆
              array (t := i32) s1.local_to_node b1.l2n ⋆
              array (t := i32) s1.cone_buf b1.cone ⋆ array (t := i32) s1.lits_buf b1.lits ⋆
              bytesMem s1.dimacs_buf b1.dimBs ⋆
              cecSubWorkMem s1.sub_work (s1.work_end.toNat - s1.sub_work.toNat)
                (s1.kitten_ok != 0#32) s1.kissat_hdr s1.kitten_max_v.toNat ⋆
              (bytesMem s1.hints_ptr hintsBs ⋆ R))) m1 := by
          dsimp only [b1]
          rw [hs1_eq] at hm1 ⊢
          dsimp only at hm1 ⊢
          exact hm1
        clear hm1
        have haig1_len : s1.new_len.toNat ≤ b1.cone.length := by
          have hcl := hmod1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [hcl]; exact haig1.2.2.2.1
        exact check_output_post_fold_wp Γ hReadCone hRefute nCone acc s s1 b b1 orig ng ng1
          outs hintsBs R m1 Q X hmod hsok ‹s.cur = s.orig_len› ‹s.out_ok = 0#32›
          ‹s.cex_found = 0#32› hmod1 hsok1 hstr1 hs1_eq haig1_len hacc_ok hm1_s1 hQ
