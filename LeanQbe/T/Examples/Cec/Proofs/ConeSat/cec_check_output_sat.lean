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
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_check_output_sat` (`Cec.Proofs.ConeSat.cec_check_output_sat`)

Proves `cec_check_output_sat_wp` (`Γ`-parametric `Func.wp` soundness for `cec_check_output_sat`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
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

private theorem layout_dimacs_lt {s : CecCtxState} {b : CecBufs} (hlay : CecLayoutInv s b) :
    s.dimacs_buf.toNat + s.dimacs_cap.toNat < 2 ^ 64 := by
  have hcb : cecCtxBytesNat = 240 := rfl
  rcases hlay with ⟨_, _, _, _, _, h_orig, h_new, h_sub, h_ht, h_out, h_n2l, h_l2n, h_cone,
    h_lits, h_dim, _, h_subw_nat, h_subw_lt, _⟩
  have h_dim_eq : s.dimacs_buf = s.work_base + BitVec.ofNat 64
      (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
        b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat +
        4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 16) := by
    have hp1 : s.new_aig = s.work_base + BitVec.ofNat 64 (240 + 8 * s.orig_len.toNat) := by
      rw [h_new, h_orig, hcb, ptr_add_ofNat_assoc]
    have hp2 : s.subst = s.work_base +
        BitVec.ofNat 64 (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat) := by
      rw [h_sub, hp1, ptr_add_ofNat_assoc, Nat.add_assoc]
    have hp4 : s.ht = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length) := by
      rw [h_ht, hp2, ptr_add_ofNat_assoc]
      exact congrArg (s.work_base + BitVec.ofNat 64 ·) (by omega)
    have hp5 : s.out_pairs = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat) := by
      rw [h_out, hp4, ptr_add_ofNat_assoc]
    have hp6 : s.node_to_local = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat) := by
      rw [h_n2l, hp5, ptr_add_ofNat_assoc]
    have hp7 : s.local_to_node = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat) := by
      rw [h_l2n, hp6, ptr_add_ofNat_assoc]
    have hp8 : s.cone_buf = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat +
          4 * s.new_cap.toNat) := by
      rw [h_cone, hp7, ptr_add_ofNat_assoc]
    have hp9 : s.lits_buf = s.work_base + BitVec.ofNat 64
        (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat + 4 * s.orig_len.toNat +
          b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat + 4 * s.new_cap.toNat +
          4 * s.new_cap.toNat + 4 * s.new_cap.toNat) := by
      rw [h_lits, hp8, ptr_add_ofNat_assoc]
    rw [h_dim, hp9, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ptr_add_ofNat_assoc]
  have hwe : s.work_end.toNat < 2 ^ 64 := s.work_end.isLt
  rw [h_dim_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hsum_lt : s.work_base.toNat + (240 + 8 * s.orig_len.toNat + 8 * s.new_cap.toNat +
      4 * s.orig_len.toNat + b.subPad.length + 4 * s.ht_cap.toNat + 8 * s.n_out.toNat +
      4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 4 * s.new_cap.toNat + 16) +
      s.dimacs_cap.toNat < 2 ^ 64 := by
    rw [hcb] at h_subw_nat; omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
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
  have hs1_newcap : s1.new_cap = s.new_cap := by rw [hs1]
  have hs1_htcap : s1.ht_cap = s.ht_cap := by rw [hs1]
  have hlay1 : CecLayoutInv s1 { b with newW := newW1, ht := ht1 } := by
    rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩
    have hl_nw1 : newW1.length = s1.new_cap.toNat := haig1.2.2.2.2.2.1
    have hl_ht1 : ht1.length = s1.ht_cap.toNat := hht1.1
    rw [hs1]
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, by simpa [← hs1_newcap] using hl_nw1, h23,
      by simpa [← hs1_htcap] using hl_ht1, h25, h26, h27, h28, h29, h30⟩
  have horig1 : OrigAigInv s1 b.origW orig := by
    rcases horig with ⟨o1, o2, o3, o4, o5, o6⟩
    rw [hs1]; exact ⟨o1, o2, o3, o4, o5, o6⟩
  have hout1 : OutPairsInv s1 b.outW outs := by
    rcases hout with ⟨u1, u2, u3, u4, u5⟩
    rw [hs1]; exact ⟨u1, u2, u3, u4, u5⟩
  have hclr1 : LocalClearInv s1.new_cap.toNat b.n2l := by
    rw [hs1_newcap]; exact hclr
  exact ⟨hlay1, horig1, haig1, hht1, substInv_mono_newLen hsub hs1 hnew_le, hout1, hclr1⟩

private theorem cecModelInv_after_readCone {s1 s2 : CecCtxState} {b1 : CecBufs}
    {cone2 : List (BitVec 32)} {orig ng1 : Aig} {outs : List (UInt32 × UInt32)}
    (hmod : CecModelInv s1 b1 orig ng1 outs)
    (hs2 : { s1 with hints_pos := s2.hints_pos } = s2)
    (hclen : cone2.length = b1.cone.length) :
    CecModelInv s2 { b1 with cone := cone2 } orig ng1 outs := by
  rcases hmod with ⟨hlay, horig, haig, hht, hsub, hout, hclr⟩
  have hs2_eq : s2 = { s1 with hints_pos := s2.hints_pos } := hs2.symm
  have hs2_wb : s2.work_base = s1.work_base := by rw [hs2_eq]
  have hs2_ncap : s2.new_cap = s1.new_cap := by rw [hs2_eq]
  have hs2_htcap : s2.ht_cap = s1.ht_cap := by rw [hs2_eq]
  have hs2_npi : s2.n_pi = s1.n_pi := by rw [hs2_eq]
  have hs2_origlen : s2.orig_len = s1.orig_len := by rw [hs2_eq]
  have hs2_newlen : s2.new_len = s1.new_len := by rw [hs2_eq]
  have hs2_cur : s2.cur = s1.cur := by rw [hs2_eq]
  have hs2_nout : s2.n_out = s1.n_out := by rw [hs2_eq]
  have hlay2 : CecLayoutInv s2 { b1 with cone := cone2 } := by
    rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩
    rw [hs2_eq]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, by simpa [hclen] using h28, h29, h30⟩
  have horig2 : OrigAigInv s2 b1.origW orig := by
    rcases horig with ⟨o1, o2, o3, o4, o5, o6⟩
    rw [hs2_eq]; exact ⟨o1, o2, o3, o4, o5, o6⟩
  have haig2 : NewAigInv s2 b1.newW ng1 := by
    rcases haig with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rw [hs2_eq]; exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hht2 : HtInv s2 b1.newW b1.ht := by
    rcases hht with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
    exact ⟨by rw [hs2_htcap]; exact t1, by rw [hs2_htcap]; exact t2,
      by rw [hs2_htcap]; exact t3, by rw [hs2_htcap]; exact t4,
      by rw [hs2_htcap, hs2_ncap]; exact t5,
      by rw [hs2_htcap, hs2_npi, hs2_newlen]; exact t6,
      by rw [hs2_htcap]; exact t7,
      by rw [hs2_htcap, hs2_npi, hs2_newlen]; exact t8,
      by rw [hs2_htcap]; exact t9⟩
  have hsub2 : SubstInv s2 b1.sub := by
    rcases hsub with ⟨s_1, s_2, s_3, s_4, s_5, s_6⟩
    rw [hs2_eq]; exact ⟨s_1, s_2, s_3, s_4, s_5, s_6⟩
  have hout2 : OutPairsInv s2 b1.outW outs := by
    rcases hout with ⟨u1, u2, u3, u4, u5⟩
    rw [hs2_eq]; exact ⟨u1, u2, u3, u4, u5⟩
  have hclr2 : LocalClearInv s2.new_cap.toNat b1.n2l := by
    rw [hs2_ncap]; exact hclr
  exact ⟨hlay2, horig2, haig2, hht2, hsub2, hout2, hclr2⟩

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
  have hs3_ncap : s3.new_cap = s2.new_cap := by rw [hs3]
  have hs3_htcap : s3.ht_cap = s2.ht_cap := by rw [hs3]
  have hs3_npi : s3.n_pi = s2.n_pi := by rw [hs3]
  have hs3_newlen : s3.new_len = s2.new_len := by rw [hs3]
  have hlay3 : CecLayoutInv s3
      { b2 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 } := by
    rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23, h24, h25, _, _, h28, _, _⟩
    rw [hs3]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25,
      by simpa [← hs3_ncap] using hclr3.1,
      by simpa [← hs3_ncap] using hl2n3, h28, hlits3, hdim3⟩
  have horig3 : OrigAigInv s3 b2.origW orig := by
    rcases horig with ⟨o1, o2, o3, o4, o5, o6⟩
    rw [hs3]; exact ⟨o1, o2, o3, o4, o5, o6⟩
  have haig3 : NewAigInv s3 b2.newW ng1 := by
    rcases haig with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rw [hs3]; exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hht3 : HtInv s3 b2.newW b2.ht := by
    rcases hht with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
    exact ⟨by rw [hs3_htcap]; exact t1, by rw [hs3_htcap]; exact t2,
      by rw [hs3_htcap]; exact t3, by rw [hs3_htcap]; exact t4,
      by rw [hs3_htcap, hs3_ncap]; exact t5,
      by rw [hs3_htcap, hs3_npi, hs3_newlen]; exact t6,
      by rw [hs3_htcap]; exact t7,
      by rw [hs3_htcap, hs3_npi, hs3_newlen]; exact t8,
      by rw [hs3_htcap]; exact t9⟩
  have hsub3 : SubstInv s3 b2.sub := by
    rcases hsub with ⟨s_1, s_2, s_3, s_4, s_5, s_6⟩
    rw [hs3]; exact ⟨s_1, s_2, s_3, s_4, s_5, s_6⟩
  have hout3 : OutPairsInv s3 b2.outW outs := by
    rcases hout with ⟨u1, u2, u3, u4, u5⟩
    rw [hs3]; exact ⟨u1, u2, u3, u4, u5⟩
  exact ⟨hlay3, horig3, haig3, hht3, hsub3, hout3, by rw [hs3_ncap]; exact hclr3⟩

private theorem cecModelInv_after_outOk {s3 s4 : CecCtxState} {b3 : CecBufs}
    {orig ng1 : Aig} {outs : List (UInt32 × UInt32)}
    (hmod : CecModelInv s3 b3 orig ng1 outs)
    (hs4 : s4 = { s3 with out_ok := 1#32 }) :
    CecModelInv s4 b3 orig ng1 outs := by
  rcases hmod with ⟨hlay, horig, haig, hht, hsub, hout, hclr⟩
  have hs4_ncap : s4.new_cap = s3.new_cap := by rw [hs4]
  have hs4_htcap : s4.ht_cap = s3.ht_cap := by rw [hs4]
  have hs4_npi : s4.n_pi = s3.n_pi := by rw [hs4]
  have hs4_newlen : s4.new_len = s3.new_len := by rw [hs4]
  have hlay4 : CecLayoutInv s4 b3 := by
    rcases hlay with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩
    rw [hs4]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30⟩
  have horig4 : OrigAigInv s4 b3.origW orig := by
    rcases horig with ⟨o1, o2, o3, o4, o5, o6⟩
    rw [hs4]; exact ⟨o1, o2, o3, o4, o5, o6⟩
  have haig4 : NewAigInv s4 b3.newW ng1 := by
    rcases haig with ⟨a1, a2, a3, a4, a5, a6, a7⟩
    rw [hs4]; exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have hht4 : HtInv s4 b3.newW b3.ht := by
    rcases hht with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
    exact ⟨by rw [hs4_htcap]; exact t1, by rw [hs4_htcap]; exact t2,
      by rw [hs4_htcap]; exact t3, by rw [hs4_htcap]; exact t4,
      by rw [hs4_htcap, hs4_ncap]; exact t5,
      by rw [hs4_htcap, hs4_npi, hs4_newlen]; exact t6,
      by rw [hs4_htcap]; exact t7,
      by rw [hs4_htcap, hs4_npi, hs4_newlen]; exact t8,
      by rw [hs4_htcap]; exact t9⟩
  have hsub4 : SubstInv s4 b3.sub := by
    rcases hsub with ⟨s_1, s_2, s_3, s_4, s_5, s_6⟩
    rw [hs4]; exact ⟨s_1, s_2, s_3, s_4, s_5, s_6⟩
  have hout4 : OutPairsInv s4 b3.outW outs := by
    rcases hout with ⟨u1, u2, u3, u4, u5⟩
    rw [hs4]; exact ⟨u1, u2, u3, u4, u5⟩
  exact ⟨hlay4, horig4, haig4, hht4, hsub4, hout4, by rw [hs4_ncap]; exact hclr⟩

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

private theorem arena_fold_frame (s : CecCtxState) (b : CecBufs) (R : Mem 64 → Prop) :
    (cecArenaMem s b ⋆ R) =
      (cecCtxMem s.work_base s ⋆ array64 s.new_aig b.newW ⋆
        array (t := i32) s.ht b.ht ⋆ array (t := i32) s.subst b.sub ⋆
        array64 s.out_pairs b.outW ⋆
        (array64 s.orig_aig b.origW ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
          array (t := i32) s.node_to_local b.n2l ⋆
          array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.cone_buf b.cone ⋆
          array (t := i32) s.lits_buf b.lits ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R)) := by
  unfold cecArenaMem; ac_rfl

private theorem arena_coneSat_frame (s : CecCtxState) (b : CecBufs) (R : Mem 64 → Prop) :
    (cecArenaMem s b ⋆ R) =
      (coneSatMem s b.newW b.n2l b.l2n b.cone b.lits b.dimBs ⋆
        (array (t := i32) s.ht b.ht ⋆ array (t := i32) s.subst b.sub ⋆
          array64 s.out_pairs b.outW ⋆ array64 s.orig_aig b.origW ⋆
          bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆ R)) := by
  rw [cecArenaMem_eq_coneSatMem]; ac_rfl

private theorem fold_readCone_frame (s : CecCtxState) (newW : List (BitVec 64))
    (ht : List (BitVec 32)) (b : CecBufs) (hintsBs : List UInt8) (R : Mem 64 → Prop) :
    (cecCtxMem s.work_base s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
      array (t := i32) s.subst b.sub ⋆ array64 s.out_pairs b.outW ⋆
      (array64 s.orig_aig b.origW ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.cone_buf b.cone ⋆
        array (t := i32) s.lits_buf b.lits ⋆ bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R)) =
    (cecCtxMem s.work_base s ⋆ array (t := i32) s.cone_buf b.cone ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      (array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
        array (t := i32) s.subst b.sub ⋆ array64 s.out_pairs b.outW ⋆
        array64 s.orig_aig b.origW ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R)) := by
  ac_rfl

private theorem readCone_coneSat_frame (s : CecCtxState) (newW : List (BitVec 64))
    (ht cone : List (BitVec 32)) (b : CecBufs) (hintsBs : List UInt8) (R : Mem 64 → Prop) :
    (cecCtxMem s.work_base s ⋆ array (t := i32) s.cone_buf cone ⋆
      bytesMem s.hints_ptr hintsBs ⋆
      (array64 s.new_aig newW ⋆ array (t := i32) s.ht ht ⋆
        array (t := i32) s.subst b.sub ⋆ array64 s.out_pairs b.outW ⋆
        array64 s.orig_aig b.origW ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        array (t := i32) s.node_to_local b.n2l ⋆
        array (t := i32) s.local_to_node b.l2n ⋆ array (t := i32) s.lits_buf b.lits ⋆
        bytesMem s.dimacs_buf b.dimBs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R)) =
    (coneSatMem s newW b.n2l b.l2n cone b.lits b.dimBs ⋆
      (array (t := i32) s.ht ht ⋆ array (t := i32) s.subst b.sub ⋆
        array64 s.out_pairs b.outW ⋆ array64 s.orig_aig b.origW ⋆
        bytesMem (s.subst + BitVec.ofNat 64 (4 * s.orig_len.toNat)) b.subPad ⋆
        bytesMem s.hints_ptr hintsBs ⋆ R)) := by
  unfold coneSatMem; ac_rfl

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
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32, i32, i64]) (bs := [Ty.bool]) "cec_cone_refute"
        (Arg.var s0.work_base, Arg.var acc, Arg.imm (t := i32) 0, Arg.var nCone,
          Arg.imm (t := i64) 16384, ())
        fun p_11 =>
          Expr.jnz (Arg.var (t := Ty.bool) p_11.1)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var s0.work_base, Arg.imm (t := i64) 232, ()) }
              fun p =>
              Expr.store (t := i32) (Arg.imm (t := i32) 1) (Arg.var p.1)
                (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) true, ())))
            (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ())))
      m2 := by
  have hs2_wb : s2.work_base = s0.work_base := by rw [hs2_eq_s]
  c0_call hRefute
  have hdim_fit2 : s2.dimacs_buf.toNat + s2.dimacs_cap.toNat < 2 ^ 64 :=
    layout_dimacs_lt hmod2.1
  rcases hmod2.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hsw_lt2, hdim_lo2, _, _, _, _, _, _, _, hl2n_len2, _, hlits_len2, hdim_len2⟩
  refine ⟨s2, b2.newW, b2.n2l, b2.l2n, b2.cone, b2.lits, b2.dimBs, ng1, _,
    hs2_wb.symm, hmod2.2.2.1, hmod2.2.2.2.2.2.2,
    hl2n_len2, hlits_len2, hdim_lo2, hdim_fit2, hdim_len2,
    Nat.le_of_lt hsw_lt2, hcbv2, hm2, ?_⟩
  intro okRef s3 n2l3 l2n3 lits3 dimBs3 m3 hs3_eq hclr3 hl2n3 hlits3 hdim3 hm3 href_ok
  let b3 : CecBufs :=
    { b2 with n2l := n2l3, l2n := l2n3, lits := lits3, dimBs := dimBs3 }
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
    have h3ht : s3.ht = s2.ht := by rw [hs3_eq]
    have h3sub : s3.subst = s2.subst := by rw [hs3_eq]
    have h3out : s3.out_pairs = s2.out_pairs := by rw [hs3_eq]
    have h3orig : s3.orig_aig = s2.orig_aig := by rw [hs3_eq]
    have h3ol : s3.orig_len = s2.orig_len := by rw [hs3_eq]
    have h3hp : s3.hints_ptr = s2.hints_ptr := by rw [hs3_eq]
    rw [h3ht, h3sub, h3out, h3orig, h3ol, h3hp]; exact hm3
  clear hm3
  apply C0HeadStep.head_wp_jnz rfl
  · intro hokRef_t
    let R3_tail : Mem 64 → Prop :=
      array64 s3.new_aig b2.newW ⋆ array (t := i32) s3.node_to_local n2l3 ⋆
      array (t := i32) s3.local_to_node l2n3 ⋆
      array (t := i32) s3.cone_buf b2.cone ⋆
      array (t := i32) s3.lits_buf lits3 ⋆ bytesMem s3.dimacs_buf dimBs3 ⋆
      cecSubWorkMem s3.sub_work (s3.work_end.toNat - s3.sub_work.toNat)
        (s3.kitten_ok != 0#32) s3.kissat_hdr s3.kitten_max_v.toNat ⋆
      (array (t := i32) s3.ht b2.ht ⋆ array (t := i32) s3.subst b3.sub ⋆
        array64 s3.out_pairs b3.outW ⋆ array64 s3.orig_aig b3.origW ⋆
        bytesMem (s3.subst + BitVec.ofNat 64 (4 * s3.orig_len.toNat)) b3.subPad ⋆
        bytesMem s3.hints_ptr hintsBs ⋆ R)
    have hm3_at : (Eq ((toCecCtx s3).At s0.work_base) ⋆ R3_tail) m3 := by
      have h3wb : s3.work_base = s0.work_base := by rw [hs3_eq_s]
      rw [← h3wb]
      unfold coneSatMem at hm3_s3
      rw [cecCtxMem_eq_At] at hm3_s3
      exact sep_cast hm3_s3 (by dsimp only [R3_tail]; ac_rfl)
    clear hm3_s3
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
        have hmod4 : CecModelInv s4 b3 orig ng1 outs :=
          cecModelInv_after_outOk hmod3 hs4_eq
        have hsok4 : SubstOk orig ng1 (b3.sub.map UInt32.ofBitVec).toArray
            s4.cur.toNat := hsok3
        have hstr4 : StreamReadable s4.hints_ptr s4.hints_pos s4.hints_end
            hintsBs := hstr3
        have hm4_ret : (cecArenaMem s4 b3 ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m4 := by
          rw [toCecCtx_set_out_ok] at hm4
          have hm4' : (cecCtxMem s4.work_base s4 ⋆ R3_tail) m4 := by
            rw [show s4.work_base = s0.work_base by rw [hs4_eq_s], cecCtxMem_eq_At]
            exact hm4
          have hm4_sat : (coneSatMem s4 b3.newW b3.n2l b3.l2n b3.cone b3.lits b3.dimBs ⋆
              (array (t := i32) s4.ht b3.ht ⋆ array (t := i32) s4.subst b3.sub ⋆
                array64 s4.out_pairs b3.outW ⋆ array64 s4.orig_aig b3.origW ⋆
                bytesMem (s4.subst + BitVec.ofNat 64 (4 * s4.orig_len.toNat)) b3.subPad ⋆
                (bytesMem s4.hints_ptr hintsBs ⋆ R))) m4 := by
            unfold coneSatMem
            exact sep_cast hm4' (by dsimp only [R3_tail, s4, b3]; ac_rfl)
          have h_ar := (congrFun (arena_coneSat_frame s4 b3
            (bytesMem s4.hints_ptr hintsBs ⋆ R)) m4).mpr hm4_sat
          rw [show s4.hints_ptr = s0.hints_ptr by rw [hs4_eq_s], ← sep_assoc] at h_ar
          exact h_ar
        have hmeq : MiterEquiv ⟨orig, outs⟩ :=
          fold_refute_miter_equiv hmod0.2.1 hmod0.2.2.2.2.2.1 hsok0
            hcur0 hacc_eval (href_ok (by exact hokRef_t))
        have hcb4 : ConeBufValid s4.n_pi.toNat s4.new_len.toNat nCone.toNat b3.cone := by
          have h4npi : s4.n_pi = s2.n_pi := by rw [hs4_eq, hs3_eq]
          have h4nl : s4.new_len = s2.new_len := by rw [hs4_eq, hs3_eq]
          rw [h4npi, h4nl]; exact hcbv2
        exact hQ true s4 b3 ng1 m4 hmod4 hsok4 hstr4 hs4_eq_s hm4_ret
          (fun _ => ⟨hcur0, hout0, hcex0, rfl, hcb4, hmeq⟩)
          (fun h => False.elim (Bool.noConfusion h))
  · intro _
    apply C0HeadStep.head_wp_ret rfl
    have hm3_ret : (cecArenaMem s3 b3 ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m3 := by
      have hm3_s3' : (coneSatMem s3 b3.newW b3.n2l b3.l2n b3.cone b3.lits b3.dimBs ⋆
          (array (t := i32) s3.ht b3.ht ⋆ array (t := i32) s3.subst b3.sub ⋆
            array64 s3.out_pairs b3.outW ⋆ array64 s3.orig_aig b3.origW ⋆
            bytesMem (s3.subst + BitVec.ofNat 64 (4 * s3.orig_len.toNat)) b3.subPad ⋆
            (bytesMem s3.hints_ptr hintsBs ⋆ R))) m3 :=
        sep_cast hm3_s3 (by ac_rfl)
      have h_ar := (congrFun (arena_coneSat_frame s3 b3
        (bytesMem s3.hints_ptr hintsBs ⋆ R)) m3).mpr hm3_s3'
      rw [show s3.hints_ptr = s0.hints_ptr by rw [hs3_eq_s], ← sep_assoc] at h_ar
      exact h_ar
    exact hQ false s3 b3 ng1 m3 hmod3 hsok3 hstr3 hs3_eq_s hm3_ret
      (fun h => False.elim (Bool.noConfusion h))
      (fun _ => by rw [hs3_eq, hs2_outok])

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
    wp Γ Q X
      (Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool,
          args := (Arg.var acc, Arg.imm (t := i32) 4294967295, ()) }
        fun p_9 => Expr.jnz (Arg.var (t := Ty.bool) p_9.1)
          (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ()))
          (Expr.call (as := [i64, i32]) (bs := [Ty.bool]) "cec_read_cone"
            (Arg.var s0.work_base, Arg.var nCone, ()) fun p_10 =>
            Expr.jnz (Arg.var (t := Ty.bool) p_10.1)
              (Expr.call (as := [i64, i32, i32, i32, i64]) (bs := [Ty.bool]) "cec_cone_refute"
                (Arg.var s0.work_base, Arg.var acc, Arg.imm (t := i32) 0, Arg.var nCone,
                  Arg.imm (t := i64) 16384, ())
                fun p_11 =>
                  Expr.jnz (Arg.var (t := Ty.bool) p_11.1)
                    (Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var s0.work_base, Arg.imm (t := i64) 232, ()) }
                      fun p =>
                      Expr.store (t := i32) (Arg.imm (t := i32) 1) (Arg.var p.1)
                        (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) true, ())))
                    (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ())))
              (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ()))))
      m1 := by
  have hs1_outok : s1.out_ok = s0.out_ok := by rw [hs1_eq]
  have hs1_wb : s1.work_base = s0.work_base := by rw [hs1_eq]
  sym =>
    fsteps
    · tactic =>
        have hm1_ret : (cecArenaMem s1 b1 ⋆ bytesMem s0.hints_ptr hintsBs ⋆ R) m1 := by
          have h := (congrFun (arena_fold_frame s1 b1 (bytesMem s1.hints_ptr hintsBs ⋆ R))
            m1).mpr hm1
          rw [show s1.hints_ptr = s0.hints_ptr by rw [hs1_eq], ← sep_assoc] at h
          exact h
        exact hQ false s1 b1 ng1 m1 hmod1 hsok1 hstr1
          (by rw [hs1_eq]) hm1_ret (fun h => False.elim (Bool.noConfusion h))
          (fun _ => hs1_outok)
    · tactic =>
        have hacc_ne : acc ≠ cecNone32 := ‹¬acc = 4294967295›
        obtain ⟨_, hacc_eval⟩ := hacc_ok hacc_ne
        have hm1' : (cecCtxMem s1.work_base s1 ⋆ array64 s1.new_aig b1.newW ⋆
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
              bytesMem s1.hints_ptr hintsBs ⋆ R)) m1 :=
          sep_cast hm1 (by ac_rfl)
        have hrc_pre := (congrFun (fold_readCone_frame s1 b1.newW b1.ht b1 hintsBs R) m1).mp hm1'
        rw [hs1_wb] at hrc_pre
        clear hm1 hm1'
        c0_call hReadCone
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
        apply C0HeadStep.head_wp_jnz rfl
        · intro hokRc_t
          obtain ⟨hpos2, hs2_eq, hread2⟩ := hrc_ok hokRc_t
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
          have hm2_s2 : (cecCtxMem s2.work_base s2 ⋆ array (t := i32) s2.cone_buf cone2 ⋆
              bytesMem s2.hints_ptr hintsBs ⋆
              (array64 s2.new_aig b1.newW ⋆ array (t := i32) s2.ht b1.ht ⋆
                array (t := i32) s2.subst b2.sub ⋆ array64 s2.out_pairs b2.outW ⋆
                array64 s2.orig_aig b2.origW ⋆
                bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
                array (t := i32) s2.node_to_local b2.n2l ⋆
                array (t := i32) s2.local_to_node b2.l2n ⋆
                array (t := i32) s2.lits_buf b2.lits ⋆ bytesMem s2.dimacs_buf b2.dimBs ⋆
                cecSubWorkMem s2.sub_work (s2.work_end.toNat - s2.sub_work.toNat)
                  (s2.kitten_ok != 0#32) s2.kissat_hdr s2.kitten_max_v.toNat ⋆ R)) m2 := by
            rw [show s2.work_base = s0.work_base by rw [hs2_eq', hs1_wb],
              show s2.cone_buf = s1.cone_buf by rw [hs2_eq'],
              show s2.hints_ptr = s1.hints_ptr by rw [hs2_eq'],
              show s2.new_aig = s1.new_aig by rw [hs2_eq'],
              show s2.ht = s1.ht by rw [hs2_eq'],
              show s2.subst = s1.subst by rw [hs2_eq'],
              show s2.out_pairs = s1.out_pairs by rw [hs2_eq'],
              show s2.orig_aig = s1.orig_aig by rw [hs2_eq'],
              show s2.orig_len = s1.orig_len by rw [hs2_eq'],
              show s2.node_to_local = s1.node_to_local by rw [hs2_eq'],
              show s2.local_to_node = s1.local_to_node by rw [hs2_eq'],
              show s2.lits_buf = s1.lits_buf by rw [hs2_eq'],
              show s2.dimacs_buf = s1.dimacs_buf by rw [hs2_eq'],
              show s2.sub_work = s1.sub_work by rw [hs2_eq'],
              show s2.work_end = s1.work_end by rw [hs2_eq'],
              show s2.kitten_ok = s1.kitten_ok by rw [hs2_eq'],
              show s2.kissat_hdr = s1.kissat_hdr by rw [hs2_eq'],
              show s2.kitten_max_v = s1.kitten_max_v by rw [hs2_eq']]
            exact hm2
          have href_pre := (congrFun (readCone_coneSat_frame s2 b1.newW b1.ht cone2 b2
            hintsBs R) m2).mp hm2_s2
          have hcbv2 : ConeBufValid s2.n_pi.toNat s2.new_len.toNat nCone.toNat cone2 := by
            rw [hs2_eq']; exact hread2.2.2.1
          exact check_output_post_readCone_wp Γ hRefute nCone acc s0 s2 b0 b2 orig ng0 ng1
            outs hintsBs R m2 Q X hmod0 hsok0 hcur0 hout0 hcex0 hacc_eval hmod2 hsok2 hstr2
            hs2_eq_s hs2_outok hcbv2 href_pre hQ
        · intro hokRc_f
          apply C0HeadStep.head_wp_ret rfl
          obtain ⟨hs2_eq, hlo, hhi⟩ := hrc_fail hokRc_f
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
            have hm2_s2 : (cecCtxMem s2.work_base s2 ⋆ array (t := i32) s2.cone_buf cone2 ⋆
                bytesMem s2.hints_ptr hintsBs ⋆
                (array64 s2.new_aig b1.newW ⋆ array (t := i32) s2.ht b1.ht ⋆
                  array (t := i32) s2.subst b2.sub ⋆ array64 s2.out_pairs b2.outW ⋆
                  array64 s2.orig_aig b2.origW ⋆
                  bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
                  array (t := i32) s2.node_to_local b2.n2l ⋆
                  array (t := i32) s2.local_to_node b2.l2n ⋆
                  array (t := i32) s2.lits_buf b2.lits ⋆ bytesMem s2.dimacs_buf b2.dimBs ⋆
                  cecSubWorkMem s2.sub_work (s2.work_end.toNat - s2.sub_work.toNat)
                    (s2.kitten_ok != 0#32) s2.kissat_hdr s2.kitten_max_v.toNat ⋆ R)) m2 := by
              rw [show s2.work_base = s0.work_base by rw [hs2_eq', hs1_wb],
                show s2.cone_buf = s1.cone_buf by rw [hs2_eq'],
                show s2.hints_ptr = s1.hints_ptr by rw [hs2_eq'],
                show s2.new_aig = s1.new_aig by rw [hs2_eq'],
                show s2.ht = s1.ht by rw [hs2_eq'],
                show s2.subst = s1.subst by rw [hs2_eq'],
                show s2.out_pairs = s1.out_pairs by rw [hs2_eq'],
                show s2.orig_aig = s1.orig_aig by rw [hs2_eq'],
                show s2.orig_len = s1.orig_len by rw [hs2_eq'],
                show s2.node_to_local = s1.node_to_local by rw [hs2_eq'],
                show s2.local_to_node = s1.local_to_node by rw [hs2_eq'],
                show s2.lits_buf = s1.lits_buf by rw [hs2_eq'],
                show s2.dimacs_buf = s1.dimacs_buf by rw [hs2_eq'],
                show s2.sub_work = s1.sub_work by rw [hs2_eq'],
                show s2.work_end = s1.work_end by rw [hs2_eq'],
                show s2.kitten_ok = s1.kitten_ok by rw [hs2_eq'],
                show s2.kissat_hdr = s1.kissat_hdr by rw [hs2_eq'],
                show s2.kitten_max_v = s1.kitten_max_v by rw [hs2_eq']]
              exact hm2
            have hm2_sat := (congrFun (readCone_coneSat_frame s2 b1.newW b1.ht cone2 b2
              hintsBs R) m2).mp hm2_s2
            have hm2_sat' : (coneSatMem s2 b2.newW b2.n2l b2.l2n b2.cone b2.lits b2.dimBs ⋆
                (array (t := i32) s2.ht b2.ht ⋆ array (t := i32) s2.subst b2.sub ⋆
                  array64 s2.out_pairs b2.outW ⋆ array64 s2.orig_aig b2.origW ⋆
                  bytesMem (s2.subst + BitVec.ofNat 64 (4 * s2.orig_len.toNat)) b2.subPad ⋆
                  (bytesMem s2.hints_ptr hintsBs ⋆ R))) m2 :=
              sep_cast hm2_sat (by ac_rfl)
            have h_ar := (congrFun (arena_coneSat_frame s2 b2
              (bytesMem s2.hints_ptr hintsBs ⋆ R)) m2).mpr hm2_sat'
            rw [show s2.hints_ptr = s0.hints_ptr by rw [hs2_eq_s], ← sep_assoc] at h_ar
            exact h_ar
          exact hQ false s2 b2 ng1 m2 hmod2 hsok2 hstr2 hs2_eq_s hm2_ret
            (fun h => False.elim (Bool.noConfusion h))
            (fun _ => by rw [hs2_eq', hs1_outok])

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
    exact sep_cast hm' (by dsimp only [Rctx]; ac_rfl)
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
        have hm' : (cecArenaMem s b ⋆ (bytesMem s.hints_ptr hintsBs ⋆ R)) m := by
          rw [← sep_assoc]; exact hm
        have hfold_pre := (congrFun (arena_fold_frame s b (bytesMem s.hints_ptr hintsBs ⋆ R)) m).mp
          hm'
        clear hm hm' hm_at Rctx
        c0_call hFold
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
          rw [hcur1]
          exact substOk_ngExtends haig1.1 hng_ext hsok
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
          have hs1_wb : s1.work_base = s.work_base := by rw [hs1_eq]
          have hs1_orig : s1.orig_aig = s.orig_aig := by rw [hs1_eq]
          have hs1_new : s1.new_aig = s.new_aig := by rw [hs1_eq]
          have hs1_sub : s1.subst = s.subst := by rw [hs1_eq]
          have hs1_origlen : s1.orig_len = s.orig_len := by rw [hs1_eq]
          have hs1_ht : s1.ht = s.ht := by rw [hs1_eq]
          have hs1_out : s1.out_pairs = s.out_pairs := by rw [hs1_eq]
          have hs1_n2l : s1.node_to_local = s.node_to_local := by rw [hs1_eq]
          have hs1_l2n : s1.local_to_node = s.local_to_node := by rw [hs1_eq]
          have hs1_cb : s1.cone_buf = s.cone_buf := by rw [hs1_eq]
          have hs1_lb : s1.lits_buf = s.lits_buf := by rw [hs1_eq]
          have hs1_db : s1.dimacs_buf = s.dimacs_buf := by rw [hs1_eq]
          have hs1_sw : s1.sub_work = s.sub_work := by rw [hs1_eq]
          have hs1_we : s1.work_end = s.work_end := by rw [hs1_eq]
          have hs1_kok : s1.kitten_ok = s.kitten_ok := by rw [hs1_eq]
          have hs1_khdr : s1.kissat_hdr = s.kissat_hdr := by rw [hs1_eq]
          have hs1_kmv : s1.kitten_max_v = s.kitten_max_v := by rw [hs1_eq]
          have hs1_hp : s1.hints_ptr = s.hints_ptr := by rw [hs1_eq]
          rw [hs1_wb, hs1_orig, hs1_new, hs1_sub, hs1_origlen, hs1_ht, hs1_out, hs1_n2l,
            hs1_l2n, hs1_cb, hs1_lb, hs1_db, hs1_sw, hs1_we, hs1_kok, hs1_khdr, hs1_kmv,
            hs1_hp]
          exact hm1
        clear hm1
        have haig1_len : s1.new_len.toNat ≤ b1.cone.length := by
          rcases hmod1.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, hcl, _, _⟩
          rw [hcl]; exact haig1.2.2.2.1
        exact check_output_post_fold_wp Γ hReadCone hRefute nCone acc s s1 b b1 orig ng ng1
          outs hintsBs R m1 Q X hmod hsok ‹s.cur = s.orig_len› ‹s.out_ok = 0#32›
          ‹s.cex_found = 0#32› hmod1 hsok1 hstr1 hs1_eq haig1_len hacc_ok hm1_s1 hQ
