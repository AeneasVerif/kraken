/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_enqueue_var
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# FrameCalc WP Proof of `kissat_congruence_enqueue_var`
(`Proofs.Congruence.kissat_congruence_enqueue_var`)

Certifies `Src.Congruence.kissat_congruence_enqueue_var` against canonical
`Spec.Congruence.congEnqVarSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

private theorem ev_arrSet_eq (h : FullHdr) (vs : ArrVals) :
    ArrSet h congEnqVarArrs vs = array (t := i32) h.scratch_buf vs.scratch_buf := by
  simp only [congEnqVarArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]

private theorem ev_ctrl_some {scr : List (BitVec 32)} {idx : Nat} {val : BitVec 32}
    (hlt : idx < scr.length) (heq : scr[idx]?.getD 0#32 = val) :
    scr[idx]? = some val := by
  rw [List.getElem?_eq_getElem hlt] at heq ⊢
  simp only [Option.getD_some] at heq
  rw [heq]

private theorem ev_idx_eq (h : FullHdr) (ctrl_off : BitVec 64) (k : Nat)
    (hlt : ctrl_off.toNat + k < h.scratch_cap.toNat) (hbd : h.scratch_cap.toNat < 2 ^ 28) :
    ((ctrl_off + BitVec.ofNat 64 k) * 4#64).toNat / 4 = ctrl_off.toNat + k := by
  have hk : k < 2 ^ 64 := by omega
  have hsum : (ctrl_off + BitVec.ofNat 64 k).toNat = ctrl_off.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_mul, hsum]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ev_idx0_eq (h : FullHdr) (ctrl_off : BitVec 64)
    (hlt : ctrl_off.toNat < h.scratch_cap.toNat) (hbd : h.scratch_cap.toNat < 2 ^ 28) :
    (ctrl_off * 4#64).toNat / 4 = ctrl_off.toNat := by
  have h1 := ev_idx_eq h ctrl_off 0 hlt hbd
  simpa using h1

private theorem ev_idx_raw_eq (x k : Nat) (hx : x + k < 2 ^ 28) :
    (x + k) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x + k := by
  omega

private theorem ev_idx0_raw_eq (x : Nat) (hx : x < 2 ^ 28) :
    x * (4 % 2 ^ 64) % 2 ^ 64 / 4 = x := by
  omega

private theorem ev_add_mul_div4 (a : Nat) (b : BitVec 32) (hab : a + b.toNat < 2 ^ 28) :
    ((BitVec.setWidth 64 (BitVec.ofNat 32 a) + BitVec.setWidth 64 b) * 4#64).toNat / 4 =
      a + b.toNat := by
  have ha : (BitVec.setWidth 64 (BitVec.ofNat 32 a) + BitVec.setWidth 64 b).toNat =
      a + b.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_mul, ha]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem ev_ring_ne {a k c m : Nat} (hkc : k < c) (hcm : c < m) :
    (a + k) % m ≠ (a + c) % m := by
  intro heq
  have hm : 0 < m := by omega
  have hr : (a + k) % m < m := Nat.mod_lt _ hm
  have h2 : ((a + k) % m + (c - k)) % m = (a + k) % m := by
    rw [Nat.mod_add_mod, show a + k + (c - k) = a + c by omega, heq]
  by_cases hlt : (a + k) % m + (c - k) < m
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · have hsub : (a + k) % m + (c - k) = ((a + k) % m + (c - k) - m) + m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
    omega

private def EnqPostPred (h : FullHdr) (vs : ArrVals) (hp ctrl_off : BitVec 64)
    (g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat) (R : Mem 64 → Prop) :
    Mem 64 → Prop := fun m' =>
  ∃ scr' : List (BitVec 32),
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz ∧
    scr'[ctrl_off.toNat]? = some (BitVec.ofNat 32 occ_bkt) ∧
    scr'[ctrl_off.toNat + 1]? = some (BitVec.ofNat 32 bkt_off) ∧
    scr'[ctrl_off.toNat + 2]? = some (BitVec.ofNat 32 inq_off) ∧
    scr'[ctrl_off.toNat + 3]? = some (BitVec.ofNat 32 q_off) ∧
    scr'[ctrl_off.toNat + 4]? = vs.scratch_buf[ctrl_off.toNat + 4]? ∧
    scr'[ctrl_off.toNat + 6]? = some (BitVec.ofNat 32 ht_off) ∧
    scr'[ctrl_off.toNat + 7]? = some (BitVec.ofNat 32 ht_sz) ∧
    scr'[ctrl_off.toNat + 8]? = vs.scratch_buf[ctrl_off.toNat + 8]? ∧
    scr'[ctrl_off.toNat + 9]? = some (BitVec.ofNat 32 tail_off) ∧
    scr'[ctrl_off.toNat + 10]? = vs.scratch_buf[ctrl_off.toNat + 10]? ∧
    scr'[ctrl_off.toNat + 11]? = vs.scratch_buf[ctrl_off.toNat + 11]? ∧
    (∀ idx, idx ≠ ctrl_off.toNat + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr'[idx]? = vs.scratch_buf[idx]?) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m'

private theorem ev_post_same {h : FullHdr} {vs : ArrVals} {hp ctrl_off : BitVec 64}
    {g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hlay : CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m) :
    EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz R m := by
  have hlay_orig := hlay
  rcases hlay with ⟨_, _, hc12, _, _, h0, h1, h2, h3, h6, h7, h9, _⟩
  exact ⟨vs.scratch_buf, hscr_len, hlay_orig,
    ev_ctrl_some (by omega) h0, ev_ctrl_some (by omega) h1,
    ev_ctrl_some (by omega) h2, ev_ctrl_some (by omega) h3, rfl,
    ev_ctrl_some (by omega) h6, ev_ctrl_some (by omega) h7, rfl,
    ev_ctrl_some (by omega) h9, rfl, rfl, fun _ _ _ _ => rfl, hm⟩

private theorem ev_post_updated {h : FullHdr} {vs : ArrVals} {hp ctrl_off : BitVec 64}
    {g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat} {R : Mem 64 → Prop}
    {m3 : Mem 64} {i1 i2 i3 : Nat} {new_w lit cnt32 head32 : BitVec 32}
    {scr1 scr2 scr3 : List (BitVec 32)}
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hlay0 : CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat) (hcnt_lt : cnt32.toNat < occ_bkt)
    (hi1_lt : i1 < inq_off + congInqWords h.cur_vars.toNat)
    (hi1_ge : inq_off ≤ i1)
    (hi2_eq : i2 = q_off + (head32.toNat + cnt32.toNat) % occ_bkt)
    (hi3_eq : i3 = ctrl_off.toNat + 5)
    (hhead_eq : (vs.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32).toNat = head32.toNat)
    (hcnt_eq : (vs.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat = cnt32.toNat)
    (hscr1_eq : scr1 = vs.scratch_buf.set i1 new_w)
    (hscr2_eq : scr2 = scr1.set i2 lit)
    (hscr3_eq : scr3 = scr2.set i3 (cnt32 + 1#32))
    (hscr1_len : scr1.length = vs.scratch_buf.length)
    (hscr2_len : scr2.length = scr1.length)
    (hscr3_len : scr3.length = scr2.length)
    (hm3 : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr3 ⋆ R)) m3) :
    EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz R
      m3 := by
  have hlay_orig := hlay0
  rcases hlay0 with ⟨_, _, hc12, _, _, h0, h1, h2, h3, h6, h7, h9, hocc_pos, _, hp2, _, hc_q,
    hq_inq, hinq_tail, htail_bkt, hbkt_ht, hht_sc, _, _, hq_elts⟩
  have hslot_lt := Nat.mod_lt (head32.toNat + cnt32.toNat) hocc_pos
  have hi1_len : i1 < vs.scratch_buf.length := by omega
  have hi2_len : i2 < scr1.length := by omega
  have hi3_len : i3 < scr2.length := by omega
  have hlen3 : scr3.length = h.scratch_cap.toNat := by omega
  have hget_other : ∀ idx, idx ≠ i1 → idx ≠ i2 → idx ≠ i3 → scr3[idx]? = vs.scratch_buf[idx]? := by
    intro idx hn1 hn2 hn3
    rw [hscr3_eq, List.getElem?_set_ne (Ne.symm hn3),
      hscr2_eq, List.getElem?_set_ne (Ne.symm hn2),
      hscr1_eq, List.getElem?_set_ne (Ne.symm hn1)]
  have hrest : ∀ idx, idx ≠ ctrl_off.toNat + 5 →
      ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
      ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords h.cur_vars.toNat) →
      scr3[idx]? = vs.scratch_buf[idx]? := by
    intro idx hn5 hnq hninq
    apply hget_other
    · intro he; apply hninq; subst he; omega
    · intro he; apply hnq; subst he; rw [hi2_eq]; omega
    · rwa [hi3_eq]
  have hctrl_pres : ∀ i, i < 12 → i ≠ 5 →
      scr3[ctrl_off.toNat + i]? = vs.scratch_buf[ctrl_off.toNat + i]? := fun i hi hne5 =>
    hrest (ctrl_off.toNat + i) (by omega) (by omega) (by omega)
  have hcnt_new : scr3[ctrl_off.toNat + 5]?.getD 0#32 = cnt32 + 1#32 := by
    rw [← hi3_eq, hscr3_eq, List.getElem?_set_self hi3_len]; rfl
  have hcnt_nat : (scr3[ctrl_off.toNat + 5]?.getD 0#32).toNat = cnt32.toNat + 1 := by
    unfold congOccBktMax at hlay_orig
    have hocc_bd : occ_bkt ≤ 4194304 := hlay_orig.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hcnt_new, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hhead_nat : (scr3[ctrl_off.toNat + 4]?.getD 0#32).toNat = head32.toNat := by
    rw [hctrl_pres 4 (by omega) (by omega)]
    exact hhead_eq
  have hlay3 : CongCtrlLayout h scr3 g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz := by
    refine congCtrlLayout_same_tail hlay_orig (by omega) (by omega) hctrl_pres ?_
    intro k hk
    rw [hcnt_nat] at hk
    rw [hhead_nat]
    by_cases hkc : k = cnt32.toNat
    · subst hkc
      have hidx_eq : q_off + (head32.toNat + cnt32.toNat) % occ_bkt = i2 := hi2_eq.symm
      rw [hidx_eq, hscr3_eq, List.getElem?_set_ne (by omega : i3 ≠ i2),
        hscr2_eq, List.getElem?_set_self hi2_len]
      exact hlit_lt
    · have hklt : k < cnt32.toNat := by omega
      have hne_mod := ev_ring_ne (a := head32.toNat) hklt hcnt_lt
      have hne2 : q_off + (head32.toNat + k) % occ_bkt ≠ i2 := by
        rw [hi2_eq]; intro he; exact hne_mod (by omega)
      have _ := Nat.mod_lt (head32.toNat + k) hocc_pos
      have hne1 : q_off + (head32.toNat + k) % occ_bkt ≠ i1 := by omega
      have hne3 : q_off + (head32.toNat + k) % occ_bkt ≠ i3 := by
        rw [hi3_eq]; omega
      rw [hget_other _ hne1 hne2 hne3]
      have hq_k := hq_elts k (by omega)
      have hq_k' : (vs.scratch_buf[q_off + (head32.toNat + k) % occ_bkt]?.getD 0#32).toNat <
          2 * h.cur_vars.toNat := by
        rwa [← hhead_eq]
      exact hq_k'
  have hp0 := hctrl_pres 0 (by omega) (by omega)
  rw [Nat.add_zero] at hp0
  refine ⟨scr3, hlen3, hlay3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrest, ?_⟩
  · exact ev_ctrl_some (by omega) (by rw [hp0]; exact h0)
  · exact ev_ctrl_some (by omega) (by rw [hctrl_pres 1 (by omega) (by omega)]; exact h1)
  · exact ev_ctrl_some (by omega) (by rw [hctrl_pres 2 (by omega) (by omega)]; exact h2)
  · exact ev_ctrl_some (by omega) (by rw [hctrl_pres 3 (by omega) (by omega)]; exact h3)
  · exact hctrl_pres 4 (by omega) (by omega)
  · exact ev_ctrl_some (by omega) (by rw [hctrl_pres 6 (by omega) (by omega)]; exact h6)
  · exact ev_ctrl_some (by omega) (by rw [hctrl_pres 7 (by omega) (by omega)]; exact h7)
  · exact hctrl_pres 8 (by omega) (by omega)
  · exact ev_ctrl_some (by omega) (by rw [hctrl_pres 9 (by omega) (by omega)]; exact h9)
  · exact hctrl_pres 10 (by omega) (by omega)
  · exact hctrl_pres 11 (by omega) (by omega)
  · simpa only [sep_assoc] using hm3

private theorem ev_stores_step (Γ : Env) (Q : Post []) (X : XPost)
    (hp ctrl_off : BitVec 64) (lit new_w : BitVec 32)
    {h : FullHdr} {vs : ArrVals} {g_len occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64} {i1 : Nat} {scr1 : List (BitVec 32)}
    (hsc_bd : h.scratch_cap.toNat < 2 ^ 28)
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hlay0 : CongCtrlLayout h vs.scratch_buf g_len ctrl_off.toNat occ_bkt bkt_off tail_off inq_off
      q_off ht_off ht_sz)
    (h0_lt : (ctrl_off * 4#64).toNat / 4 < vs.scratch_buf.length)
    (h3_lt : ((ctrl_off + 3#64) * 4#64).toNat / 4 < vs.scratch_buf.length)
    (h4_lt : ((ctrl_off + 4#64) * 4#64).toNat / 4 < vs.scratch_buf.length)
    (h5_lt : ((ctrl_off + 5#64) * 4#64).toNat / 4 < vs.scratch_buf.length)
    (h0_val : vs.scratch_buf[(ctrl_off * 4#64).toNat / 4] = BitVec.ofNat 32 occ_bkt)
    (h3_val : vs.scratch_buf[((ctrl_off + 3#64) * 4#64).toNat / 4] = BitVec.ofNat 32 q_off)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hi1_ge : inq_off ≤ i1)
    (hi1_lt : i1 < inq_off + congInqWords h.cur_vars.toNat)
    (hscr1_eq : scr1 = vs.scratch_buf.set i1 new_w)
    (hscr1_len : scr1.length = vs.scratch_buf.length)
    (hcnt_lt : (vs.scratch_buf[((ctrl_off + 5#64) * 4#64).toNat / 4]).toNat < occ_bkt)
    (hm1 : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr1 ⋆ R)) m1)
    (J_2 : Cont []) (hJ2 : ∀ m', EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off
      inq_off q_off ht_off ht_sz R m' → J_2 PUnit.unit m') :
    wp Γ Q X
      (Expr.store
        (Arg.var (t := i32) lit)
        (Arg.var (h.scratch_buf +
          (BitVec.setWidth 64 vs.scratch_buf[((ctrl_off + 3#64) * 4#64).toNat / 4] +
            BitVec.setWidth 64
              ((vs.scratch_buf[((ctrl_off + 4#64) * 4#64).toNat / 4] +
                vs.scratch_buf[((ctrl_off + 5#64) * 4#64).toNat / 4]) &&&
                (vs.scratch_buf[(ctrl_off * 4#64).toNat / 4] - 1#32))) * 4#64))
        (Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var ctrl_off, Arg.imm 5#64, PUnit.unit) }
          fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.fst, Arg.imm 4#64, PUnit.unit) }
            fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var h.scratch_buf, Arg.var p.fst, PUnit.unit) }
              fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var vs.scratch_buf[((ctrl_off + 5#64) * 4#64).toNat / 4],
                    Arg.imm 1#32, PUnit.unit) }
                fun p_1 => Expr.store (Arg.var p_1.fst) (Arg.var p.fst)
                  (Expr.jump J_2 PUnit.unit))) m1 := by
  have hlay_cp := hlay0
  rcases hlay_cp with ⟨_, _, hc12, _, _, _, _, _, _, _, _, _, hocc_pos, hocc_le, hp2, _, hc_q,
    hq_inq, hinq_tail, htail_bkt, hbkt_ht, hht_sc, _, _, _⟩
  unfold congOccBktMax at hocc_le
  let head32 := vs.scratch_buf[((ctrl_off + 4#64) * 4#64).toNat / 4]
  let cnt32 := vs.scratch_buf[((ctrl_off + 5#64) * 4#64).toNat / 4]
  let slot := (head32 + cnt32) &&& (vs.scratch_buf[(ctrl_off * 4#64).toNat / 4] - 1#32)
  have hslot_lt : slot.toNat < occ_bkt := by
    dsimp only [slot]
    rw [h0_val, cong_and_sub1_u32_eq_mod hp2]
    exact Nat.mod_lt _ hocc_pos
  have hq_vlen :
      ((BitVec.setWidth 64 vs.scratch_buf[((ctrl_off + 3#64) * 4#64).toNat / 4] +
        BitVec.setWidth 64 slot) * 4#64).toNat / 4 < scr1.length := by
    rw [hscr1_len, h3_val, ev_add_mul_div4 _ _ (by omega)]; omega
  have hhead_eq : (vs.scratch_buf[ctrl_off.toNat + 4]?.getD 0#32).toNat = head32.toNat := by
    dsimp only [head32]
    rw [← ev_idx_eq h ctrl_off 4 (by omega) hsc_bd, List.getElem?_eq_getElem h4_lt,
      Option.getD_some]
  have hcnt_eq : (vs.scratch_buf[ctrl_off.toNat + 5]?.getD 0#32).toNat = cnt32.toNat := by
    dsimp only [cnt32]
    rw [← ev_idx_eq h ctrl_off 5 (by omega) hsc_bd, List.getElem?_eq_getElem h5_lt,
      Option.getD_some]
  have hslot_eq : slot.toNat = (head32.toNat + cnt32.toNat) % occ_bkt := by
    dsimp only [slot]
    rw [h0_val, cong_and_sub1_u32_eq_mod hp2, BitVec.toNat_add,
      Nat.mod_eq_of_lt (by omega : head32.toNat + cnt32.toNat < 2 ^ 32)]
  have hi2_eq : ((BitVec.setWidth 64 vs.scratch_buf[((ctrl_off + 3#64) * 4#64).toNat / 4] +
      BitVec.setWidth 64 slot) * 4#64).toNat / 4 =
      q_off + (head32.toNat + cnt32.toNat) % occ_bkt := by
    rw [h3_val, ev_add_mul_div4 _ _ (by omega), hslot_eq]
  have hi3_eq : ((ctrl_off + 5#64) * 4#64).toNat / 4 = ctrl_off.toNat + 5 :=
    ev_idx_eq h ctrl_off 5 (by omega) hsc_bd
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m2 scr2 hscr2_eq hscr2_len hm2 m3 scr3 hscr3_eq hscr3_len hm3
      exact ev_post_updated hscr_len hlay0 hlit_lt hcnt_lt hi1_lt hi1_ge hi2_eq hi3_eq
        hhead_eq hcnt_eq hscr1_eq hscr2_eq hscr3_eq hscr1_len hscr2_len hscr3_len
        (show (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf scr3 ⋆ R)) m3 from hm3)

/-- Canonical FrameCalc WP soundness proof for `kissat_congruence_enqueue_var`. -/
public theorem kissat_congruence_enqueue_var_wp (Γ : Env) :
    ∀ a m Q X, congEnqVarSpec a m Q X →
      Func.wp Γ kissat_congruence_enqueue_var_body a m Q X := by
  rintro ⟨hp, ctrl_off, lit, ⟨⟩⟩ m0 Q X
    ⟨h, vs, g_len, ht_off, ht_sz, R, hcv_bd, hsc_bd, hlen, hctx, hm0, hQ⟩
  unfold dimacsBound at hsc_bd
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have hret_same : ∀ m', (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆ R) m' →
      Q () m' := by
    intro m' hm'
    refine hQ vs.scratch_buf m' hscr_len hctx (fun _ => rfl) ?_ ?_
    · intro o bo to io qo hlay
      rcases hlay with ⟨_, _, hc12, _, _, h0, h1, h2, h3, h6, h7, h9, _⟩
      exact ⟨ev_ctrl_some (by omega) h0, ev_ctrl_some (by omega) h1,
        ev_ctrl_some (by omega) h2, ev_ctrl_some (by omega) h3, rfl,
        ev_ctrl_some (by omega) h6, ev_ctrl_some (by omega) h7, rfl,
        ev_ctrl_some (by omega) h9, rfl, rfl, fun _ _ _ _ => rfl⟩
    · rw [ev_arrSet_eq, show (vs.set .scratch_buf vs.scratch_buf).scratch_buf = vs.scratch_buf
        from rfl]
      exact hm'
  rw [ev_arrSet_eq] at hm0
  unfold Func.wp kissat_congruence_enqueue_var_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hret_same m0 hm0
    · ftactic => exact hret_same m0 hm0
    · ftactic => exact hret_same m0 hm0
    · ftactic =>
        have hlt_cap : ctrl_off.toNat < h.scratch_cap.toNat := by
          have hge : ¬ h.scratch_cap.toNat ≤ ctrl_off.toNat := by assumption
          omega
        rcases hctx with h0c | hcap | ⟨occ_bkt, bkt_off, tail_off, inq_off, q_off, hlay⟩
        · have hz : ctrl_off = 0#64 := BitVec.eq_of_toNat_eq h0c
          exact absurd hz (by assumption)
        · exact absurd hcap (by omega)
        have hlay0 := hlay
        rcases hlay with ⟨_, _, hc12, _, _, h0, _, h2, h3, _, _, _, hocc_pos, _, hp2, _, hc_q,
          hq_inq, hinq_tail, htail_bkt, hbkt_ht, hht_sc, _, _, _⟩
        have hidx0 : ctrl_off.toNat < vs.scratch_buf.length := by omega
        have hidx2 : ctrl_off.toNat + 2 < vs.scratch_buf.length := by omega
        have hidx3 : ctrl_off.toNat + 3 < vs.scratch_buf.length := by omega
        have hidx4 : ctrl_off.toNat + 4 < vs.scratch_buf.length := by omega
        have hidx5 : ctrl_off.toNat + 5 < vs.scratch_buf.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join0 (EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off
              q_off ht_off ht_sz R) ?_ ?_
            · rintro J_r m_r ⟨scr', hlen_r, hlay_r, hp0, hp1, hp2', hp3, hp4, hp6, hp7, hp8,
                hp9, hp10, hp11, hrest, hm_r⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine hQ scr' m_r hlen_r
                    (Or.inr (Or.inr ⟨occ_bkt, bkt_off, tail_off, inq_off, q_off, hlay_r⟩))
                    (fun hEq => absurd hEq (by omega)) ?_ ?_
                  · intro o bo to io qo hlay'
                    obtain ⟨ho, hbo, hto, hio, hqo, _, _⟩ :=
                      congCtrlLayout_unique hsc_bd hlay' hlay0
                    subst ho; subst hbo; subst hto; subst hio; subst hqo
                    exact ⟨hp0, hp1, hp2', hp3, hp4, hp6, hp7, hp8, hp9, hp10, hp11, hrest⟩
                  · rw [ev_arrSet_eq]; exact hm_r
            · intro J_r hJr
              have henq_same := ev_post_same hscr_len hlay0 hm0
              have hv_lt : (lit >>> (1 : Nat)).toNat < h.cur_vars.toNat := by
                have hge : ¬ h.cur_vars.toNat ≤ (lit >>> (1 : Nat)).toNat % 2 ^ 64 := by assumption
                have h32 : (lit >>> (1 : Nat)).toNat < 2 ^ 32 := (lit >>> (1 : Nat)).isLt
                omega
              have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
                have hv_lt' := hv_lt
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hv_lt'
                omega
              have hvw_lt : ((lit >>> (1 : Nat)) >>> (5 : Nat)).toNat <
                  congInqWords h.cur_vars.toNat := by
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
                  BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                unfold congInqWords
                omega
              have h0_lt : (ctrl_off * 4#64).toNat / 4 < vs.scratch_buf.length := by
                rw [ev_idx0_eq h ctrl_off hlt_cap hsc_bd]; exact hidx0
              have h2_lt : ((ctrl_off + 2#64) * 4#64).toNat / 4 < vs.scratch_buf.length := by
                rw [ev_idx_eq h ctrl_off 2 (by omega) hsc_bd]; exact hidx2
              have h3_lt : ((ctrl_off + 3#64) * 4#64).toNat / 4 < vs.scratch_buf.length := by
                rw [ev_idx_eq h ctrl_off 3 (by omega) hsc_bd]; exact hidx3
              have h4_lt : ((ctrl_off + 4#64) * 4#64).toNat / 4 < vs.scratch_buf.length := by
                rw [ev_idx_eq h ctrl_off 4 (by omega) hsc_bd]; exact hidx4
              have h5_lt : ((ctrl_off + 5#64) * 4#64).toNat / 4 < vs.scratch_buf.length := by
                rw [ev_idx_eq h ctrl_off 5 (by omega) hsc_bd]; exact hidx5
              have h0_val :
                  vs.scratch_buf[(ctrl_off * 4#64).toNat / 4] = BitVec.ofNat 32 occ_bkt := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem h0_lt]
                have := h0
                rw [List.getElem?_eq_getElem hidx0] at this
                simp only [Option.getD_some] at this
                rw [ev_idx0_eq h ctrl_off hlt_cap hsc_bd, List.getElem?_eq_getElem hidx0, this]
              have h2_val : vs.scratch_buf[((ctrl_off + 2#64) * 4#64).toNat / 4] =
                  BitVec.ofNat 32 inq_off := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem h2_lt]
                have := h2
                rw [List.getElem?_eq_getElem hidx2] at this
                simp only [Option.getD_some] at this
                rw [ev_idx_eq h ctrl_off 2 (by omega) hsc_bd, List.getElem?_eq_getElem hidx2, this]
              have h3_val : vs.scratch_buf[((ctrl_off + 3#64) * 4#64).toNat / 4] =
                  BitVec.ofNat 32 q_off := by
                rw [← Option.some_inj, ← List.getElem?_eq_getElem h3_lt]
                have := h3
                rw [List.getElem?_eq_getElem hidx3] at this
                simp only [Option.getD_some] at this
                rw [ev_idx_eq h ctrl_off 3 (by omega) hsc_bd, List.getElem?_eq_getElem hidx3, this]
              have hvw_scr : inq_off + ((lit >>> (1 : Nat)) >>> (5 : Nat)).toNat <
                  vs.scratch_buf.length := by omega
              have hvw_28 : inq_off + ((lit >>> (1 : Nat)) >>> (5 : Nat)).toNat < 2 ^ 28 :=
                Nat.lt_trans (hscr_len ▸ hvw_scr) hsc_bd
              have hc5_sc : ctrl_off.toNat + 5 < h.scratch_cap.toNat := hscr_len ▸ hidx5
              have hc5_28 : ctrl_off.toNat + 5 < 2 ^ 28 := Nat.lt_trans hc5_sc hsc_bd
              have hc0_28 : ctrl_off.toNat < 2 ^ 28 := Nat.lt_trans hlt_cap hsc_bd
              have hob_32 : occ_bkt < 2 ^ 32 := by omega
              have hinq_vlen :
                  ((BitVec.setWidth 64 vs.scratch_buf[((ctrl_off + 2#64) * 4#64).toNat / 4] +
                    BitVec.setWidth 64 ((lit >>> (1 : Nat)) >>> (5 : Nat))) * 4#64).toNat / 4 <
                    vs.scratch_buf.length := by
                rw [h2_val, ev_add_mul_div4 _ _ hvw_28]; exact hvw_scr
              sym =>
                fsteps_nogrp
                · ftactic =>
                    refine wp_join0
                      (EnqPostPred h vs hp ctrl_off g_len occ_bkt bkt_off tail_off inq_off q_off
                        ht_off ht_sz R) ?_ ?_
                    · rintro J_2 m_2 hm_2
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic => exact hm_2
                    · intro J_2 hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i m1 scr1 hscr1_eq hscr1_len hm1
                            clear hm0
                            dsimp only at hm1 ⊢
                            have hi1_eq :
                                ((BitVec.setWidth 64
                                    vs.scratch_buf[((ctrl_off + 2#64) * 4#64).toNat / 4] +
                                  BitVec.setWidth 64
                                    ((lit >>> (1 : Nat)) >>> (5 : Nat))) * 4#64).toNat / 4 =
                                inq_off + ((lit >>> (1 : Nat)) >>> (5 : Nat)).toNat := by
                              rw [h2_val, ev_add_mul_div4 _ _ hvw_28]
                            have h5_raw_lt :
                                (ctrl_off.toNat + 5) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
                                  vs.scratch_buf.length := by
                              rw [ev_idx_raw_eq ctrl_off.toNat 5 hc5_28]; exact hidx5
                            have h0_raw_lt :
                                ctrl_off.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 <
                                  vs.scratch_buf.length := by
                              rw [ev_idx0_raw_eq ctrl_off.toNat hc0_28]; exact hidx0
                            have h5_eq :
                                vs.scratch_buf[(ctrl_off.toNat + 5) % 2 ^ 64 * (4 % 2 ^ 64) %
                                  2 ^ 64 / 4] =
                                vs.scratch_buf[((ctrl_off + 5#64) * 4#64).toNat / 4] := by
                              rw [← Option.some_inj, ← List.getElem?_eq_getElem h5_raw_lt,
                                ← List.getElem?_eq_getElem h5_lt,
                                ev_idx_raw_eq ctrl_off.toNat 5 hc5_28,
                                ev_idx_eq h ctrl_off 5 hc5_sc hsc_bd]
                            have h0_eq :
                                vs.scratch_buf[ctrl_off.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4] =
                                vs.scratch_buf[(ctrl_off * 4#64).toNat / 4] := by
                              rw [← Option.some_inj, ← List.getElem?_eq_getElem h0_raw_lt,
                                ← List.getElem?_eq_getElem h0_lt,
                                ev_idx0_raw_eq ctrl_off.toNat hc0_28,
                                ev_idx0_eq h ctrl_off hlt_cap hsc_bd]
                            have hcnt_lt :
                                (vs.scratch_buf[((ctrl_off + 5#64) * 4#64).toNat / 4]).toNat <
                                  occ_bkt := by
                              have hc' :
                                  vs.scratch_buf[(ctrl_off.toNat + 5) % 2 ^ 64 * (4 % 2 ^ 64) %
                                    2 ^ 64 / 4].toNat <
                                  vs.scratch_buf[ctrl_off.toNat * (4 % 2 ^ 64) %
                                    2 ^ 64 / 4].toNat := by assumption
                              rw [h5_eq, h0_eq, h0_val, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt hob_32] at hc'
                              exact hc'
                            exact ev_stores_step Γ Q X hp ctrl_off lit _ hsc_bd hscr_len hlay0
                              h0_lt h3_lt h4_lt h5_lt h0_val h3_val hlit_lt
                              (hi1_eq ▸ Nat.le_add_right _ _)
                              (hi1_eq ▸ Nat.add_lt_add_left hvw_lt _)
                              hscr1_eq hscr1_len hcnt_lt hm1 J_2 hJ2
                        · ftactic => exact henq_same
                · ftactic => exact henq_same
