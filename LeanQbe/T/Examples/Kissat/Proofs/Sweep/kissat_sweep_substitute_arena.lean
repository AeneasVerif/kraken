/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SubstHelpers
public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPreludeSyntax
import LeanQbe.T.Examples.Kissat.Proofs.Lib.KissatBvKit

/-!
# WP Soundness Proof for `kissat_sweep_substitute_arena`
(`Proofs.Sweep.kissat_sweep_substitute_arena`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Forward

/-! ## 1. Pure `Nat` / `BitVec` Micro-Lemmas & Arena Pure Helpers -/

private theorem ar_bv32_add1 {x : BitVec 32} {n mv : Nat}
    (hx : x.toNat < n) (hn : n ≤ mv) (hmv : mv < 2 * dimacsBound) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hx hn) (Nat.lt_trans hmv (by decide)))
private theorem ar_bv64_addk {x : BitVec 64} {n cap : Nat} (k : Nat)
    (hx : x.toNat + k ≤ n) (hn : n ≤ cap) (hcap : cap < 2 * 2 ^ 28) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  have hk : k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left k x.toNat) (Nat.le_trans hx hn))
      (Nat.lt_trans hcap (by decide))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hx hn) (Nat.lt_trans hcap (by decide)))
private theorem ar_bv64_sub1 {x : BitVec 64} (h : 0 < x.toNat) : (x - 1#64).toNat = x.toNat - 1 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem ar_sub_lt_sub {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h1 h2) h1
private theorem ar_lit_lt {cr j sz len : Nat} (hj : j < sz) (hbd : cr + 3 + sz ≤ len) :
    cr + 3 + j < len := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (cr + 3)) hbd
private theorem ar_hdr_lt {cr a sz len : Nat} (ha : a < 3) (hbd : cr + 3 + sz ≤ len) :
    cr + a < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha cr) (Nat.le_trans (Nat.le_add_right _ sz) hbd)
private theorem ar_ne_hdr_lit {cr a j : Nat} (ha : a < 3) : cr + a ≠ cr + 3 + j :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha cr) (Nat.le_add_right _ j))
private theorem ar_ne_hdr_end {cr a sz : Nat} (ha : a < 3) (hsz : 1 ≤ sz) :
    cr + a ≠ cr + 3 + sz - 1 := by
  have hle : cr + 3 ≤ cr + 3 + sz - 1 := by rw [Nat.add_sub_assoc hsz]; exact Nat.le_add_right _ _
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha cr) hle)
private theorem ar_end_lt {cr sz len : Nat} (hsz : 1 ≤ sz) (hbd : cr + 3 + sz ≤ len) :
    cr + 3 + sz - 1 < len :=
  Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hsz (Nat.le_add_left _ _)) Nat.zero_lt_one) hbd
private theorem ar_lit_lt_end {cr j nsz sz : Nat} (hj : j < nsz) (hlt : nsz < sz) :
    cr + 3 + j < cr + 3 + sz - 1 := by
  rw [Nat.add_sub_assoc (Nat.lt_of_le_of_lt (Nat.zero_le nsz) hlt)]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt hlt)) (cr + 3)
private theorem ar_out_ne_hdr {i cr a sz : Nat} (hi : i < cr ∨ cr + 3 + sz ≤ i) (ha : a < 3) :
    cr + a ≠ i := by
  rcases hi with h | h
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right cr a))
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha cr)
      (Nat.le_trans (Nat.le_add_right _ sz) h))
private theorem ar_out_ne_end {i cr sz : Nat} (hi : i < cr ∨ cr + 3 + sz ≤ i) (hsz : 1 ≤ sz) :
    cr + 3 + sz - 1 ≠ i := by
  rcases hi with h | h
  · have hge : cr ≤ cr + 3 + sz - 1 := by
      rw [Nat.add_sub_assoc hsz]; exact Nat.le_trans (Nat.le_add_right cr 3) (Nat.le_add_right _ _)
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h hge)
  · exact Nat.ne_of_lt (ar_end_lt hsz h)
private theorem ar_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem ar_eq_of_div2_eq {a b : Nat} (h : a / 2 = b / 2) : a = b ∨ a = b ^^^ 1 := by
  have ha := (Nat.div_add_mod a 2).symm; have hb := (Nat.div_add_mod b 2).symm
  have hma : a % 2 < 2 := Nat.mod_lt a Nat.zero_lt_two
  have hmb : b % 2 < 2 := Nat.mod_lt b Nat.zero_lt_two
  have hcases : ∀ m < 2, m = 0 ∨ m = 1 := fun m hm => by
    cases m with | zero => exact Or.inl rfl | succ m' =>
      cases m' with | zero => exact Or.inr rfl | succ _ =>
        exact absurd hm (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
  rcases hcases _ hma with ha0 | ha1 <;> rcases hcases _ hmb with hb0 | hb1
  · left; rw [ha, hb, ha0, hb0, h]
  · right; rw [ha, hb, ha0, hb1, h]; simp only [Nat.add_zero, nat_two_mul_add_one_xor_one]
  · right; rw [ha, hb, ha1, hb0, h]; simp only [Nat.add_zero, nat_two_mul_xor_one]
  · left; rw [ha, hb, ha1, hb1, h]
private theorem ar_lits_len {ar : List (BitVec 32)} {cr : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) :
    (arenaClauseLits ar cr).length = arenaClauseSize ar cr := by
  unfold arenaClauseLits
  rw [List.length_map, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)]
private theorem ar_comm_3 (cr k : Nat) : cr + 3 + k = cr + k + 3 := by rw [Nat.add_right_comm]
private theorem bv32_xor_self_left (a b : BitVec 32) : (a ^^^ b) ^^^ a = b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor]; cases a.toNat.testBit k <;> cases b.toNat.testBit k <;> rfl
private theorem bv32_xor_self_right (a b : BitVec 32) : (a ^^^ b) ^^^ b = a := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor]; cases a.toNat.testBit k <;> cases b.toNat.testBit k <;> rfl
private theorem bv64_pack_hi_lo {hi : BitVec 64} {lo : BitVec 32} (hhi : hi.toNat < 2 ^ 32) :
    let r := (hi <<< 32) ||| lo.zeroExtend 64
    r >>> 32 = hi ∧ (r &&& 0xFFFFFFFF#64).toNat = lo.toNat := by
  have hshl : (hi <<< 32).toNat = hi.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hhi (by decide))
  have hlo : (lo.zeroExtend 64).toNat = lo.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_trans lo.isLt (by decide))
  have hor : ((hi <<< 32) ||| lo.zeroExtend 64).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
    rw [BitVec.toNat_or, hshl, hlo]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or]
    by_cases hk : k < 32
    · have hp : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
      have hdiv1 : hi.toNat * 2 ^ 32 / 2 ^ k = hi.toNat * 2 ^ (32 - k) := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      have hsub1 : 32 - k = (32 - k - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt hk)).symm
      have htb1 : (hi.toNat * 2 ^ 32).testBit k = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1, Nat.one_and_eq_mod_two]
        rw [hsub1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]; rfl
      have hdiv2 : (hi.toNat * 2 ^ 32 + lo.toNat) / 2 ^ k =
          lo.toNat / 2 ^ k + hi.toNat * 2 ^ (32 - k) := by
        rw [Nat.add_comm, hp, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      rw [htb1, Bool.false_or]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv2, Nat.one_and_eq_mod_two]
      rw [hsub1, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    · have hge : 32 ≤ k := Nat.not_lt.mp hk
      have hlo_lt : lo.toNat < 2 ^ k :=
        Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right Nat.zero_lt_two hge)
      rw [Nat.testBit_lt_two_pow hlo_lt, Bool.or_false]
      have hpow : 2 ^ k = 2 ^ (k - 32) * 2 ^ 32 := by rw [← Nat.pow_add, Nat.sub_add_cancel hge]
      have hdiv1 : hi.toNat * 2 ^ 32 / 2 ^ k = hi.toNat / 2 ^ (k - 32) := by
        rw [hpow, Nat.mul_comm (2 ^ (k - 32)), ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel _ (Nat.two_pow_pos 32)]
      have hdiv2 : (hi.toNat * 2 ^ 32 + lo.toNat) / 2 ^ k = hi.toNat / 2 ^ (k - 32) := by
        rw [hpow, Nat.mul_comm (2 ^ (k - 32)), ← Nat.div_div_eq_div_mul,
          Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32),
          Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv1, hdiv2]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt lo.isLt, Nat.zero_add]
  · rw [BitVec.toNat_and, hor]
    change (hi.toNat * 2 ^ 32 + lo.toNat) &&& (2 ^ 32 - 1) = lo.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt lo.isLt]

private structure ElsTmpOk (mv cv : Nat) (tmp : List (BitVec 32)) (nsz : Nat) : Prop where
  tmp_len : tmp.length = mv
  cv_le : cv ≤ mv
  nsz_le : nsz ≤ cv
  tmp_lt : ∀ j < nsz, (tmp[j]?.getD 0#32).toNat < 2 * cv
  nodup : ((tmp.take nsz).map fun x => x.toNat / 2).Nodup
private theorem elsAr_lits_props {mv cv : Nat} {tmp2 ar5 : List (BitVec 32)} {cr nsz2 : BitVec 32}
    (hmap2 : ElsTmpOk mv cv tmp2 nsz2.toNat) (hbd : cr.toNat + 3 + nsz2.toNat ≤ ar5.length)
    (hsz5 : ar5[cr.toNat + 2]? = some nsz2)
    (hl5 : ∀ j < nsz2.toNat, ar5[cr.toNat + 3 + j]? = tmp2[j]?) :
    arenaClauseLits ar5 cr.toNat = (tmp2.take nsz2.toNat).map BitVec.toNat ∧
    (∀ l ∈ arenaClauseLits ar5 cr.toNat, l < 2 * cv) ∧
    ((arenaClauseLits ar5 cr.toNat).map (· / 2)).Nodup := by
  have htl := hmap2.tmp_len; have hnl := hmap2.nsz_le; have hcl := hmap2.cv_le
  have hnsz_tl : nsz2.toNat ≤ tmp2.length := htl ▸ Nat.le_trans hnl hcl
  have heq : arenaClauseLits ar5 cr.toNat = (tmp2.take nsz2.toNat).map BitVec.toNat := by
    unfold arenaClauseLits arenaClauseSize
    rw [hsz5, Option.getD_some,
      show nsz2.toNat = (tmp2.take nsz2.toNat).length by rw [List.length_take_of_le hnsz_tl]]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_take, List.length_drop,
        Nat.min_eq_left hnsz_tl, Nat.min_eq_left (Nat.le_sub_of_add_le' hbd)]
    · intro j hj1 _; simp only [List.length_map, List.length_take, Nat.min_eq_left hnsz_tl] at hj1
      have hj : j < nsz2.toNat := Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]; have hq := hl5 j hj
      rw [List.getElem?_eq_getElem (ar_lit_lt hj hbd),
        List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hnsz_tl)] at hq
      exact congrArg BitVec.toNat (Option.some.inj hq)
  refine ⟨heq, fun l hl => ?_, by rw [heq, List.map_map]; exact hmap2.nodup⟩
  rw [heq, List.mem_iff_getElem] at hl; obtain ⟨j, hj, rfl⟩ := hl
  have hj' : j < nsz2.toNat := by
    simp only [List.length_map, List.length_take, Nat.min_eq_left hnsz_tl] at hj; exact hj
  simp only [List.getElem_map, List.getElem_take]; have hlt := hmap2.tmp_lt j hj'
  rwa [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj' hnsz_tl), Option.getD_some] at hlt
private theorem elsAr_shrink_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 : FullHdr} {vs0 vsC : ArrVals} {tmp2 ar4 : List (BitVec 32)} {cr sz32 nsz2 : BitVec 32}
    (stC : ElsState F0 F_cur skipL h0 vs0 h0 vsC)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsC.arena h0.arena_len.toNat)
    (hng_cr : arenaClauseGarb vsC.arena cr.toNat = false)
    (hcr_bd : cr.toNat < vsC.arena.length) (har4 : ar4.length = h0.arena_cap.toNat)
    (hsz_def : arenaClauseSize vsC.arena cr.toNat = sz32.toNat)
    (h3n : 3 ≤ nsz2.toNat) (hlt_sz : nsz2.toNat < sz32.toNat)
    (hout4 : ∀ i, i < cr.toNat + 3 ∨ cr.toNat + 3 + nsz2.toNat ≤ i → ar4[i]? = vsC.arena[i]?)
    (htmp_cp : ∀ j < nsz2.toNat, ar4[cr.toNat + 3 + j]? = tmp2[j]?)
    (hmap2 : ElsTmpOk h0.max_vars.toNat h0.cur_vars.toNat tmp2 nsz2.toNat)
    (hhent4 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp2.take nsz2.toNat).map BitVec.toNat))) :
    let arBase := (ar4.set (cr.toNat + 2) nsz2).set (cr.toNat + 1) 2#32
    let ar0 := (arBase.set cr.toNat (arenaHdr vsC.arena cr.toNat ||| 0x00800000#32)).set
      (cr.toNat + 3 + sz32.toNat - 1) 0xFFFFFFFF#32
    ((vsC.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) = 0#32 →
      ElsState F0 F_cur skipL h0 vs0 h0 { vsC with arena := ar0 } ∧
      arenaClauseRefs ar0 h0.arena_len.toNat = arenaClauseRefs vsC.arena h0.arena_len.toNat) ∧
    ((vsC.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) ≠ 0#32 →
      ElsState F0 F_cur skipL h0 vs0 h0 { vsC with arena := arBase } ∧
      arenaClauseRefs arBase h0.arena_len.toNat =
        arenaClauseRefs vsC.arena h0.arena_len.toNat) := by
  intro arBase ar0
  have har_len : vsC.arena.length = h0.arena_cap.toNat := stC.lens .arena (by decide)
  have hal : h0.arena_len.toNat ≤ vsC.arena.length := har_len ▸ stC.bounds.dense.arena_len_le
  have hwf := stC.inv.arena.refs_wf cr.toNat hcr_ref
  have hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vsC.arena.length :=
    Nat.le_trans (hsz_def ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal
  have hnsz_bd : cr.toNat + 3 + nsz2.toNat ≤ vsC.arena.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hlt_sz) _) hsz_bd
  have hsz_pos : 1 ≤ sz32.toNat :=
    Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans h3n (Nat.le_of_lt hlt_sz))
  have hmv_lt := stC.bounds.dense.max_vars_lt; have hcv_le := stC.bounds.dense.cur_vars_le
  have hlit_ne_sent : ∀ i, cr.toNat + 3 + nsz2.toNat ≤ i → i < cr.toNat + 3 + sz32.toNat →
      vsC.arena[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    intro i hi1 hi2 heq; have hlt_i : i < vsC.arena.length := Nat.lt_of_lt_of_le hi2 hsz_bd
    rw [List.getElem?_eq_getElem hlt_i, Option.getD_some] at heq
    have hge3 : cr.toNat + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ nsz2.toNat) hi1
    have hmem : (vsC.arena[i]'hlt_i).toNat ∈ arenaClauseLits vsC.arena cr.toNat := by
      rw [arenaClauseLits_mem_iff (hsz_def.symm ▸ hsz_bd)]
      refine ⟨i - (cr.toNat + 3), hsz_def.symm ▸ Nat.sub_lt_left_of_lt_add hge3 hi2, ?_⟩
      rw [Nat.add_sub_of_le hge3, List.getElem?_eq_getElem hlt_i, Option.getD_some]
    have hlt_l := stC.inv.arena.lits_lt cr.toNat hcr_ref hng_cr _ hmem; rw [heq] at hlt_l
    have hbd_l : 2 * h0.cur_vars.toNat < (0xFFFFFFFF#32 : BitVec 32).toNat :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hcv_le hmv_lt) Nat.zero_lt_two)
        (by decide)
    exact Nat.not_lt.mpr (Nat.le_of_lt hbd_l) hlt_l
  have hhdr_eq : arenaHdr vsC.arena cr.toNat = vsC.arena[cr.toNat]'hcr_bd := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
  have har4_len : ar4.length = vsC.arena.length := har4.trans har_len.symm
  have hszB : arBase[cr.toNat + 2]? = some nsz2 := by
    dsimp only [arBase]
    rw [List.getElem?_set_ne (ar_ne_hdr_lit (cr := cr.toNat) (a := 1) (j := 0) (by decide)
      |> fun _ =>
        Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) cr.toNat)),
      List.getElem?_set_self (har4_len.symm ▸ ar_hdr_lt (by decide : 2 < 3) hsz_bd)]
  have hlB : ∀ j < nsz2.toNat, arBase[cr.toNat + 3 + j]? = tmp2[j]? := fun j hj => by
    dsimp only [arBase]
    rw [List.getElem?_set_ne (ar_ne_hdr_lit (by decide : 1 < 3)),
      List.getElem?_set_ne (ar_ne_hdr_lit (by decide : 2 < 3))]
    exact htmp_cp j hj
  have hlenB : arBase.length = vsC.arena.length := by simp [arBase, har4_len]
  have hnsz_of : BitVec.ofNat 32 nsz2.toNat = nsz2 := by simp
  have houtB : ∀ i, i < cr.toNat ∨ cr.toNat + 3 + arenaClauseSize vsC.arena cr.toNat ≤ i →
      arBase[i]? = vsC.arena[i]? := fun i hi => by
    rw [hsz_def] at hi; dsimp only [arBase]
    rw [List.getElem?_set_ne (ar_out_ne_hdr hi (by decide : 1 < 3)),
      List.getElem?_set_ne (ar_out_ne_hdr hi (by decide : 2 < 3))]
    exact hi.elim (fun h => hout4 i (Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right cr.toNat 3))))
      (fun h => hout4 i (Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hlt_sz) _) h)))
  constructor
  · intro hsh0
    have hsh0' : (arenaHdr vsC.arena cr.toNat &&& 0x00800000#32) = 0#32 := hhdr_eq.symm ▸ hsh0
    have hsz0 : ar0[cr.toNat + 2]? = some nsz2 := by
      dsimp only [ar0]
      rw [List.getElem?_set_ne (ar_ne_hdr_end (by decide : 2 < 3) hsz_pos).symm,
        List.getElem?_set_ne (Nat.add_zero cr.toNat ▸ Nat.ne_of_lt
          (Nat.add_lt_add_left (by decide : 0 < 2) cr.toNat)), hszB]
    have hl0 : ∀ j < nsz2.toNat, ar0[cr.toNat + 3 + j]? = tmp2[j]? := fun j hj => by
      dsimp only [ar0]
      rw [List.getElem?_set_ne (Nat.ne_of_gt (ar_lit_lt_end hj hlt_sz)),
        List.getElem?_set_ne (Nat.add_zero cr.toNat ▸ ar_ne_hdr_lit (by decide : 0 < 3))]
      exact hlB j hj
    have hlen0 : ar0.length = vsC.arena.length := by simp [ar0, hlenB]
    have hout0 : ∀ i, i < cr.toNat ∨ cr.toNat + 3 + arenaClauseSize vsC.arena cr.toNat ≤ i →
        ar0[i]? = vsC.arena[i]? := fun i hi => by
      have hi' : i < cr.toNat ∨ cr.toNat + 3 + sz32.toNat ≤ i := hsz_def ▸ hi; dsimp only [ar0]
      rw [List.getElem?_set_ne (ar_out_ne_end hi' hsz_pos),
        List.getElem?_set_ne (Nat.add_zero cr.toNat ▸ ar_out_ne_hdr hi' (by decide : 0 < 3))]
      exact houtB i hi
    obtain ⟨heq0, hlt0, hnd0⟩ := elsAr_lits_props hmap2 (hlen0.symm ▸ hnsz_bd) hsz0 hl0
    obtain ⟨ha0, hnd_all0, hrefs0⟩ := arenaClausesInv_shrink hal hlen0 stC.inv.arena
      stC.inv.arena_nodup hcr_ref h3n (hsz_def.symm ▸ hlt_sz)
      (by dsimp only [ar0]
          rw [ite_eq_left hsh0', List.getElem?_set_ne
              (Nat.add_zero cr.toNat ▸ ar_ne_hdr_end (by decide : 0 < 3) hsz_pos).symm,
            List.getElem?_set_self (hlenB.symm ▸ hcr_bd)])
      (by rw [hnsz_of]; exact hsz0)
      (fun _ => ⟨by
          dsimp only [ar0]; rw [hsz_def]
          exact List.getElem?_set_self
            (by rw [List.length_set, hlenB]; exact ar_end_lt hsz_pos hsz_bd),
        fun i hi1 hi2 => by
          dsimp only [ar0, arBase]; rw [hsz_def] at hi2
          have hi_ge3 : cr.toNat + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ nsz2.toNat) hi1
          have hne_hdr : ∀ a < 3, cr.toNat + a ≠ i := fun a ha =>
            Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha cr.toNat) hi_ge3)
          rw [List.getElem?_set_ne (Nat.ne_of_gt hi2),
            List.getElem?_set_ne (Nat.add_zero cr.toNat ▸ hne_hdr 0 (by decide)),
            List.getElem?_set_ne (hne_hdr 1 (by decide)),
            List.getElem?_set_ne (hne_hdr 2 (by decide)), hout4 i (Or.inr hi1)]
          exact hlit_ne_sent i hi1 (Nat.lt_of_lt_of_le hi2 (Nat.sub_le _ 1))⟩)
      (fun h => absurd hsh0' h) hout0 hlt0 hnd0 (heq0.symm ▸ hhent4)
    have hsrch0 := arenaLargeSrchOk_disj_upd stC.inv.arena hcr_ref stC.inv.srch_ok hrefs0 hout0
      (fun _ => by
        have h1 : ar0[cr.toNat + 1]? = some 2#32 := by
          dsimp only [ar0, arBase]
          rw [List.getElem?_set_ne (ar_ne_hdr_end (by decide : 1 < 3) hsz_pos).symm,
            List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_succ_self cr.toNat)), List.getElem?_set_self
              (by rw [List.length_set, har4_len]; exact ar_hdr_lt (by decide : 1 < 3) hsz_bd)]
        rw [h1, hsz0]; refine ⟨by decide, by simp only [Option.getD_some]; exact h3n⟩)
    exact ⟨elsState_update_arena stC (hlen0.trans har_len) ha0 hnd_all0 hrefs0 hsrch0, hrefs0⟩
  · intro hsh1
    have hsh1' : (arenaHdr vsC.arena cr.toNat &&& 0x00800000#32) ≠ 0#32 := hhdr_eq.symm ▸ hsh1
    obtain ⟨heqB, hltB, hndB⟩ := elsAr_lits_props hmap2 (hlenB.symm ▸ hnsz_bd) hszB hlB
    obtain ⟨haB, hnd_allB, hrefsB⟩ := arenaClausesInv_shrink hal hlenB stC.inv.arena
      stC.inv.arena_nodup hcr_ref h3n (hsz_def.symm ▸ hlt_sz)
      (by dsimp only [arBase]
          rw [ite_eq_right hsh1', List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self cr.toNat)),
            List.getElem?_set_ne (Nat.add_zero cr.toNat ▸ Nat.ne_of_gt
              (Nat.add_lt_add_left (by decide : 0 < 2) cr.toNat)),
            hout4 cr.toNat (Or.inl (Nat.add_lt_add_left (by decide : 0 < 3) cr.toNat)),
            hhdr_eq, List.getElem?_eq_getElem hcr_bd])
      (by rw [hnsz_of]; exact hszB) (fun h => absurd h hsh1')
      (fun _ i hi1 hi2 => by
        dsimp only [arBase]; rw [hsz_def] at hi2
        have hi_ge3 : cr.toNat + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ nsz2.toNat) hi1
        have hne_hdr : ∀ a < 3, cr.toNat + a ≠ i := fun a ha =>
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha cr.toNat) hi_ge3)
        rw [List.getElem?_set_ne (hne_hdr 1 (by decide)),
          List.getElem?_set_ne (hne_hdr 2 (by decide)), hout4 i (Or.inr hi1)]
        exact hlit_ne_sent i hi1 hi2) houtB hltB hndB (heqB.symm ▸ hhent4)
    have hsrchB := arenaLargeSrchOk_disj_upd stC.inv.arena hcr_ref stC.inv.srch_ok hrefsB houtB
      (fun _ => by
        have h1 : arBase[cr.toNat + 1]? = some 2#32 := by
          dsimp only [arBase]
          rw [List.getElem?_set_self
            (by rw [List.length_set, har4_len]; exact ar_hdr_lt (by decide : 1 < 3) hsz_bd)]
        rw [h1, hszB]; refine ⟨by decide, by simp only [Option.getD_some]; exact h3n⟩)
    exact ⟨elsState_update_arena stC (hlenB.trans har_len) haB hnd_allB hrefsB hsrchB, hrefsB⟩
private theorem elsAr_same_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {skipL : Nat}
    {h0 : FullHdr} {vs0 vsC : ArrVals} {tmp2 ar4 : List (BitVec 32)} {cr sz32 nsz2 : BitVec 32}
    (stC : ElsState F0 F_cur skipL h0 vs0 h0 vsC)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsC.arena h0.arena_len.toNat)
    (har4 : ar4.length = h0.arena_cap.toNat)
    (hsz_def : arenaClauseSize vsC.arena cr.toNat = sz32.toNat) (hnsz_eq : nsz2.toNat = sz32.toNat)
    (hout4 : ∀ i, i < cr.toNat + 3 ∨ cr.toNat + 3 + nsz2.toNat ≤ i → ar4[i]? = vsC.arena[i]?)
    (htmp_cp : ∀ j < nsz2.toNat, ar4[cr.toNat + 3 + j]? = tmp2[j]?)
    (hmap2 : ElsTmpOk h0.max_vars.toNat h0.cur_vars.toNat tmp2 nsz2.toNat)
    (hhent4 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((tmp2.take nsz2.toNat).map BitVec.toNat))) :
    ElsState F0 F_cur skipL h0 vs0 h0 { vsC with arena := ar4 } ∧
    arenaClauseRefs ar4 h0.arena_len.toNat = arenaClauseRefs vsC.arena h0.arena_len.toNat := by
  have har_len : vsC.arena.length = h0.arena_cap.toNat := stC.lens .arena (by decide)
  have hal : h0.arena_len.toNat ≤ vsC.arena.length := har_len ▸ stC.bounds.dense.arena_len_le
  have hwf := stC.inv.arena.refs_wf cr.toNat hcr_ref
  have hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vsC.arena.length :=
    Nat.le_trans (hsz_def ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal
  have hcr2_bd : cr.toNat + 2 < vsC.arena.length := ar_hdr_lt (by decide : 2 < 3) hsz_bd
  have hsz4 : ar4[cr.toNat + 2]? = some nsz2 := by
    rw [hout4 (cr.toNat + 2) (Or.inl (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat))]
    unfold arenaClauseSize at hsz_def
    rw [List.getElem?_eq_getElem hcr2_bd, Option.getD_some] at hsz_def
    rw [List.getElem?_eq_getElem hcr2_bd]; congr 1
    exact BitVec.eq_of_toNat_eq (hsz_def.trans hnsz_eq.symm)
  obtain ⟨heq4, hlt4, hnd4⟩ :=
    elsAr_lits_props hmap2 (by rw [har4, ← har_len, hnsz_eq]; exact hsz_bd) hsz4 htmp_cp
  obtain ⟨ha4, hnd_all4, hrefs4⟩ := arenaClausesInv_replaceSameLen hal (har4.trans har_len.symm)
    stC.inv.arena stC.inv.arena_nodup hcr_ref
    (fun i hi => by rw [hsz_def, ← hnsz_eq] at hi; exact hout4 i hi) hlt4 hnd4 (heq4.symm ▸ hhent4)
  have hsrch4 := arenaLargeSrchOk_disj_upd stC.inv.arena hcr_ref stC.inv.srch_ok hrefs4
    (fun i hi => by
      rw [hsz_def, ← hnsz_eq] at hi
      exact hi.elim (fun h => hout4 i (Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right cr.toNat 3))))
        (fun h => hout4 i (Or.inr h)))
    (fun hng => by
      rw [hout4 cr.toNat (Or.inl (Nat.add_lt_add_left (by decide : 0 < 3) cr.toNat))] at hng
      rw [hout4 (cr.toNat + 1) (Or.inl (Nat.add_lt_add_left (by decide : 1 < 3) cr.toNat)),
        hout4 (cr.toNat + 2) (Or.inl (Nat.add_lt_add_left (by decide : 2 < 3) cr.toNat))]
      exact stC.inv.srch_ok cr.toNat hcr_ref hng)
  exact ⟨elsState_update_arena stC har4 ha4 hnd_all4 hrefs4 hsrch4, hrefs4⟩

/-! ## 2. Direct-Array Carving, `ElsScanInv` & Post-Scan Lemmas -/

private theorem elsAr_clause_sz_le_cv {F_cur : List (List Nat)} {cv al : Nat}
    {ar : List (BitVec 32)} {cr : Nat}
    (ha : ArenaClausesInv F_cur cv al ar) (hnd : ArenaVarsNodup al ar)
    (href : cr ∈ arenaClauseRefs ar al) (hng : arenaClauseGarb ar cr = false)
    (hal : al ≤ ar.length) : arenaClauseSize ar cr ≤ cv := by
  have hwf := ha.refs_wf cr href
  have hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length :=
    Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hal
  have hlen := ar_lits_len hbd
  have hle := Lib.KissatBvKit.list_nodup_subset_length (n := cv) (hnd cr href hng) fun v hv => by
    rw [List.mem_map] at hv; obtain ⟨x, hx, rfl⟩ := hv
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm 2 cv ▸ ha.lits_lt cr href hng x hx)
  rw [List.length_map, hlen] at hle; exact hle
private theorem elsAr_clause_vars_ne {al : Nat} {ar : List (BitVec 32)} {cr i j : Nat}
    (hnd : ArenaVarsNodup al ar) (href : cr ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr = false) (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length)
    (hi : i < arenaClauseSize ar cr) (hj : j < arenaClauseSize ar cr) (hne : i ≠ j) :
    (ar[cr + 3 + i]'(ar_lit_lt hi hbd)).toNat / 2 ≠
      (ar[cr + 3 + j]'(ar_lit_lt hj hbd)).toNat / 2 := by
  have hlen := ar_lits_len hbd
  have hne' := Lib.KissatBvKit.list_nodup_getElem_ne (hnd cr href hng)
    (by rw [List.length_map, hlen]; exact hi) (by rw [List.length_map, hlen]; exact hj) hne
  simp only [List.getElem_map, arenaClauseLits, List.getElem_take, List.getElem_drop] at hne'
  exact hne'

private structure ElsScanInv (F_cur : List (List Nat)) (mv cv : Nat)
    (ar : List (BitVec 32)) (cr l rl sz32 : BitVec 32)
    (k nsz : Nat) (sat repr_w found : Bool) (tmp : List (BitVec 32)) : Prop where
  tmp_len : tmp.length = mv
  k_le : k ≤ sz32.toNat
  nsz_le : nsz ≤ k
  tmp_lt : ∀ j < nsz, (tmp[j]?.getD 0#32).toNat < 2 * cv
  nodup : ((tmp.take nsz).map fun x => x.toNat / 2).Nodup
  src : ∀ j < nsz, tmp[j]?.getD 0#32 = rl ∨
    ∃ i < k, ar[cr.toNat + 3 + i]? = some (tmp[j]?.getD 0#32) ∧
      tmp[j]?.getD 0#32 ≠ l ∧ tmp[j]?.getD 0#32 ≠ rl ∧ tmp[j]?.getD 0#32 ≠ (rl ^^^ 1#32)
  found_iff : found = true ↔ ∃ j < nsz, tmp[j]?.getD 0#32 = rl
  found_src : found = true → ∃ i < k, ar[cr.toNat + 3 + i]? = some l
  cov : sat = false → ∀ i < k, let x := (ar[cr.toNat + 3 + i]?.getD 0#32).toNat
      (∃ j < nsz, LitEquiv (cnfOfClauses F_cur) x (tmp[j]?.getD 0#32).toNat) ∨
      (x = rl.toNat ∧ repr_w = true) ∨ (cnfOfClauses F_cur).EntailsClause (cnfClause [x ^^^ 1])
private theorem elsScanInv_init {F_cur : List (List Nat)} {mv cv : Nat}
    {ar tmp : List (BitVec 32)} {cr l rl sz32 : BitVec 32} (htmp : tmp.length = mv) :
    ElsScanInv F_cur mv cv ar cr l rl sz32 0 0 false false false tmp :=
  ⟨htmp, Nat.zero_le _, Nat.le_refl _, (fun _ hj => by cases hj), by simp,
   (fun _ hj => by cases hj), ⟨(fun h => by cases h), (fun ⟨_, hj, _⟩ => by cases hj)⟩,
   (fun h => by cases h), (fun _ _ hi => by cases hi)⟩
private theorem elsScanInv_step_l {F_cur : List (List Nat)} {mv cv al : Nat}
    {ar tmp : List (BitVec 32)} {cr l rl sz32 : BitVec 32} {k nsz : Nat} {repr_w found : Bool}
    (inv : ElsScanInv F_cur mv cv ar cr l rl sz32 k nsz false repr_w found tmp)
    (hnd : ArenaVarsNodup al ar) (href : cr.toNat ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr.toNat = false) (hsz_eq : arenaClauseSize ar cr.toNat = sz32.toNat)
    (hbd : cr.toNat + 3 + sz32.toNat ≤ ar.length) (hk : k < sz32.toNat)
    (hnsz_mv : nsz < mv) (hrl_lt : rl.toNat < 2 * cv)
    (heqv : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hcur : ar[cr.toNat + 3 + k]'(ar_lit_lt hk hbd) = l) :
    ElsScanInv F_cur mv cv ar cr l rl sz32 (k + 1) (nsz + 1) false repr_w true
      (tmp.set nsz rl) := by
  have htl := inv.tmp_len; have hnsz_tl : nsz < tmp.length := htl.symm ▸ hnsz_mv
  have hnf : found = false := by
    cases hf : found
    · rfl
    · obtain ⟨i, hi, his⟩ := inv.found_src hf
      have hi_sz : i < sz32.toNat := Nat.lt_trans hi hk
      rw [List.getElem?_eq_getElem (ar_lit_lt hi_sz hbd)] at his
      have hne := elsAr_clause_vars_ne hnd href hng (hsz_eq.symm ▸ hbd)
        (hsz_eq.symm ▸ hi_sz) (hsz_eq.symm ▸ hk) (Nat.ne_of_lt hi)
      rw [Option.some.inj his, hcur] at hne; exact absurd rfl hne
  have hnot_rl : rl.toNat / 2 ∉ (tmp.take nsz).map fun x => x.toNat / 2 := by
    intro hm; rw [List.mem_map] at hm; obtain ⟨x, hx, hxv⟩ := hm
    rw [List.mem_iff_getElem] at hx; obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j < nsz := Nat.lt_of_lt_of_le (by rwa [List.length_take] at hj) (Nat.min_le_left _ _)
    have hj_tl : j < tmp.length := Nat.lt_trans hj' hnsz_tl; rw [List.getElem_take] at hxv
    have hx_eq : tmp[j]?.getD 0#32 = tmp[j]'hj_tl := by
      rw [List.getElem?_eq_getElem hj_tl, Option.getD_some]
    rcases inv.src j hj' with hrl_j | ⟨_, _, _, _, hne1, hne2⟩
    · have hf := inv.found_iff.mpr ⟨j, hj', hrl_j⟩; rw [hnf] at hf; cases hf
    · rw [hx_eq] at hne1 hne2
      have hxor : (rl ^^^ 1#32).toNat = rl.toNat ^^^ 1 := bv32_xor1_toNat rl
      rcases ar_eq_of_div2_eq hxv with he | he
      · exact hne1 (BitVec.eq_of_toNat_eq he)
      · exact hne2 (BitVec.eq_of_toNat_eq (he.trans hxor.symm))
  refine ⟨by simp [htl], hk, Nat.add_le_add_right inv.nsz_le 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjn : j = nsz
    · subst hjn; rw [List.getElem?_set_self hnsz_tl, Option.getD_some]; exact hrl_lt
    · rw [List.getElem?_set_ne (Ne.symm hjn)]; exact inv.tmp_lt j (ar_lt_of_lt_succ_ne hj hjn)
  · rw [els_list_take_set_succ tmp hnsz_tl rl, List.map_append, List.map_singleton,
      List.nodup_append]
    refine ⟨inv.nodup, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hnot_rl ha
  · intro j hj
    by_cases hjn : j = nsz
    · subst hjn; left; rw [List.getElem?_set_self hnsz_tl, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hjn)]
      rcases inv.src j (ar_lt_of_lt_succ_ne hj hjn) with h | ⟨i, hi, h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h1, h2, h3, h4⟩
  · refine ⟨fun _ => ⟨nsz, Nat.lt_succ_self nsz,
        by rw [List.getElem?_set_self hnsz_tl, Option.getD_some]⟩, fun _ => rfl⟩
  · intro _
    exact ⟨k, Nat.lt_succ_self k, by rw [List.getElem?_eq_getElem (ar_lit_lt hk hbd), hcur]⟩
  · intro _ i hi
    by_cases hik : i = k
    · subst hik; left; refine ⟨nsz, Nat.lt_succ_self nsz, ?_⟩
      rw [List.getElem?_set_self hnsz_tl, Option.getD_some,
        List.getElem?_eq_getElem (ar_lit_lt hk hbd), Option.getD_some, hcur]
      exact heqv
    · rcases inv.cov rfl i (ar_lt_of_lt_succ_ne hi hik) with ⟨j, hj, hje⟩ | h2 | h3
      · left; exact ⟨j, Nat.lt_succ_of_lt hj,
          by rw [List.getElem?_set_ne (Nat.ne_of_gt hj)]; exact hje⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
private theorem elsScanInv_step_rl {F_cur : List (List Nat)} {mv cv : Nat}
    {ar tmp : List (BitVec 32)} {cr l rl sz32 : BitVec 32} {k nsz : Nat} {repr_w found : Bool}
    (inv : ElsScanInv F_cur mv cv ar cr l rl sz32 k nsz false repr_w found tmp)
    (hbd : cr.toNat + 3 + sz32.toNat ≤ ar.length) (hk : k < sz32.toNat)
    (hcur : ar[cr.toNat + 3 + k]'(ar_lit_lt hk hbd) = rl) :
    ElsScanInv F_cur mv cv ar cr l rl sz32 (k + 1) nsz false true found tmp := by
  refine ⟨inv.tmp_len, hk, Nat.le_succ_of_le inv.nsz_le, inv.tmp_lt, inv.nodup,
    fun j hj => (inv.src j hj).imp_right (fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_succ_of_lt hi, h⟩),
    inv.found_iff, fun hf => let ⟨i, hi, h⟩ := inv.found_src hf; ⟨i, Nat.lt_succ_of_lt hi, h⟩, ?_⟩
  intro _ i hi
  by_cases hik : i = k
  · subst hik; right; left
    rw [List.getElem?_eq_getElem (ar_lit_lt hk hbd), Option.getD_some, hcur]; exact ⟨rfl, rfl⟩
  · rcases inv.cov rfl i (ar_lt_of_lt_succ_ne hi hik) with h1 | ⟨h2, _⟩ | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, rfl⟩)
    · exact Or.inr (Or.inr h3)
private theorem elsScanInv_step_push {F_cur : List (List Nat)} {mv cv al : Nat}
    {ar tmp : List (BitVec 32)} {cr l rl sz32 other : BitVec 32} {k nsz : Nat} {repr_w found : Bool}
    (inv : ElsScanInv F_cur mv cv ar cr l rl sz32 k nsz false repr_w found tmp)
    (hnd : ArenaVarsNodup al ar) (href : cr.toNat ∈ arenaClauseRefs ar al)
    (hng : arenaClauseGarb ar cr.toNat = false) (hsz_eq : arenaClauseSize ar cr.toNat = sz32.toNat)
    (hbd : cr.toNat + 3 + sz32.toNat ≤ ar.length) (hk : k < sz32.toNat)
    (hnsz_mv : nsz < mv) (hoth_lt : other.toNat < 2 * cv)
    (hcur : ar[cr.toNat + 3 + k]'(ar_lit_lt hk hbd) = other)
    (hne_l : other ≠ l) (hne_rl : other ≠ rl) (hne_rl1 : other ≠ (rl ^^^ 1#32)) :
    ElsScanInv F_cur mv cv ar cr l rl sz32 (k + 1) (nsz + 1) false repr_w found
      (tmp.set nsz other) := by
  have htl := inv.tmp_len; have hnsz_tl : nsz < tmp.length := htl.symm ▸ hnsz_mv
  have hnot_v : other.toNat / 2 ∉ (tmp.take nsz).map fun x => x.toNat / 2 := by
    intro hm; rw [List.mem_map] at hm; obtain ⟨x, hx, hxv⟩ := hm
    rw [List.mem_iff_getElem] at hx; obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j < nsz := Nat.lt_of_lt_of_le (by rwa [List.length_take] at hj) (Nat.min_le_left _ _)
    have hj_tl : j < tmp.length := Nat.lt_trans hj' hnsz_tl; rw [List.getElem_take] at hxv
    have hx_eq : tmp[j]?.getD 0#32 = tmp[j]'hj_tl := by
      rw [List.getElem?_eq_getElem hj_tl, Option.getD_some]
    rcases inv.src j hj' with hrl_j | ⟨i, hi, his, _, _, _⟩
    · rw [hx_eq] at hrl_j; rw [hrl_j] at hxv
      have hxor : (rl ^^^ 1#32).toNat = rl.toNat ^^^ 1 := bv32_xor1_toNat rl
      rcases ar_eq_of_div2_eq hxv.symm with he | he
      · exact hne_rl (BitVec.eq_of_toNat_eq he)
      · exact hne_rl1 (BitVec.eq_of_toNat_eq (he.trans hxor.symm))
    · have hi_sz : i < sz32.toNat := Nat.lt_trans hi hk
      rw [hx_eq, List.getElem?_eq_getElem (ar_lit_lt hi_sz hbd)] at his
      have hne := elsAr_clause_vars_ne hnd href hng (hsz_eq.symm ▸ hbd)
        (hsz_eq.symm ▸ hi_sz) (hsz_eq.symm ▸ hk) (Nat.ne_of_lt hi)
      rw [Option.some.inj his, hcur] at hne; exact hne hxv
  refine ⟨by simp [htl], hk, Nat.add_le_add_right inv.nsz_le 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjn : j = nsz
    · subst hjn; rw [List.getElem?_set_self hnsz_tl, Option.getD_some]; exact hoth_lt
    · rw [List.getElem?_set_ne (Ne.symm hjn)]; exact inv.tmp_lt j (ar_lt_of_lt_succ_ne hj hjn)
  · rw [els_list_take_set_succ tmp hnsz_tl other, List.map_append, List.map_singleton,
      List.nodup_append]
    refine ⟨inv.nodup, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hnot_v ha
  · intro j hj
    by_cases hjn : j = nsz
    · subst hjn; right; rw [List.getElem?_set_self hnsz_tl, Option.getD_some]
      exact ⟨k, Nat.lt_succ_self k, by rw [List.getElem?_eq_getElem (ar_lit_lt hk hbd), hcur],
        hne_l, hne_rl, hne_rl1⟩
    · rw [List.getElem?_set_ne (Ne.symm hjn)]
      rcases inv.src j (ar_lt_of_lt_succ_ne hj hjn) with h | ⟨i, hi, h1, h2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h1, h2, h3, h4⟩
  · constructor
    · intro hf; obtain ⟨j, hj, hje⟩ := inv.found_iff.mp hf
      exact ⟨j, Nat.lt_succ_of_lt hj, by rw [List.getElem?_set_ne (Nat.ne_of_gt hj)]; exact hje⟩
    · rintro ⟨j, hj, hje⟩
      by_cases hjn : j = nsz
      · subst hjn; rw [List.getElem?_set_self hnsz_tl, Option.getD_some] at hje
        exact absurd hje hne_rl
      · rw [List.getElem?_set_ne (Ne.symm hjn)] at hje
        exact inv.found_iff.mpr ⟨j, ar_lt_of_lt_succ_ne hj hjn, hje⟩
  · intro hf; obtain ⟨i, hi, h⟩ := inv.found_src hf; exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
  · intro _ i hi
    by_cases hik : i = k
    · subst hik; left; refine ⟨nsz, Nat.lt_succ_self nsz, ?_⟩
      rw [List.getElem?_set_self hnsz_tl, Option.getD_some,
        List.getElem?_eq_getElem (ar_lit_lt hk hbd), Option.getD_some, hcur]
      exact litEquiv_refl _ _
    · rcases inv.cov rfl i (ar_lt_of_lt_succ_ne hi hik) with ⟨j, hj, hje⟩ | h2 | h3
      · left; exact ⟨j, Nat.lt_succ_of_lt hj,
          by rw [List.getElem?_set_ne (Nat.ne_of_gt hj)]; exact hje⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
private theorem elsScanInv_step_false {F_cur : List (List Nat)} {mv cv : Nat}
    {ar tmp : List (BitVec 32)} {cr l rl sz32 other : BitVec 32} {k nsz : Nat} {repr_w found : Bool}
    (inv : ElsScanInv F_cur mv cv ar cr l rl sz32 k nsz false repr_w found tmp)
    (hbd : cr.toNat + 3 + sz32.toNat ≤ ar.length) (hk : k < sz32.toNat)
    (hcur : ar[cr.toNat + 3 + k]'(ar_lit_lt hk hbd) = other)
    (hfalse : (cnfOfClauses F_cur).EntailsClause (cnfClause [other.toNat ^^^ 1])) :
    ElsScanInv F_cur mv cv ar cr l rl sz32 (k + 1) nsz false repr_w found tmp := by
  refine ⟨inv.tmp_len, hk, Nat.le_succ_of_le inv.nsz_le, inv.tmp_lt, inv.nodup,
    fun j hj => (inv.src j hj).imp_right (fun ⟨i, hi, h⟩ => ⟨i, Nat.lt_succ_of_lt hi, h⟩),
    inv.found_iff, fun hf => let ⟨i, hi, h⟩ := inv.found_src hf; ⟨i, Nat.lt_succ_of_lt hi, h⟩, ?_⟩
  intro _ i hi
  by_cases hik : i = k
  · subst hik; right; right
    rw [List.getElem?_eq_getElem (ar_lit_lt hk hbd), Option.getD_some, hcur]; exact hfalse
  · exact inv.cov rfl i (ar_lt_of_lt_succ_ne hi hik)
private theorem elsScanInv_entails_tmp {F_cur : List (List Nat)} {mv cv : Nat}
    {ar tmp : List (BitVec 32)} {cr l rl sz32 : BitVec 32} {nsz : Nat} {repr_w : Bool}
    (inv : ElsScanInv F_cur mv cv ar cr l rl sz32 sz32.toNat nsz false repr_w true tmp)
    (hcv : cv ≤ mv) (hsz_le : sz32.toNat ≤ cv) (hsz_c : arenaClauseSize ar cr.toNat = sz32.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ ar.length)
    (hent_cr : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar cr.toNat))) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take nsz).map BitVec.toNat)) := by
  have hnsz_tl : nsz ≤ tmp.length :=
    inv.tmp_len.symm ▸ Nat.le_trans (Nat.le_trans inv.nsz_le hsz_le) hcv
  obtain ⟨jrl, hjrl, hjrl_eq⟩ := inv.found_iff.mp rfl
  refine els_entails_clause_subst_or_false (cs := arenaClauseLits ar cr.toNat) ?_ hent_cr
  intro lit hl; rw [arenaClauseLits_mem_iff (by rw [hsz_c]; exact hsz_bd)] at hl
  obtain ⟨i, hi, hig⟩ := hl; have hi' : i < sz32.toNat := by rwa [hsz_c] at hi
  rcases inv.cov rfl i hi' with ⟨j, hj, heqv⟩ | ⟨hrl, _⟩ | hf
  · left; refine ⟨(tmp[j]?.getD 0#32).toNat, ?_, by rw [← hig]; exact heqv⟩
    rw [List.mem_map]
    exact ⟨tmp[j]'(Nat.lt_of_lt_of_le hj hnsz_tl), List.mem_iff_getElem.mpr
      ⟨j, by rw [List.length_take_of_le hnsz_tl]; exact hj, by rw [List.getElem_take]⟩,
      by rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj hnsz_tl), Option.getD_some]⟩
  · left; refine ⟨rl.toNat, ?_, by rw [← hig, hrl]; exact litEquiv_refl _ _⟩
    rw [List.mem_map]
    refine ⟨tmp[jrl]'(Nat.lt_of_lt_of_le hjrl hnsz_tl), List.mem_iff_getElem.mpr
      ⟨jrl, by rw [List.length_take_of_le hnsz_tl]; exact hjrl, by rw [List.getElem_take]⟩, ?_⟩
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hjrl hnsz_tl), Option.getD_some] at hjrl_eq
    exact congrArg BitVec.toNat hjrl_eq
  · right; rw [← hig]; exact hf
private theorem elsScanInv_bin_ot {F_cur : List (List Nat)} {mv cv : Nat}
    {ar tmp : List (BitVec 32)} {cr l rl sz32 : BitVec 32} {repr_w : Bool}
    (inv : ElsScanInv F_cur mv cv ar cr l rl sz32 sz32.toNat 2 false repr_w true tmp)
    (hcv : cv ≤ mv) (hsz_le : sz32.toNat ≤ cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause ((tmp.take 2).map BitVec.toNat))) :
    have h2 : 2 ≤ tmp.length := inv.tmp_len.symm ▸ Nat.le_trans (Nat.le_trans inv.nsz_le hsz_le) hcv
    have h0 : 0 < tmp.length := Nat.lt_of_lt_of_le (by decide) h2
    have h1 : 1 < tmp.length := Nat.lt_of_lt_of_le (by decide) h2
    let ot := (tmp[0]'h0) ^^^ (tmp[1]'h1) ^^^ rl
    ot.toNat < 2 * cv ∧ ot.toNat ≠ l.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, ot.toNat]) ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat, rl.toNat]) := by
  have h2 : 2 ≤ tmp.length := inv.tmp_len.symm ▸ Nat.le_trans (Nat.le_trans inv.nsz_le hsz_le) hcv
  have h0 : 0 < tmp.length := Nat.lt_of_lt_of_le (by decide) h2
  have h1 : 1 < tmp.length := Nat.lt_of_lt_of_le (by decide) h2; intro _ _ _ ot
  have hmap2 : (tmp.take 2).map BitVec.toNat = [(tmp[0]'h0).toNat, (tmp[1]'h1).toNat] := by
    cases tmp with
    | nil => cases h0
    | cons a tl => cases tl with
      | nil => simp at h1
      | cons b _ => rfl
  rw [hmap2] at hent; obtain ⟨jrl, hjrl, hjrl_eq⟩ := inv.found_iff.mp rfl
  have hnot_l_of_idx : ∀ j (hj : j < 2), tmp[j]?.getD 0#32 ≠ rl →
      (tmp[j]?.getD 0#32).toNat < 2 * cv ∧ (tmp[j]?.getD 0#32).toNat ≠ l.toNat := by
    intro j hj hner
    refine ⟨inv.tmp_lt j hj, ?_⟩
    rcases inv.src j hj with h | ⟨_, _, _, hnel, _, _⟩
    · exact absurd h hner
    · intro heq; exact hnel (BitVec.eq_of_toNat_eq heq)
  have htk2 : ((tmp.take 2).map fun x => x.toNat / 2).length = 2 := by
    rw [List.length_map, List.length_take_of_le h2]
  have hnd2 := Lib.KissatBvKit.list_nodup_getElem_ne inv.nodup
    (htk2.symm ▸ (by decide : 0 < 2)) (htk2.symm ▸ (by decide : 1 < 2)) (by decide)
  simp only [List.getElem_map, List.getElem_take] at hnd2
  have hj_cases : jrl = 0 ∨ jrl = 1 := by
    cases jrl with | zero => exact Or.inl rfl | succ j' =>
      cases j' with | zero => exact Or.inr rfl | succ _ =>
        exact absurd hjrl (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
  rcases hj_cases with rfl | rfl
  · rw [List.getElem?_eq_getElem h0, Option.getD_some] at hjrl_eq
    have hot_eq : ot = tmp[1]'h1 := by
      dsimp only [ot]; rw [hjrl_eq]; exact bv32_xor_self_left rl (tmp[1]'h1)
    have h1_ne : tmp[1]?.getD 0#32 ≠ rl := by
      rw [List.getElem?_eq_getElem h1, Option.getD_some]
      intro h; rw [hjrl_eq, h] at hnd2; exact hnd2 rfl
    obtain ⟨hlt, hnel⟩ := hnot_l_of_idx 1 (by decide) h1_ne
    rw [List.getElem?_eq_getElem h1, Option.getD_some] at hlt hnel; rw [hot_eq]
    refine ⟨hlt, hnel, ?_, ?_⟩
    · rw [hjrl_eq] at hent; exact hent
    · rw [hjrl_eq] at hent
      exact els_entails_bin_subst (litEquiv_refl _ _) (litEquiv_refl _ _) (by
        refine els_entails_clause_subst (fun x hx => ?_) hent
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨rl.toNat, by simp, litEquiv_refl _ _⟩
        · exact ⟨(tmp[1]'h1).toNat, by simp, litEquiv_refl _ _⟩)
  · rw [List.getElem?_eq_getElem h1, Option.getD_some] at hjrl_eq
    have hot_eq : ot = tmp[0]'h0 := by
      dsimp only [ot]; rw [hjrl_eq]; exact bv32_xor_self_right (tmp[0]'h0) rl
    have h0_ne : tmp[0]?.getD 0#32 ≠ rl := by
      rw [List.getElem?_eq_getElem h0, Option.getD_some]
      intro h; rw [hjrl_eq, h] at hnd2; exact hnd2 rfl
    obtain ⟨hlt, hnel⟩ := hnot_l_of_idx 0 (by decide) h0_ne
    rw [List.getElem?_eq_getElem h0, Option.getD_some] at hlt hnel; rw [hot_eq]
    refine ⟨hlt, hnel, ?_, ?_⟩
    · rw [hjrl_eq] at hent
      refine els_entails_clause_subst (fun x hx => ?_) hent
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨(tmp[0]'h0).toNat, by simp, litEquiv_refl _ _⟩
      · exact ⟨rl.toNat, by simp, litEquiv_refl _ _⟩
    · rw [hjrl_eq] at hent; exact hent

private abbrev ElsArPostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (h0 : FullHdr) (vs0 : ArrVals) (l rl : BitVec 32) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
    SweepDenseFrame h0 h' → h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel →
    SweepHdrBounds h' → SweepDenseInvExceptL F0 F_cur h' vs' l.toNat →
    ArrLensOk h' sweepElsArArrs vs' →
    (∀ a : ArrayFieldTag, a ∉ sweepElsArArrs → vs' a = vs0 a) →
    vs'.repr = vs0.repr → vs'.lit_mark = vs0.lit_mark →
    vs'.scratch_buf = vs0.scratch_buf →
    arenaClauseRefs vs'.arena h'.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat →
    watchSize vs'.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat →
    (∀ k < watchSize vs0.watch_vec l.toNat, vs'.watch_stk[watchOff vs'.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?) →
    (∀ i < 64, i ≠ 24 → i ≠ 25 → vs'.glue_used[i]? = vs0.glue_used[i]?) →
    (r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64 ∨ r >>> 32 = 4#64) →
    (r >>> 32 = 2#64 → (r &&& 0xFFFFFFFF#64).toNat < 2 * h'.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, (r &&& 0xFFFFFFFF#64).toNat])) →
    (r >>> 32 = 3#64 → 3 ≤ (r &&& 0xFFFFFFFF#64).toNat ∧ (r &&& 0xFFFFFFFF#64).toNat < 0x80000000) →
    (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs vs' ⋆ R) m' → Q (r, ()) m'
private theorem elsAr_ret {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h0 hR : FullHdr} {vs0 vsR : ArrVals} {l rl : BitVec 32} {R : Mem 64 → Prop} {mR : Mem 64}
    {Q : Post [i64]} {r : BitVec 64} (st : ElsState F0 F_cur l.toNat h0 vs0 hR vsR)
    (hscr : vsR.scratch_buf = vs0.scratch_buf)
    (hszl : watchSize vsR.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat)
    (hcpyl : ∀ k < watchSize vs0.watch_vec l.toNat,
      vsR.watch_stk[watchOff vsR.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?)
    (hst : r >>> 32 = 0#64 ∨ r >>> 32 = 1#64 ∨ r >>> 32 = 2#64 ∨ r >>> 32 = 3#64 ∨ r >>> 32 = 4#64)
    (hst2 : r >>> 32 = 2#64 → (r &&& 0xFFFFFFFF#64).toNat < 2 * hR.cur_vars.toNat ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, (r &&& 0xFFFFFFFF#64).toNat]))
    (hst3 : r >>> 32 = 3#64 →
      3 ≤ (r &&& 0xFFFFFFFF#64).toNat ∧ (r &&& 0xFFFFFFFF#64).toNat < 0x80000000)
    (hmR : (Eq (hR.At hp) ⋆ ArrSet hR sweepElsArArrs vsR ⋆ R) mR)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) : Q (r, ()) mR :=
  hQ r hR vsR mR st.frame st.cur_vars st.fuel st.bounds st.inv st.lens st.unowned st.repr_eq
    st.lm_eq hscr st.refs hszl hcpyl st.gu_other hst hst2 hst3 hmR

/-! ## 3. Main Proof (Stepping Entry + Scan Loop to Inspect Post-Scan Branches) -/

private def elsArScanArrs : List ArrayFieldTag := [.arena, .values, .tmp_lits]
private def elsArScanRest : List ArrayFieldTag := sweepElsArArrs.filter (· ∉ elsArScanArrs)
private theorem elsAr_carve_scan (h : FullHdr) (vs : ArrVals) : ArrSet h sweepElsArArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
       array (t := i32) h.tmp_lits vs.tmp_lits ⋆ ArrSet h elsArScanRest vs) := by
  have hc := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    elsArScanArrs (by decide) sweepElsArArrs_nodup (by decide)
  rw [hc]
  simp only [elsArScanArrs, elsArScanRest, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; fperm

private abbrev ElsArScanMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (tmp : List (BitVec 32)) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.tmp_lits tmp ⋆ ArrSet h elsArScanRest vs ⋆ R) m
private theorem elsAr_unpack_scan {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) :
    ElsArScanMem hp h vs vs.tmp_lits R m := by
  rw [elsAr_carve_scan h vs] at hm; dsimp only [ElsArScanMem]; fperm hm
private theorem elsAr_pack_scan {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {tmp : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hm : ElsArScanMem hp h vs tmp R m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs { vs with tmp_lits := tmp } ⋆ R) m := by
  rw [elsAr_carve_scan h { vs with tmp_lits := tmp }]
  have hrest : ArrSet h elsArScanRest { vs with tmp_lits := tmp } = ArrSet h elsArScanRest vs := by
    arr_congr
  rw [hrest]; dsimp only [ElsArScanMem] at hm; fperm hm
private def elsArOneArr : List ArrayFieldTag := [.arena]
private def elsArOneRest : List ArrayFieldTag := sweepElsArArrs.filter (· ∉ elsArOneArr)
private theorem elsAr_carve_one (h : FullHdr) (vs : ArrVals) : ArrSet h sweepElsArArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ ArrSet h elsArOneRest vs) := by
  have hc := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    elsArOneArr (by decide) sweepElsArArrs_nodup (by decide)
  rw [hc]; simp only [elsArOneArr, elsArOneRest, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
private theorem elsAr_unpack_one {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ ArrSet h elsArOneRest vs ⋆ R) m := by
  rw [elsAr_carve_one h vs] at hm; fperm hm
private theorem elsAr_pack_one {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.arena ar ⋆ ArrSet h elsArOneRest vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs { vs with arena := ar } ⋆ R) m := by
  rw [elsAr_carve_one h' { vs with arena := ar }]
  have h1 : h'.arena = h.arena := congrArg FullHdrCfg.arena hcfg
  have hrest : ArrSet h' elsArOneRest { vs with arena := ar } = ArrSet h elsArOneRest vs := by
    rw [ArrSet.congr_hdr hcfg.symm]; arr_congr
  rw [h1, hrest]; fperm hm
private def elsArWatArrs : List ArrayFieldTag := [.watch_vec, .watch_stk]
private def elsArWatRest : List ArrayFieldTag := sweepElsArArrs.filter (· ∉ elsArWatArrs)
private theorem elsAr_carve_wat (h : FullHdr) (vs : ArrVals) : ArrSet h sweepElsArArrs vs =
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
       ArrSet h elsArWatRest vs) := by
  have hc := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    elsArWatArrs (by decide) sweepElsArArrs_nodup (by decide)
  rw [hc]; simp only [elsArWatArrs, elsArWatRest, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
private theorem elsAr_unpack_wat {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
      array (t := i32) h.watch_stk vs.watch_stk ⋆ ArrSet h elsArWatRest vs ⋆ R) m := by
  rw [elsAr_carve_wat h vs] at hm; fperm hm
private theorem elsAr_pack_wat {hp : BitVec 64} {h h' : FullHdr} {vs : ArrVals}
    {wvec wstk : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64} (hcfg : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ ArrSet h elsArWatRest vs ⋆ R) m) :
    (Eq (h'.At hp) ⋆ ArrSet h' sweepElsArArrs { vs with watch_vec := wvec, watch_stk := wstk } ⋆
      R) m := by
  rw [elsAr_carve_wat h' { vs with watch_vec := wvec, watch_stk := wstk }]
  have h1 : h'.watch_vec = h.watch_vec := congrArg FullHdrCfg.watch_vec hcfg
  have h2 : h'.watch_stk = h.watch_stk := congrArg FullHdrCfg.watch_stk hcfg
  have hrest : ArrSet h' elsArWatRest { vs with watch_vec := wvec, watch_stk := wstk } =
      ArrSet h elsArWatRest vs := by
    rw [ArrSet.congr_hdr hcfg.symm]; arr_congr
  rw [h1, h2, hrest]; fperm hm
private def elsArRwArrs : List ArrayFieldTag := [.arena, .tmp_lits]
private def elsArRwRest : List ArrayFieldTag := sweepElsArArrs.filter (· ∉ elsArRwArrs)
private theorem elsAr_carve_rw (h : FullHdr) (vs : ArrVals) : ArrSet h sweepElsArArrs vs =
      (array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
       ArrSet h elsArRwRest vs) := by
  have hc := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    elsArRwArrs (by decide) sweepElsArArrs_nodup (by decide)
  rw [hc]; simp only [elsArRwArrs, elsArRwRest, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
private theorem elsAr_unpack_rw {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h elsArRwRest vs ⋆ R) m := by
  rw [elsAr_carve_rw h vs] at hm; fperm hm
private theorem elsAr_pack_rw {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.arena ar ⋆ array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h elsArRwRest vs ⋆ R) m) :
    (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs { vs with arena := ar } ⋆ R) m := by
  rw [elsAr_carve_rw h { vs with arena := ar }]
  have hrest : ArrSet h elsArRwRest { vs with arena := ar } = ArrSet h elsArRwRest vs := by
    arr_congr
  rw [hrest]; fperm hm
private theorem elsAr_call_mark_added_raw {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {h : FullHdr} {vs0 vs : ArrVals} {lit : BitVec 32} {R : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hcv32 : h.cur_vars.toNat < 2 ^ 32) (hcv_fl : h.cur_vars.toNat ≤ vs.flags.length)
    (hgu64 : vs.glue_used.length = 64)
    (hgu_oth0 : ∀ i < 64, i ≠ 24 → i ≠ 25 → vs.glue_used[i]? = vs0.glue_used[i]?)
    (hm : (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m)
    (hk : ∀ (fl' gu' : List (BitVec 32)) (m' : Mem 64),
      let vs' := { vs with flags := fl', glue_used := gu' }
      fl'.length = vs.flags.length → gu'.length = 64 →
      (∀ i < 64, i ≠ 24 → i ≠ 25 → gu'[i]? = vs0.glue_used[i]?) →
      (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := []) "kissat_mark_added_literal"
        (Arg.var hp, Arg.var lit, ()) k) m := by
  have hsub : [.flags, .glue_used] ⊆ sweepElsArArrs := by decide
  have hcarve := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs)
    [.flags, .glue_used] hsub sweepElsArArrs_nodup (by decide)
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hcarve; rw [hcarve] at hm
  refine wp_call_of_spec _ k (hMarkAdd (hp, lit, ()) m _ X ?_)
  refine ⟨h, vs.flags, vs.glue_used,
    ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs ⋆ R,
    hcv32, hcv_fl, hgu64, by fperm hm, ?_⟩
  split
  · refine hk vs.flags vs.glue_used m rfl hgu64 hgu_oth0 ?_
    rw [hcarve]; exact hm
  · intro m'; dsimp only; intro hm'
    let v := lit.toNat / 2
    let fv := vs.flags[v]?.getD 0#32
    let fbit := if (lit &&& 1#32) ≠ 0#32 then 64#32 else 32#32
    let fl' := vs.flags.set v (fv ||| 8#32 ||| fbit)
    let gu' := if (fv &&& fbit) = 0#32 then extSet64List vs.glue_used 24
      (extGet64Val vs.glue_used 24 + 1#64) else vs.glue_used
    let vs' := { vs with flags := fl', glue_used := gu' }
    have hfl' : fl'.length = vs.flags.length := by simp [fl']
    have hgu' : gu'.length = 64 := by
      dsimp only [gu']
      by_cases h0 : (fv &&& fbit) = 0#32 <;> simp [h0, extSet64List, hgu64]
    have hgu_oth : ∀ i < 64, i ≠ 24 → i ≠ 25 → gu'[i]? = vs0.glue_used[i]? := by
      intro i hi h24 h25
      have heq : gu'[i]? = vs.glue_used[i]? := by
        dsimp only [gu']
        by_cases h0 : (fv &&& fbit) = 0#32
        · simp only [h0, ↓reduceIte]; unfold extSet64List
          rw [List.getElem?_set_ne (Ne.symm h25), List.getElem?_set_ne (Ne.symm h24)]
        · simp [h0]
      exact heq.trans (hgu_oth0 i hi h24 h25)
    have hcarve' := ArrSet.carve (h := h) (as := sweepElsArArrs) (vs := vs')
      [.flags, .glue_used] hsub sweepElsArArrs_nodup (by decide)
    simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hcarve'
    have hrest_eq : ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs' =
        ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs := by
      arr_congr
    refine hk fl' gu' m' hfl' hgu' hgu_oth ?_
    rw [hcarve', hrest_eq]
    have hsep : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆ array (t := i32) h.glue_used gu' ⋆
        (ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs ⋆ R)) =
        (Eq (h.At hp) ⋆ (array (t := i32) h.flags fl' ⋆ array (t := i32) h.glue_used gu' ⋆
          ArrSet h (sweepElsArArrs.filter (· ∉ [.flags, .glue_used])) vs) ⋆ R) := by fperm
    exact hsep ▸ hm'

/-! ## 4. Sub-AST Slices & `rfl` Decompositions -/

private c0_subexpr_slice! elsArPrologueSlice from kissat_sweep_substitute_arena_body at []
  cut [k_scan at [to_jnz, jnzF, to_group, entry, to_jnz 3, jnzF, to_group]]
private c0_subexpr! elsArScanGroupSub from kissat_sweep_substitute_arena_body at
  [to_jnz, jnzF, to_group, entry, to_jnz 3, jnzF, to_group]
private c0_subexpr_slice! elsArScanLoopSlice from elsArScanGroupSub at []
  cut [k_post at [body 0],
       k_iter at [entry, body 0, to_jnz, jnzT]]
private c0_subexpr! elsArScanIterSub from elsArScanGroupSub at [entry, body 0, to_jnz, jnzT]
private c0_subexpr_slice! elsArScanIterSlice from elsArScanIterSub at []
  cut [k_l at [to_group, entry, to_jnz, jnzT],
       k_else at [to_group, entry, to_jnz, jnzF]]
private c0_subexpr! elsArScanLSub from elsArScanIterSub at [to_group, entry, to_jnz, jnzT]
private c0_subexpr! elsArScanElseSub from elsArScanIterSub at [to_group, entry, to_jnz, jnzF]
private c0_subexpr! elsArPostScanSub from elsArScanGroupSub at [body 0]
private c0_subexpr_slice! elsArPostScanSlice from elsArPostScanSub at []
  cut [k_sat at [to_jnz, jnzT],
       k_unit at [to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT],
       k_bin at [to_jnz, jnzF, to_jnz, jnzT, to_jnz 2, jnzF, to_jnz, jnzT],
       k_rw at [to_jnz, jnzF, to_jnz, jnzT, to_jnz 2, jnzF, to_jnz, jnzF]]
private c0_subexpr! elsArSatSub from elsArPostScanSub at [to_jnz, jnzT]
private c0_subexpr! elsArUnitSub from elsArPostScanSub at
  [to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzT]
private c0_subexpr! elsArBinPreSub from elsArPostScanSub at
  [to_jnz, jnzF, to_jnz, jnzT, to_jnz 2, jnzF, to_jnz, jnzT]
private c0_subexpr_slice! elsArBinPreSlice from elsArBinPreSub at []
  cut [k_bin_loop at [to_group]]
private c0_subexpr! elsArBinSub from elsArBinPreSub at [to_group]
private c0_subexpr_slice! elsArBinLoopSlice from elsArBinSub at []
  cut [k_tail at [body 0],
       k_op_iter at [entry, body 0, to_jnz, jnzT]]
private c0_subexpr! elsArBinTailSub from elsArBinSub at [body 0]
private c0_subexpr! elsArBinOpIterSub from elsArBinSub at [entry, body 0, to_jnz, jnzT]
private c0_subexpr_slice! elsArBinOpIterSlice from elsArBinOpIterSub at []
  cut [k_shift at [to_group, entry, to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzT]]
private c0_subexpr! elsArBinShiftSub from elsArBinOpIterSub at
  [to_group, entry, to_jnz, jnzF, to_jnz, jnzT, to_jnz, jnzT]
private c0_subexpr! elsArRewriteSub from elsArPostScanSub at
  [to_jnz, jnzF, to_jnz, jnzT, to_jnz 2, jnzF, to_jnz, jnzF]
private c0_subexpr_slice! elsArRewriteCopySlice from elsArRewriteSub at []
  cut [k_post_cp at [body 0, to_jnz, jnzF]]
private c0_subexpr! elsArRewritePostCpSub from elsArRewriteSub at [body 0, to_jnz, jnzF]
private c0_subexpr_slice! elsArRewritePostCpSlice from elsArRewritePostCpSub at []
  cut [k_shrink at [body 0],
       k_mark_lp at [entry, to_jnz, jnzT]]
private c0_subexpr! elsArMarkLoopSub from elsArRewritePostCpSub at [entry, to_jnz, jnzT]
private c0_subexpr! elsArShrinkSub from elsArRewritePostCpSub at [body 0]
private theorem elsArRewritePostCpSub_decomp (hp : Val i64) (cr : Val i32) (pAr : Val i64)
    (hdr sz32 : Val i32) (pTmp : Val i64) (repr1 : Val .bool) (nsz1 kL : Val i32) :
    elsArRewritePostCpSub hp cr pAr hdr sz32 pTmp repr1 nsz1 kL =
      elsArRewritePostCpSlice hdr kL (elsArShrinkSub cr pAr hdr sz32 repr1 nsz1)
        (fun Jma => elsArMarkLoopSub hp pTmp nsz1 Jma) := rfl
private theorem elsArRewriteSub_decomp (hp : Val i64) (cr : Val i32) (pAr : Val i64)
    (hdr sz32 : Val i32) (pTmp : Val i64) (repr1 : Val .bool) (nsz1 : Val i32) :
    elsArRewriteSub hp cr pAr hdr sz32 pTmp repr1 nsz1 = elsArRewriteCopySlice cr pAr pTmp nsz1
        (fun kL => elsArRewritePostCpSub hp cr pAr hdr sz32 pTmp repr1 nsz1 kL) := rfl
private theorem elsArBinOpIterSub_decomp (hp : Val i64) (cr rl ot : Val i32)
    (pWvec pWstk ooff osz : Val i64) (Jout : Tup Cont [[i64, .bool]]) (Jop : Tup Cont [[i64]])
    (op : Val i64) : elsArBinOpIterSub hp cr rl ot pWvec pWstk ooff osz Jout Jop op =
      elsArBinOpIterSlice cr pWstk ooff osz Jout Jop op
        (elsArBinShiftSub hp rl ot pWvec pWstk ooff osz Jout op) := rfl
private theorem elsArBinSub_decomp (hp : Val i64) (cr rl : Val i32) (pAr : Val i64)
    (hdr sz32 ot : Val i32) (pWvec pWstk ooff osz : Val i64) :
    elsArBinSub hp cr rl pAr hdr sz32 ot pWvec pWstk ooff osz =
      elsArBinLoopSlice osz (fun repl => elsArBinTailSub hp cr rl pAr hdr sz32 ot repl)
        (fun Jout Jop op => elsArBinOpIterSub hp cr rl ot pWvec pWstk ooff osz Jout Jop op) := rfl
private theorem elsArBinPreSub_decomp (hp : Val i64) (cr rl : Val i32) (pAr : Val i64)
    (hdr sz32 : Val i32) (pTmp : Val i64) : elsArBinPreSub hp cr rl pAr hdr sz32 pTmp =
      elsArBinPreSlice hp rl pTmp (fun ot pWvec pWstk ooff osz =>
          elsArBinSub hp cr rl pAr hdr sz32 ot pWvec pWstk ooff osz) := rfl
private theorem elsArPostScanSub_decomp (hp : Val i64) (cr rl : Val i32) (pAr : Val i64)
    (hdr sz32 : Val i32) (pTmp : Val i64) (sat1 repr1 found1 : Val .bool) (nsz1 : Val i32) :
    elsArPostScanSub hp cr rl pAr hdr sz32 pTmp sat1 repr1 found1 nsz1 =
      elsArPostScanSlice hp sat1 found1 nsz1 (elsArSatSub hp cr pAr hdr sz32) (elsArUnitSub hp pTmp)
        (elsArBinPreSub hp cr rl pAr hdr sz32 pTmp)
        (elsArRewriteSub hp cr pAr hdr sz32 pTmp repr1 nsz1) := rfl
private theorem elsArScanIterSub_decomp (hp : Val i64) (cr l rl : Val i32)
    (pAr pVals pTmp : Val i64) (Jout : Tup Cont [[.bool, .bool, .bool, i32, i32]])
    (Jlp : Tup Cont [[.bool, .bool, i32, i32]]) (rwL fL : Val .bool) (nszL kL : Val i32) :
    elsArScanIterSub hp cr l rl pAr pVals pTmp Jout Jlp rwL fL nszL kL =
      elsArScanIterSlice cr l pAr Jlp kL (fun Jstep => elsArScanLSub hp rl pTmp rwL nszL Jstep)
        (fun other Jstep =>
          elsArScanElseSub hp rl pVals pTmp Jout rwL fL nszL kL other Jstep) := rfl
private theorem elsArScanGroupSub_decomp (hp : Val i64) (cr l rl : Val i32) (pAr : Val i64)
    (hdr sz32 : Val i32) (pVals pTmp : Val i64) :
    elsArScanGroupSub hp cr l rl pAr hdr sz32 pVals pTmp = elsArScanLoopSlice sz32
        (fun sat1 repr1 found1 nsz1 =>
          elsArPostScanSub hp cr rl pAr hdr sz32 pTmp sat1 repr1 found1 nsz1)
        (fun Jout Jlp rwL fL nszL kL =>
          elsArScanIterSub hp cr l rl pAr pVals pTmp Jout Jlp rwL fL nszL kL) := rfl
private theorem elsAr_body_eq (hp : Val i64) (cr l rl : Val i32) :
    kissat_sweep_substitute_arena_body Val Cont (hp, cr, l, rl, ()) = elsArPrologueSlice hp cr
        (fun pAr hdr sz32 pVals pTmp => elsArScanGroupSub hp cr l rl pAr hdr sz32 pVals pTmp) := rfl

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArRewritePostCpSub elsArRewriteSub elsArBinOpIterSub elsArBinSub
  elsArBinPreSub elsArPostScanSub elsArScanIterSub elsArScanGroupSub
private theorem elsAr_rw_perm {H A T R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ (T ⋆ (R1 ⋆ R2)))) m) : (H ⋆ A ⋆ T ⋆ R1 ⋆ R2) m := by
  fperm hm
private theorem elsAr_mark_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {hp : BitVec 64} {h0 : FullHdr} {vs0 vs1 : ArrVals} {arL : List (BitVec 32)}
    {nsz1 : BitVec 32} {R : Mem 64 → Prop} {mL : Mem 64} {Jma : Tup Cont [[i32]]}
    (hcv32 : h0.cur_vars.toNat < 2 ^ 32) (hcv_le : h0.cur_vars.toNat ≤ h0.max_vars.toNat)
    (hnsz_le_cv : nsz1.toNat ≤ h0.cur_vars.toNat) (htl : vs1.tmp_lits.length = h0.max_vars.toNat)
    (hfl_len : vs1.flags.length = h0.max_vars.toNat) (hgu_len : vs1.glue_used.length = 64)
    (hgu_oth : ∀ i < 64, i ≠ 24 → i ≠ 25 → vs1.glue_used[i]? = vs0.glue_used[i]?)
    (hmL : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆
      array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆ ArrSet h0 elsArRwRest vs1 ⋆ R) mL)
    (hJma : ∀ (km : BitVec 32) (flM guM : List (BitVec 32)) mM,
      flM.length = h0.max_vars.toNat → guM.length = 64 →
      (∀ i < 64, i ≠ 24 → i ≠ 25 → guM[i]? = vs0.glue_used[i]?) →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆
        array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆
        ArrSet h0 elsArRwRest { vs1 with flags := flM, glue_used := guM } ⋆ R) mM →
      Jma.1 (km, ()) mM) :
    wp Γ Q X (elsArMarkLoopSub hp h0.tmp_lits nsz1 Jma) mL := by
  unfold elsArMarkLoopSub
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32) × List (BitVec 32))
    (fun s => s.1) (fun s => nsz1.toNat - s.1.toNat)
    (fun (km, flM, guM) mM => km.toNat ≤ nsz1.toNat ∧
      flM.length = h0.max_vars.toNat ∧ guM.length = 64 ∧
      (∀ i < 64, i ≠ 24 → i ≠ 25 → guM[i]? = vs0.glue_used[i]?) ∧
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆ array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆
        ArrSet h0 elsArRwRest { vs1 with flags := flM, glue_used := guM } ⋆ R) mM) ?_ ?_
  · intro _ hJml
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJml (0#32, vs1.flags, vs1.glue_used) mL
          ⟨Nat.zero_le _, hfl_len, hgu_len, hgu_oth, hmL⟩
  · rintro _ ⟨km, flM, guM⟩ mM ⟨hkm_le, hflM, hguM, hguOthM, hmM⟩ hJml
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hkm_lt : km.toNat < nsz1.toNat := by assumption
        have hkm1 : (km + 1).toNat = km.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
          exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hkm_lt hnsz_le_cv) hcv32)
        let vsM := { vs1 with flags := flM, glue_used := guM }
        have hmM_pk := elsAr_pack_rw (vs := vsM) hmM
        refine elsAr_call_mark_added_raw hMarkAdd (vs := { vsM with arena := arL })
          hcv32 (hflM.symm ▸ hcv_le) hguM hguOthM hmM_pk ?_
        intro flM' guM' mM'; dsimp only; intro hflM' hguM' hguOthM' hmM'
        have hmM'_u := elsAr_unpack_rw hmM'; clear hmM'
        sym =>
          fsteps_nogrp
          ftactic =>
            exact hJml (km + 1, flM', guM') mM'
              (by dsimp only; rw [hkm1]; exact ar_sub_lt_sub (Nat.lt_succ_self _) hkm_lt)
              ⟨hkm1 ▸ hkm_lt, by rwa [hflM] at hflM', hguM', hguOthM', hmM'_u⟩
      · ftactic => exact hJma km flM guM mM hflM hguM hguOthM hmM

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArMarkLoopSub
private theorem elsAr_shrink_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr}
    {vs0 vs1 vsM : ArrVals} {arL : List (BitVec 32)} {cr l rl sz32 nsz1 : BitVec 32}
    {repr1 : Bool} {R : Mem 64 → Prop} {mM : Mem 64} (stM : ElsState F0 F_cur l.toNat h0 vs0 h0 vsM)
    (hvsM_ar : vsM.arena = vs1.arena) (hvsM_tmp : vsM.tmp_lits = vs1.tmp_lits)
    (hvsM_wv : vsM.watch_vec = vs1.watch_vec) (hvsM_ws : vsM.watch_stk = vs1.watch_stk)
    (hvsM_scr : vsM.scratch_buf = vs0.scratch_buf)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vsM.arena h0.arena_len.toNat)
    (hng_cr : arenaClauseGarb vsM.arena cr.toNat = false) (hcr_bd : cr.toNat < vs1.arena.length)
    (harL : arL.length = h0.arena_cap.toNat)
    (hsz_c : arenaClauseSize vsM.arena cr.toNat = sz32.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vs1.arena.length)
    (h3n : 3 ≤ nsz1.toNat) (hnsz_le : nsz1.toNat ≤ sz32.toNat)
    (houtL : ∀ i, i < cr.toNat + 3 ∨ cr.toNat + 3 + nsz1.toNat ≤ i → arL[i]? = vsM.arena[i]?)
    (hcpL : ∀ j < nsz1.toNat, arL[cr.toNat + 3 + j]? = vs1.tmp_lits[j]?)
    (hmap : ElsTmpOk h0.max_vars.toNat h0.cur_vars.toNat vs1.tmp_lits nsz1.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs1.tmp_lits.take nsz1.toNat).map BitVec.toNat)))
    (hszl1 : watchSize vs1.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat)
    (hcpyl1 : ∀ k < watchSize vs0.watch_vec l.toNat,
      vs1.watch_stk[watchOff vs1.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?)
    (hmM : (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆
      array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆ ArrSet h0 elsArRwRest vsM ⋆ R) mM)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) :
    wp Γ Q X (elsArShrinkSub cr h0.arena (vs1.arena[cr.toNat]'hcr_bd) sz32 repr1 nsz1) mM := by
  have hmv := stM.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have har_len : vs1.arena.length = h0.arena_cap.toNat := by
    rw [← hvsM_ar]; exact stM.lens .arena (by decide)
  have hnl := hmap.nsz_le; have hcl := hmap.cv_le
  have hcr_bdM : cr.toNat < vsM.arena.length := hvsM_ar ▸ hcr_bd; unfold elsArShrinkSub
  refine wp_join_state0
    (fun (arF : List (BitVec 32)) (mF : Mem 64) =>
      ElsState F0 F_cur l.toNat h0 vs0 h0 { vsM with arena := arF } ∧
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arF ⋆
        array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆ ArrSet h0 elsArRwRest vsM ⋆ R) mF) ?_ ?_
  · rintro _ arF mF ⟨stF, hmF⟩
    rw [Blocks.get_here]
    refine wp_join_state1 (fun hi : BitVec 64 => hi)
      (fun hi mJ => (hi = 3#64 ∨ hi = 4#64) ∧ mJ = mF) ?_ ?_
    · rintro _ hi mJ ⟨hhi_c, rfl⟩
      rw [Blocks.get_here]; dsimp only
      have hnsz31 : nsz1.toNat < 2 ^ 31 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hnl hcl) hmv) (by decide)
      have hhi32 : hi.toNat < 2 ^ 32 := by rcases hhi_c with rfl | rfl <;> decide
      obtain ⟨hshr', hand'⟩ := bv64_pack_hi_lo (hi := hi) (lo := nsz1 &&& 2147483647#32) hhi32
      have hshr_eq : ((hi <<< (OfNat.ofNat 32 : Nat)) |||
          BitVec.setWidth 64 (nsz1 &&& 2147483647)) >>> 32 = hi := hshr'
      have hand_eq : (((hi <<< (OfNat.ofNat 32 : Nat)) |||
          BitVec.setWidth 64 (nsz1 &&& 2147483647)) &&& 0xFFFFFFFF#64).toNat = nsz1.toNat :=
        hand'.trans (by
          rw [show (2147483647#32 : BitVec 32) = 0x7FFFFFFF#32 from rfl,
            Common.bv32_and_7fffffff_of_lt hnsz31])
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [← hvsM_tmp] at hmF; have hmF_pk := elsAr_pack_rw (vs := vsM) hmF
          exact elsAr_ret stF hvsM_scr (by dsimp only; rw [hvsM_wv]; exact hszl1)
            (fun k hk => by dsimp only; rw [hvsM_wv, hvsM_ws]; exact hcpyl1 k hk)
            (by rw [hshr_eq]; rcases hhi_c with rfl | rfl <;> simp)
            (fun h => by rw [hshr_eq] at h; rcases hhi_c with rfl | rfl <;> cases h)
            (fun _ => by rw [hand_eq]; exact ⟨h3n, hnsz31⟩) hmF_pk hQ
    · intro _ _
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨Or.inr rfl, rfl⟩
        · ftactic => exact ⟨Or.inl rfl, rfl⟩
  · intro _ hJsh
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hnsz_lt_sz : nsz1.toNat < sz32.toNat := by assumption
        have hsh_pair := elsAr_shrink_ok stM hcr_ref hng_cr hcr_bdM harL hsz_c h3n
          hnsz_lt_sz houtL hcpL hmap hent
        have hhdr_m : arenaHdr vsM.arena cr.toNat = vs1.arena[cr.toNat]'hcr_bd := by
          unfold arenaHdr; simp only [hvsM_ar, List.getElem?_eq_getElem hcr_bd, Option.getD_some]
        have hhdr_elem : vsM.arena[cr.toNat]'hcr_bdM = vs1.arena[cr.toNat]'hcr_bd := by
          simp [hvsM_ar]
        sym =>
          fsteps_nogrp; ftactic =>
            rename_i _ arB harB_eq _ _ mB arB2 harB2_eq _ hmB
            refine wp_join_state0
              (fun (arF : List (BitVec 32)) (mF : Mem 64) =>
                ElsState F0 F_cur l.toNat h0 vs0 h0 { vsM with arena := arF } ∧
                (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arF ⋆
                  array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆ ArrSet h0 elsArRwRest vsM ⋆ R) mF)
              (fun _ arF mF ⟨stF, hmF⟩ => by rw [Blocks.get_here]; exact hJsh arF mF ⟨stF, hmF⟩) ?_
            intro _ hJsh2
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hsh0 : (vs1.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) = 0#32 := by assumption
                rename_i _ arS1 harS1_eq _ _ mS arS2 harS2_eq _ hmS
                refine hJsh2 arS2 mS ⟨?_, elsAr_rw_perm hmS⟩
                have hst0 := (hsh_pair.1 (hhdr_elem.symm ▸ hsh0)).1
                have heq_ar : arS2 =
                    (((arL.set (cr.toNat + 2) nsz1).set (cr.toNat + 1) 2#32).set cr.toNat
                      (arenaHdr vsM.arena cr.toNat ||| 0x00800000#32)).set
                      (cr.toNat + 3 + sz32.toNat - 1) 0xFFFFFFFF#32 := by
                  rw [harS2_eq, harS1_eq, harB2_eq, harB_eq, hhdr_m]; congr 1
                  have hsz_pos : 1 ≤ sz32.toNat :=
                    Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans h3n hnsz_le)
                  rw [Nat.add_sub_assoc hsz_pos, Nat.add_assoc cr.toNat 3,
                    show 3 + (sz32.toNat - 1) = sz32.toNat + 2 by
                      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_assoc, Nat.add_comm 1,
                        Nat.sub_add_cancel hsz_pos, Nat.add_comm],
                    ← Nat.add_assoc]
                rwa [heq_ar]
              · ftactic =>
                have hsh1 : (vs1.arena[cr.toNat]'hcr_bd &&& 0x00800000#32) ≠ 0#32 := by assumption
                refine hJsh2 arB2 mB ⟨?_, elsAr_rw_perm hmB⟩
                have hst1 := (hsh_pair.2 (hhdr_elem.symm ▸ hsh1)).1; rwa [harB2_eq, harB_eq]
      · ftactic =>
        have hnsz_eq_sz : nsz1.toNat = sz32.toNat :=
          Nat.le_antisymm hnsz_le (Nat.not_lt.mp ‹¬ nsz1.toNat < sz32.toNat›)
        exact hJsh arL mM
          ⟨(elsAr_same_ok stM hcr_ref harL hsz_c hnsz_eq_sz houtL hcpL hmap hent).1, hmM⟩

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArShrinkSub
private theorem elsAr_rewrite_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 vs1 : ArrVals}
    {cr l rl sz32 nsz1 : BitVec 32} {repr1 : Bool} {R : Mem 64 → Prop} {m1 : Mem 64}
    (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs1)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs1.arena h0.arena_len.toNat)
    (hng_cr : arenaClauseGarb vs1.arena cr.toNat = false) (hcr_bd : cr.toNat < vs1.arena.length)
    (hsz_c : arenaClauseSize vs1.arena cr.toNat = sz32.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vs1.arena.length)
    (h3n : 3 ≤ nsz1.toNat) (hnsz_le : nsz1.toNat ≤ sz32.toNat)
    (hmap : ElsTmpOk h0.max_vars.toNat h0.cur_vars.toNat vs1.tmp_lits nsz1.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs1.tmp_lits.take nsz1.toNat).map BitVec.toNat)))
    (hscr1 : vs1.scratch_buf = vs0.scratch_buf)
    (hszl1 : watchSize vs1.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat)
    (hcpyl1 : ∀ k < watchSize vs0.watch_vec l.toNat,
      vs1.watch_stk[watchOff vs1.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?)
    (hm1 : (Eq (h0.At hp) ⋆ ArrSet h0 sweepElsArArrs vs1 ⋆ R) m1)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) : wp Γ Q X
      (elsArRewriteSub hp cr h0.arena (vs1.arena[cr.toNat]'hcr_bd) sz32 h0.tmp_lits repr1 nsz1)
      m1 := by
  rw [elsArRewriteSub_decomp]
  have har_len : vs1.arena.length = h0.arena_cap.toNat := st1.lens .arena (by decide)
  have htl := hmap.tmp_len; have hcl := hmap.cv_le; have hnl := hmap.nsz_le
  have hmv := st1.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hfl_len : vs1.flags.length = h0.max_vars.toNat := st1.lens .flags (by decide)
  have hgu_len : vs1.glue_used.length = 64 := st1.lens .glue_used (by decide)
  have hm1_u := elsAr_unpack_rw hm1; clear hm1; unfold elsArRewriteCopySlice
  refine wp_while_state1 (t := i32) (α := BitVec 32 × List (BitVec 32))
    (fun s => s.1) (fun s => nsz1.toNat - s.1.toNat)
    (fun (k, arL) mL => k.toNat ≤ nsz1.toNat ∧ arL.length = h0.arena_cap.toNat ∧
      (∀ i, i < cr.toNat + 3 ∨ cr.toNat + 3 + k.toNat ≤ i → arL[i]? = vs1.arena[i]?) ∧
      (∀ j < k.toNat, arL[cr.toNat + 3 + j]? = vs1.tmp_lits[j]?) ∧
      (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆ array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆
        ArrSet h0 elsArRwRest vs1 ⋆ R) mL) ?_ ?_
  · intro _ hJcp
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJcp (0#32, vs1.arena) m1 ⟨Nat.zero_le _, har_len, (fun _ _ => rfl),
          (fun _ hj => by cases hj), hm1_u⟩
  · rintro _ ⟨kL, arL⟩ mL ⟨hk_le, harL, houtL, hcpL, hmL⟩ hJcp
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hk_lt : kL.toNat < nsz1.toNat := by assumption
        have hk1 : (kL + 1).toNat = kL.toNat + 1 :=
          ar_bv32_add1 hk_lt (Nat.le_trans hnl hcl) st1.bounds.dense.max_vars_lt
        rename_i mS arS harS_eq harS_len hmS
        have harL_bd : cr.toNat + 3 + kL.toNat < arL.length :=
          harL.symm ▸ har_len ▸ ar_lit_lt (Nat.lt_of_lt_of_le hk_lt hnsz_le) hsz_bd
        refine hJcp (kL + 1, arS) mS
          (by dsimp only; rw [hk1]; exact ar_sub_lt_sub (Nat.lt_succ_self _) hk_lt)
          ⟨hk1 ▸ hk_lt, by rw [harS_len, harL], ?_, ?_, elsAr_rw_perm hmS⟩
        · intro i hi; rw [hk1] at hi
          have hne : cr.toNat + kL.toNat + 3 ≠ i := by
            rw [← ar_comm_3]
            rcases hi with h | h
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
            · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self _) _) h)
          rw [harS_eq, List.getElem?_set_ne hne]
          exact houtL i (hi.imp_right fun h => Nat.le_trans (Nat.le_succ _) h)
        · intro j hj; rw [hk1] at hj
          by_cases hjk : j = kL.toNat
          · subst hjk
            have htl_k : kL.toNat < vs1.tmp_lits.length :=
              htl.symm ▸ Nat.lt_of_lt_of_le hk_lt (Nat.le_trans hnl hcl)
            rw [harS_eq, ar_comm_3, List.getElem?_set_self (ar_comm_3 cr.toNat kL.toNat ▸ harL_bd),
              List.getElem?_eq_getElem htl_k]
          · have hne : cr.toNat + kL.toNat + 3 ≠ cr.toNat + 3 + j := by
              rw [← ar_comm_3]; exact fun heq => hjk (Nat.add_left_cancel heq).symm
            rw [harS_eq, List.getElem?_set_ne hne]; exact hcpL j (ar_lt_of_lt_succ_ne hj hjk)
      · ftactic =>
        rw [elsArRewritePostCpSub_decomp]
        have hk_eq : kL.toNat = nsz1.toNat :=
          Nat.le_antisymm hk_le (Nat.not_lt.mp ‹¬ kL.toNat < nsz1.toNat›)
        rw [hk_eq] at houtL hcpL; unfold elsArRewritePostCpSlice
        refine wp_join_state1 (fun (s : BitVec 32 × List (BitVec 32) × List (BitVec 32)) => s.1)
          (fun (_, flM, guM) mM =>
            flM.length = h0.max_vars.toNat ∧ guM.length = 64 ∧
            (∀ i < 64, i ≠ 24 → i ≠ 25 → guM[i]? = vs0.glue_used[i]?) ∧
            (Eq (h0.At hp) ⋆ array (t := i32) h0.arena arL ⋆
              array (t := i32) h0.tmp_lits vs1.tmp_lits ⋆
              ArrSet h0 elsArRwRest { vs1 with flags := flM, glue_used := guM } ⋆ R) mM) ?_ ?_
        · rintro _ ⟨_, flM, guM⟩ mM ⟨hflM, hguM, hguOthM, hmM⟩
          rw [Blocks.get_here]
          let vsM : ArrVals := (vs1.set .flags flM).set .glue_used guM
          have hvsM_eq : ({ vs1 with flags := flM, glue_used := guM } : ArrVals) = vsM := rfl
          rw [hvsM_eq] at hmM
          have stM : ElsState F0 F_cur l.toNat h0 vs0 h0 vsM :=
            { frame := st1.frame, cur_vars := st1.cur_vars, fuel := st1.fuel, bounds := st1.bounds,
              inv := els_exceptL_congr st1.inv rfl rfl rfl rfl st1.inv.cur_level_zero rfl
                st1.inv.trail_ok.inconsistent_sound rfl rfl rfl rfl rfl rfl rfl rfl rfl
                st1.inv.lit_marks_clear,
              lens := arrLensOk_set (arrLensOk_set st1.lens .flags flM hflM) .glue_used guM hguM,
              unowned := fun a ha =>
                (arrVals_get_set_ne_of_not_mem (b := .glue_used) ha (by decide) guM).trans
                  ((arrVals_get_set_ne_of_not_mem (b := .flags) ha (by decide) flM).trans
                    (st1.unowned a ha)),
              repr_eq := st1.repr_eq, lm_eq := st1.lm_eq, gu_other := hguOthM, refs := st1.refs }
          exact elsAr_shrink_wp stM rfl rfl rfl rfl hscr1 hcr_ref hng_cr hcr_bd harL hsz_c hsz_bd
            h3n hnsz_le houtL hcpL hmap hent hszl1 hcpyl1 hmM hQ
        · intro Jma hJma
          sym =>
            fsteps_nogrp
            · ftactic =>
              exact elsAr_mark_loop_wp hMarkAdd
                (Nat.lt_trans (Nat.lt_of_le_of_lt hcl hmv) (by decide)) hcl hnl htl hfl_len
                hgu_len st1.gu_other hmL (Jma := (Jma, ()))
                (fun km flM guM mM h1 h2 h3 h4 => hJma (km, flM, guM) mM ⟨h1, h2, h3, h4⟩)
            · ftactic =>
              exact hJma (kL, vs1.flags, vs1.glue_used) mL ⟨hfl_len, hgu_len, st1.gu_other, hmL⟩
private theorem denseWatchSliceOk_cast {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {l off1 off2 sz1 sz2 : Nat} (hoff : off1 = off2) (hsz : sz1 = sz2)
    (h : DenseWatchSliceOk F_cur cv al ar wstk l off1 sz1) :
    DenseWatchSliceOk F_cur cv al ar wstk l off2 sz2 := hoff ▸ hsz ▸ h

private abbrev ElsBinP (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64)
    (l : BitVec 32) (h0 : FullHdr) (vs0 vs1 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop :=
  ElsState F0 F_cur l.toNat h0 vs0 h vs ∧
  vs.arena = vs1.arena ∧ vs.scratch_buf = vs0.scratch_buf ∧
  watchSize vs.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat ∧
  (∀ k < watchSize vs0.watch_vec l.toNat,
    vs.watch_stk[watchOff vs.watch_vec l.toNat + k]? =
      vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?) ∧
  (Eq (h.At hp) ⋆ ArrSet h sweepElsArArrs vs ⋆ R) m
private theorem elsAr_bin_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 hA : FullHdr}
    {vs0 vs1 vsA : ArrVals} {cr l rl ot sz32 : BitVec 32} {repl : Bool}
    {R : Mem 64 → Prop} {mA : Mem 64}
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs1.arena h0.arena_len.toNat)
    (hcr_bd : cr.toNat < vs1.arena.length)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hot_lt : ot.toNat < 2 * h0.cur_vars.toNat) (hot_ne_l : ot.toNat ≠ l.toNat)
    (hent_rl_ot : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, ot.toNat]))
    (hent_ot_rl : (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat, rl.toNat]))
    (hbinA : ElsBinP F0 F_cur hp l h0 vs0 vs1 R hA vsA mA)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) :
    wp Γ Q X (elsArBinTailSub hp cr rl h0.arena (vs1.arena[cr.toNat]'hcr_bd) sz32 ot repl) mA := by
  obtain ⟨stA, harA, hscrA, hszlA, hcpylA, hmA⟩ := hbinA
  have hrl30 : rl.toNat < 2 ^ 30 := by
    have hmvA := stA.bounds.dense.max_vars_lt
    have hcvA := stA.bounds.dense.cur_vars_le; rw [stA.cur_vars] at hcvA
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hrl_lt (Nat.mul_le_mul_left 2 hcvA))
      (Nat.le_trans (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hmvA Nat.zero_lt_two)) (by decide))
  obtain ⟨hbin_rl, hne_rl_sent, hpay_rl⟩ := els_bv32_bin_word_props hrl30
  let binP := ElsBinP F0 F_cur hp l h0 vs0 vs1 R
  unfold elsArBinTailSub
  refine wp_join_state0 (fun (s : FullHdr × ArrVals) mB => binP s.1 s.2 mB) ?_ ?_
  · rintro _ ⟨hB, vsB⟩ mB ⟨stB, harB, hscrB, hszlB, hcpylB, hmB⟩
    rw [Blocks.get_here]
    refine wp_join_state0 (fun (s : FullHdr × ArrVals) mC => binP s.1 s.2 mC) ?_ ?_
    · rintro _ ⟨hC, vsC⟩ mC ⟨stC, harC, hscrC, hszlC, hcpylC, hmC⟩
      rw [Blocks.get_here]; have hmC_u := elsAr_unpack_one hmC; clear hmC
      have harC_cr : cr.toNat < vsC.arena.length := by rw [harC]; exact hcr_bd
      have hcr_refC : cr.toNat ∈ arenaClauseRefs vsC.arena hC.arena_len.toNat := by
        rw [harC, stC.frame.arena_len]; exact hcr_ref
      have hhdrC : arenaHdr vsC.arena cr.toNat = vs1.arena[cr.toNat]'hcr_bd := by
        unfold arenaHdr; rw [harC, List.getElem?_eq_getElem hcr_bd, Option.getD_some]
      have har_ptrC : hC.arena = h0.arena := congrArg FullHdrCfg.arena stC.frame.hdr.cfg
      sym =>
        fsteps_nogrp
        ftactic =>
          rename_i arG harG_eq _ _ mG hmG
          let hC1 := hC.set_num_binary (hC.num_binary + 1#64)
          let hC2 := hC1.set_arena_garbage (hC.arena_garbage + 3#64 + BitVec.setWidth 64 sz32)
          have stC1 := elsState_set_num_binary stC (hC.num_binary + 1#64)
          have harG_eq' : arG = vsC.arena.set cr.toNat
              (arenaHdr vsC.arena cr.toNat ||| 0x00080000#32) := by rw [harG_eq, hhdrC]
          have stG : ElsState F0 F_cur l.toNat h0 vs0 hC2 { vsC with arena := arG } := by
            rw [harG_eq']; exact (elsState_markGarb stC1 hcr_refC _).1
          obtain ⟨hshr2, hand2⟩ := bv64_pack_hi_lo (hi := 2#64) (lo := ot) (by decide)
          have hshr2_eq : (((2 : BitVec 64) <<< (OfNat.ofNat 32 : Nat)) |||
              BitVec.setWidth 64 ot) >>> 32 = 2#64 := hshr2
          have hand2_eq : ((((2 : BitVec 64) <<< (OfNat.ofNat 32 : Nat)) |||
              BitVec.setWidth 64 ot) &&& 0xFFFFFFFF#64).toNat = ot.toNat := hand2
          have hmG_pk := elsAr_pack_one (h := hC) (h' := hC2) (vs := vsC) (by rfl) (by fperm hmG)
          exact elsAr_ret stG hscrC hszlC hcpylC
            (by rw [hshr2_eq]; exact Or.inr (Or.inr (Or.inl rfl)))
            (fun _ => by rw [hand2_eq, stG.cur_vars]; exact ⟨hot_lt, hent_rl_ot⟩)
            (fun h => by rw [hshr2_eq] at h; cases h) hmG_pk hQ
    · intro _ hJred
      sym =>
        fsteps_nogrp
        · ftactic =>
          refine wp_join_state0
            (fun (hF : FullHdr) (mF : Mem 64) =>
              ElsState F0 F_cur l.toNat h0 vs0 hF vsB ∧
              (Eq (hF.At hp) ⋆ ArrSet hF sweepElsArArrs vsB ⋆ R) mF) ?_ ?_
          · rintro _ hF mF ⟨stF, hmF⟩
            rw [Blocks.get_here]; exact hJred (hF, vsB) mF ⟨stF, harB, hscrB, hszlB, hcpylB, hmF⟩
          · intro _ hJr
            sym =>
              fsteps_nogrp
              · ftactic =>
                rename_i mR hmR
                refine hJr (hB.set_num_redundant (hB.num_redundant - 1#64)) mR
                  ⟨elsState_set_num_redundant stB _, ?_⟩
                rw [ArrSet.congr_hdr (h := hB.set_num_redundant (hB.num_redundant - 1#64))
                  (h' := hB) rfl]
                fperm hmR
              · ftactic => exact hJr hB mB ⟨stB, hmB⟩
        · ftactic =>
          refine wp_join_state0
            (fun (hF : FullHdr) (mF : Mem 64) =>
              ElsState F0 F_cur l.toNat h0 vs0 hF vsB ∧
              (Eq (hF.At hp) ⋆ ArrSet hF sweepElsArArrs vsB ⋆ R) mF) ?_ ?_
          · rintro _ hF mF ⟨stF, hmF⟩
            rw [Blocks.get_here]
            refine els_call_mark_added_literal hMarkAdd stF hmF ?_
            intro fl1 gu1 m1'; dsimp only; intro st1' hm1'
            refine els_call_mark_added_literal hMarkAdd st1' hm1' ?_
            intro fl2 gu2 m2'; dsimp only; intro st2' hm2'
            exact hJred (hF, { vsB with flags := fl2, glue_used := gu2 }) m2'
              ⟨st2', harB, hscrB, hszlB, hcpylB, hm2'⟩
          · intro _ hJi
            sym =>
              fsteps_nogrp
              · ftactic =>
                rename_i mI hmI
                refine hJi (hB.set_num_irred (hB.num_irred - 1#64)) mI
                  ⟨elsState_set_num_irred stB _, ?_⟩
                rw [ArrSet.congr_hdr (h := hB.set_num_irred (hB.num_irred - 1#64)) (h' := hB) rfl]
                fperm hmI
              · ftactic => exact hJi hB mB ⟨stB, hmB⟩
  · intro _ hJpu
    sym =>
      fsteps_nogrp
      · ftactic => exact hJpu (hA, vsA) mA ⟨stA, harA, hscrA, hszlA, hcpylA, hmA⟩
      · ftactic =>
        refine els_call_push_watch_bin hPush stA hot_ne_l hbin_rl hne_rl_sent
          (by simpa only [show (2147483647 : BitVec 32) = 0x7FFFFFFF#32 from rfl,
                show (2147483648 : BitVec 32) = 0x80000000#32 from rfl, hpay_rl,
                stA.cur_vars] using hrl_lt)
          (by simpa only [show (2147483647 : BitVec 32) = 0x7FFFFFFF#32 from rfl,
                show (2147483648 : BitVec 32) = 0x80000000#32 from rfl,
                hpay_rl] using hent_ot_rl) hmA ?_
        intro ok hP vsP mP stP harP _ hscrP hothP hmP
        have ⟨hszlP, hcpylP⟩ := hothP (by rw [stA.cur_vars]; exact hl_lt)
        sym =>
          fsteps_nogrp
          · ftactic =>
            exact hJpu (hP, vsP) mP ⟨stP, harP.trans harA, hscrP.trans hscrA,
              hszlP.trans hszlA, fun k hk => (hcpylP k (hszlA ▸ hk)).trans (hcpylA k hk), hmP⟩
          · ftactic =>
            rename_i mO hmO
            refine hJpu (hP.set_oom 1#64, vsP) mO
              ⟨elsState_set_oom stP 1#64, harP.trans harA, hscrP.trans hscrA,
               hszlP.trans hszlA, fun k hk => (hcpylP k (hszlA ▸ hk)).trans (hcpylA k hk), ?_⟩
            rw [ArrSet.congr_hdr (h := hP.set_oom 1#64) (h' := hP) rfl]
            fperm hmO
private theorem elsAr_bin_shift_finish
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp ooff osz op mvi : BitVec 64}
    {h0 : FullHdr} {vs0 vs1 : ArrVals} {l rl ot : BitVec 32} {rem : Nat}
    {wstkM wstkF wvecF : List (BitVec 32)} {R : Mem 64 → Prop} {mF : Mem 64}
    (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs1)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hot_lt : ot.toNat < 2 * h0.cur_vars.toNat) (hot_ne_l : ot.toNat ≠ l.toNat)
    (hent_ot_rl : (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat, rl.toNat]))
    (hscr1 : vs1.scratch_buf = vs0.scratch_buf)
    (hszl1 : watchSize vs1.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat)
    (hcpyl1 : ∀ k < watchSize vs0.watch_vec l.toNat,
      vs1.watch_stk[watchOff vs1.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?)
    (hooff_eq : ooff.toNat = watchOff vs1.watch_vec ot.toNat)
    (hosz_eq : osz.toNat = watchSize vs1.watch_vec ot.toNat)
    (hbd_ot : watchOff vs1.watch_vec ot.toNat + watchSize vs1.watch_vec ot.toNat ≤ h0.wlen.toNat)
    (hwl_le : h0.wlen.toNat ≤ h0.wcap.toNat) (hwcap : h0.wcap.toNat < 2 * 2 ^ 28)
    (hop1_lt : op.toNat + 1 < osz.toNat) (hrem : osz.toNat - op.toNat = rem + 2)
    (hsl_pre : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
      ot.toNat ooff.toNat op.toNat)
    (hrest2 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
      ot.toNat (ooff.toNat + op.toNat + 2) rem)
    (_hmv_lo : op.toNat + 1 ≤ mvi.toNat) (hmv_eq : mvi.toNat + 1 = osz.toNat)
    (hwsM_len : wstkM.length = h0.wcap.toNat)
    (houtM : ∀ i, i < ooff.toNat + op.toNat ∨ ooff.toNat + mvi.toNat ≤ i →
      wstkM[i]? = vs1.watch_stk[i]?)
    (hnewM : wstkM[ooff.toNat + op.toNat]? = some ((rl &&& 0x7FFFFFFF#32) ||| 0x80000000#32))
    (hshM : ∀ j < mvi.toNat - (op.toNat + 1),
      wstkM[ooff.toNat + op.toNat + 1 + j]? = vs1.watch_stk[ooff.toNat + op.toNat + 2 + j]?)
    (hwstkF_ne : ∀ i, i ≠ ooff.toNat + mvi.toNat → wstkF[i]? = wstkM[i]?)
    (hwstkF_len : wstkF.length = wstkM.length)
    (hwvecF_eq : wvecF = vs1.watch_vec.set (2 * ot.toNat + 1) (BitVec.setWidth 32 (osz - 1#64)))
    (hmF : (Eq ((h0.set_wusable (h0.wusable + 1#64)).At hp) ⋆
      array (t := i32) h0.watch_vec wvecF ⋆ array (t := i32) h0.watch_stk wstkF ⋆
      ArrSet h0 elsArWatRest vs1 ⋆ R) mF) :
    ElsBinP F0 F_cur hp l h0 vs0 vs1 R (h0.set_wusable (h0.wusable + 1#64))
      { vs1 with watch_vec := wvecF, watch_stk := wstkF } mF := by
  have hmv := st1.bounds.dense.max_vars_lt; have hcv_le := st1.bounds.dense.cur_vars_le
  have hrl30 : rl.toNat < 2 ^ 30 :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hrl_lt (Nat.mul_le_mul_left 2 hcv_le))
      (Nat.le_trans (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left hmv Nat.zero_lt_two)) (by decide))
  obtain ⟨hbin_rl, hne_rl_sent, hpay_rl⟩ := els_bv32_bin_word_props hrl30
  have hwsF_len : wstkF.length = h0.wcap.toNat := by rw [hwstkF_len, hwsM_len]
  have houtF : ∀ i, i < watchOff vs1.watch_vec ot.toNat ∨
      watchOff vs1.watch_vec ot.toNat + watchSize vs1.watch_vec ot.toNat ≤ i →
      wstkF[i]? = vs1.watch_stk[i]? := fun i hi => by
    rw [← hooff_eq, ← hosz_eq] at hi
    have hne : i ≠ ooff.toNat + mvi.toNat := by
      rcases hi with h | h
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (hmv_eq ▸ Nat.lt_succ_self _) _) h)
    have hout_i : i < ooff.toNat + op.toNat ∨ ooff.toNat + mvi.toNat ≤ i :=
      hi.imp (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
        (fun h => Nat.le_trans (Nat.add_le_add_left (hmv_eq ▸ Nat.le_succ _) _) h)
    rw [hwstkF_ne i hne]; exact houtM i hout_i
  have hsl_preF : DenseWatchSliceOk F_cur h0.cur_vars.toNat
      h0.arena_len.toNat vs1.arena wstkF ot.toNat ooff.toNat op.toNat :=
    denseWatchSliceOk_relocate (fun k hk => by
      have hlt_op : ooff.toNat + k < ooff.toNat + op.toNat := Nat.add_lt_add_left hk _
      have hlt_mv : ooff.toNat + k < ooff.toNat + mvi.toNat :=
        Nat.lt_of_lt_of_le hlt_op (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ _) _hmv_lo) _)
      rw [hwstkF_ne _ (Nat.ne_of_lt hlt_mv)]; exact houtM (ooff.toNat + k) (Or.inl hlt_op)) hsl_pre
  have hsl_binF : DenseWatchSliceOk F_cur h0.cur_vars.toNat
      h0.arena_len.toNat vs1.arena wstkF ot.toNat ooff.toNat (op.toNat + 1) :=
    denseWatchSliceOk_append_bin (fun _ _ => rfl) hsl_preF (by
      have hlt : ooff.toNat + op.toNat < ooff.toNat + mvi.toNat :=
        Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) _hmv_lo) _
      rw [hwstkF_ne _ (Nat.ne_of_lt hlt)]; exact hnewM)
      hbin_rl hne_rl_sent (by rw [hpay_rl]; exact hrl_lt) (by rw [hpay_rl]; exact hent_ot_rl)
  have hrem_eq : rem = osz.toNat - (op.toNat + 2) := by rw [← Nat.sub_sub, hrem, Nat.add_sub_cancel]
  have hmv_sub_eq : osz.toNat - (op.toNat + 2) = mvi.toNat - (op.toNat + 1) := by
    rw [← hmv_eq, show op.toNat + 2 = (op.toNat + 1) + 1 from rfl, Nat.add_sub_add_right]
  have hsl_sufF : DenseWatchSliceOk F_cur h0.cur_vars.toNat
      h0.arena_len.toNat vs1.arena wstkF ot.toNat
      (ooff.toNat + (op.toNat + 1)) (osz.toNat - (op.toNat + 2)) :=
    denseWatchSliceOk_relocate (fun j hj => by
      have hj' : j < mvi.toNat - (op.toNat + 1) := hmv_sub_eq ▸ hj
      have hlt : ooff.toNat + (op.toNat + 1) + j < ooff.toNat + mvi.toNat := by
        rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_of_lt_sub' hj') _
      rw [hwstkF_ne _ (Nat.ne_of_lt hlt), ← Nat.add_assoc ooff.toNat op.toNat 1]; exact hshM j hj')
      (denseWatchSliceOk_cast rfl hrem_eq hrest2)
  have hsl_new : DenseWatchSliceOk F_cur h0.cur_vars.toNat
      h0.arena_len.toNat vs1.arena wstkF ot.toNat
      (watchOff vs1.watch_vec ot.toNat) (osz.toNat - 1) := by
    have hsplit : osz.toNat - 1 = (op.toNat + 1) + (osz.toNat - (op.toNat + 2)) := by
      rw [hmv_sub_eq, ← hmv_eq, Nat.add_sub_cancel, Nat.add_sub_of_le _hmv_lo]
    rw [← hooff_eq, hsplit]; exact denseWatchSliceOk_append hsl_binF hsl_sufF
  have hosz_sub_le : osz.toNat - 1 ≤ watchSize vs1.watch_vec ot.toNat :=
    hosz_eq ▸ Nat.sub_le osz.toNat 1
  obtain ⟨stF, hszlF, hcpylF⟩ := elsState_watchCompact_other st1 hot_lt
    hot_ne_l hosz_sub_le hwsF_len houtF hsl_new (h0.wusable + 1#64)
  have hwvecF_eq' : wvecF = vs1.watch_vec.set (2 * ot.toNat + 1)
      (BitVec.ofNat 32 (osz.toNat - 1)) := by
    have hosz_pos : 0 < osz.toNat := Nat.lt_trans (Nat.zero_lt_succ _) hop1_lt
    have hosz_lt32 : osz.toNat - 1 < 2 ^ 32 := by
      have h1 : osz.toNat ≤ h0.wcap.toNat :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (hosz_eq ▸ hbd_ot)) hwl_le
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ 1) h1) (Nat.lt_trans hwcap (by decide))
    rw [hwvecF_eq]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, ar_bv64_sub1 hosz_pos, Nat.mod_eq_of_lt hosz_lt32,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hosz_lt32]
  let hF := h0.set_wusable (h0.wusable + 1#64)
  let vsF := { vs1 with watch_vec := wvecF, watch_stk := wstkF }
  have hmF_pk := elsAr_pack_wat (h := h0) (h' := hF) (vs := vs1) (by rfl) hmF
  exact ⟨by rw [hwvecF_eq']; exact stF, rfl, hscr1, by rw [hwvecF_eq', hszlF]; exact hszl1,
    fun k hk => by
      rw [hwvecF_eq']; exact (hcpylF hl_lt k (hszl1.symm ▸ hk)).trans (hcpyl1 k hk),
    hmF_pk⟩

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArBinTailSub
private theorem elsAr_bin_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp ooff osz op : BitVec 64}
    {h0 : FullHdr} {vs0 vs1 : ArrVals} {l rl ot : BitVec 32} {rem : Nat}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Jout : Tup Cont [[i64, .bool]]}
    (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs1)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hot_lt : ot.toNat < 2 * h0.cur_vars.toNat) (hot_ne_l : ot.toNat ≠ l.toNat)
    (hent_ot_rl : (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat, rl.toNat]))
    (hscr1 : vs1.scratch_buf = vs0.scratch_buf)
    (hszl1 : watchSize vs1.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat)
    (hcpyl1 : ∀ k < watchSize vs0.watch_vec l.toNat,
      vs1.watch_stk[watchOff vs1.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?)
    (hooff_eq : ooff.toNat = watchOff vs1.watch_vec ot.toNat)
    (hosz_eq : osz.toNat = watchSize vs1.watch_vec ot.toNat) (hop1_lt : op.toNat + 1 < osz.toNat)
    (hrem : osz.toNat - op.toNat = rem + 2)
    (hsl_pre : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
      ot.toNat ooff.toNat op.toNat)
    (hrest2 : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
      ot.toNat (ooff.toNat + op.toNat + 2) rem)
    (hm1 : (Eq (h0.At hp) ⋆ array (t := i32) h0.watch_vec vs1.watch_vec ⋆
      array (t := i32) h0.watch_stk vs1.watch_stk ⋆ ArrSet h0 elsArWatRest vs1 ⋆ R) m1)
    (hJout : ∀ (hA : FullHdr) (vsA : ArrVals) (mA : Mem 64),
      ElsBinP F0 F_cur hp l h0 vs0 vs1 R hA vsA mA →
      Jout.1 (op, true, ()) mA) :
    wp Γ Q X (elsArBinShiftSub hp rl ot h0.watch_vec h0.watch_stk ooff osz Jout op) m1 := by
  have hmv := st1.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := st1.bounds.dense.cur_vars_le
  have hwcap := st1.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := st1.bounds.dense.wlen_le
  have hwv_len : vs1.watch_vec.length = 4 * h0.max_vars.toNat := st1.lens .watch_vec (by decide)
  have hws_len : vs1.watch_stk.length = h0.wcap.toNat := st1.lens .watch_stk (by decide)
  have hbd_ot := st1.inv.watches.layout.bounds ot.toNat hot_lt
  have hbd_cap : ooff.toNat + osz.toNat ≤ h0.wcap.toNat :=
    Nat.le_trans (hooff_eq.symm ▸ hosz_eq.symm ▸ hbd_ot) hwl_le
  have hosz_cap : osz.toNat ≤ h0.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbd_cap
  have hidx_bd : ooff.toNat + op.toNat < vs1.watch_stk.length :=
    hws_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_succ_lt hop1_lt) _) hbd_cap
  have hop1_nat : (op + 1#64).toNat = op.toNat + 1 :=
    ar_bv64_addk 1 (Nat.le_of_lt hop1_lt) hosz_cap hwcap
  let newW := (rl &&& 0x7FFFFFFF#32) ||| 0x80000000#32
  unfold elsArBinShiftSub
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i mW wstk0 hwstk0_eq hwstk0_len hmW
      refine wp_while_state1 (t := i64) (α := BitVec 64 × List (BitVec 32))
        (fun s => s.1) (fun s => osz.toNat - s.1.toNat)
        (fun (mvi, wstkM) mM => op.toNat + 1 ≤ mvi.toNat ∧ mvi.toNat < osz.toNat ∧
          wstkM.length = h0.wcap.toNat ∧
          (∀ i, i < ooff.toNat + op.toNat ∨ ooff.toNat + mvi.toNat ≤ i →
            wstkM[i]? = vs1.watch_stk[i]?) ∧ wstkM[ooff.toNat + op.toNat]? = some newW ∧
          (∀ j < mvi.toNat - (op.toNat + 1), wstkM[ooff.toNat + op.toNat + 1 + j]? =
              vs1.watch_stk[ooff.toNat + op.toNat + 2 + j]?) ∧
          (Eq (h0.At hp) ⋆ array (t := i32) h0.watch_vec vs1.watch_vec ⋆
            array (t := i32) h0.watch_stk wstkM ⋆ ArrSet h0 elsArWatRest vs1 ⋆ R) mM) ?_ ?_
      · intro _ hJmv
        sym => fsteps_nogrp; ftactic =>
          refine hJmv (op + 1#64, wstk0) mW
            ⟨hop1_nat ▸ Nat.le_refl _, hop1_nat ▸ hop1_lt, by rw [hwstk0_len, hws_len], ?_, ?_, ?_,
             by fperm hmW⟩
          · intro i hi; rw [hop1_nat] at hi
            have hne : ooff.toNat + op.toNat ≠ i :=
              hi.elim Nat.ne_of_gt (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le
                (Nat.add_lt_add_left (Nat.lt_succ_self _) _) h))
            rw [hwstk0_eq, List.getElem?_set_ne hne]
          · rw [hwstk0_eq, List.getElem?_set_self hidx_bd]
          · intro _ hj; rw [hop1_nat, Nat.sub_self] at hj; cases hj
      · rintro _ ⟨mvi, wstkM⟩ mM ⟨hmv_lo, hmv_hi, hwsM_len, houtM, hnewM, hshM, hmM⟩ hJmv
        rw [Blocks.get_here]; dsimp only
        have hmvi1_nat : (mvi + 1#64).toNat = mvi.toNat + 1 := ar_bv64_addk 1 hmv_hi hosz_cap hwcap
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hmv1_lt : mvi.toNat + 1 < osz.toNat := hmvi1_nat ▸ ‹(mvi + 1#64).toNat < osz.toNat›
            rename_i mS wstkS hwstkS_eq hwstkS_len hmS
            have hmv_bd : ooff.toNat + mvi.toNat < wstkM.length :=
              hwsM_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmv_hi _) hbd_cap
            have hmv1_bd : ooff.toNat + mvi.toNat + 1 < wstkM.length := by
              rw [hwsM_len, Nat.add_assoc]
              exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmv1_lt _) hbd_cap
            have hmv1_bd0 : ooff.toNat + mvi.toNat + 1 < vs1.watch_stk.length :=
              hws_len.symm ▸ hwsM_len ▸ hmv1_bd
            have hv_eq : wstkM[ooff.toNat + mvi.toNat + 1]'hmv1_bd =
                vs1.watch_stk[ooff.toNat + mvi.toNat + 1]'hmv1_bd0 := by
              have hq := houtM (ooff.toNat + mvi.toNat + 1) (Or.inr (Nat.le_succ _))
              rw [List.getElem?_eq_getElem hmv1_bd, List.getElem?_eq_getElem hmv1_bd0] at hq
              exact Option.some.inj hq
            refine hJmv (mvi + 1#64, wstkS) mS
              (by dsimp only; rw [hmvi1_nat]; exact ar_sub_lt_sub (Nat.lt_succ_self _) hmv_hi)
              ⟨hmvi1_nat ▸ Nat.le_succ_of_le hmv_lo, hmvi1_nat ▸ hmv1_lt,
               by rw [hwstkS_len, hwsM_len], ?_, ?_, ?_, by fperm hmS⟩
            · intro i hi; rw [hmvi1_nat] at hi
              have hne : ooff.toNat + mvi.toNat ≠ i := hi.elim
                  (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h
                    (Nat.add_le_add_left (Nat.le_trans (Nat.le_succ _) hmv_lo) _)))
                  (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le
                    (Nat.add_lt_add_left (Nat.lt_succ_self _) _) h))
              rw [hwstkS_eq, List.getElem?_set_ne hne]
              exact houtM i (hi.imp_right fun h =>
                Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) h)
            · have hne : ooff.toNat + mvi.toNat ≠ ooff.toNat + op.toNat := Nat.ne_of_gt
                  (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmv_lo) _)
              rw [hwstkS_eq, List.getElem?_set_ne hne]; exact hnewM
            · intro j hj; rw [hmvi1_nat, Nat.sub_add_comm hmv_lo] at hj
              by_cases hje : j = mvi.toNat - (op.toNat + 1)
              · subst hje
                have heq1 : ooff.toNat + op.toNat + 1 + (mvi.toNat - (op.toNat + 1)) =
                    ooff.toNat + mvi.toNat := by
                  rw [Nat.add_assoc ooff.toNat op.toNat 1, Nat.add_assoc, Nat.add_sub_of_le hmv_lo]
                have heq2 : ooff.toNat + op.toNat + 2 + (mvi.toNat - (op.toNat + 1)) =
                    ooff.toNat + mvi.toNat + 1 := by
                  rw [Nat.add_assoc ooff.toNat op.toNat 2,
                    show op.toNat + 2 = (op.toNat + 1) + 1 from rfl,
                    Nat.add_assoc, Nat.add_assoc (op.toNat + 1) 1,
                    Nat.add_comm 1 (mvi.toNat - _), ← Nat.add_assoc (op.toNat + 1),
                    Nat.add_sub_of_le hmv_lo, Nat.add_assoc]
                rw [hwstkS_eq, heq1, List.getElem?_set_self hmv_bd, heq2,
                  List.getElem?_eq_getElem hmv1_bd0, hv_eq]
              · have hj' : j < mvi.toNat - (op.toNat + 1) := ar_lt_of_lt_succ_ne hj hje
                have hne : ooff.toNat + mvi.toNat ≠ ooff.toNat + op.toNat + 1 + j := by
                  rw [Nat.add_assoc ooff.toNat op.toNat 1, Nat.add_assoc]
                  exact Nat.ne_of_gt (Nat.add_lt_add_left (Nat.add_lt_of_lt_sub' hj') _)
                rw [hwstkS_eq, List.getElem?_set_ne hne]; exact hshM j hj'
          · ftactic =>
            have hmv_eq : mvi.toNat + 1 = osz.toNat := Nat.le_antisymm hmv_hi
                (Nat.not_lt.mp (hmvi1_nat ▸ ‹¬ (mvi + 1#64).toNat < osz.toNat›))
            rename_i wstkF hwstkF_eq hwstkF_len _ _ wvecF hwvecF_eq _ _ mF hmF
            exact hJout (h0.set_wusable (h0.wusable + 1#64))
              { vs1 with watch_vec := wvecF, watch_stk := wstkF } mF
              (elsAr_bin_shift_finish st1 hl_lt hrl_lt hot_lt hot_ne_l hent_ot_rl
                hscr1 hszl1 hcpyl1 hooff_eq hosz_eq hbd_ot hwl_le hwcap hop1_lt
                hrem hsl_pre hrest2 hmv_lo hmv_eq hwsM_len houtM hnewM hshM
                (fun i hi => by
                  rw [hwstkF_eq, ← hmv_eq, ← Nat.add_assoc, Nat.add_sub_cancel,
                    List.getElem?_set_ne (Ne.symm hi)])
                hwstkF_len hwvecF_eq
                (by fperm hmF))

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArBinShiftSub
private theorem elsAr_bin_op_iter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp ooff osz op : BitVec 64}
    {h0 : FullHdr} {vs0 vs1 : ArrVals} {cr l ot : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Jout : Tup Cont [[i64, .bool]]} {Jop : Tup Cont [[i64]]} {k_shift : Expr Val Cont [i64]}
    (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs1) (hot_lt : ot.toNat < 2 * h0.cur_vars.toNat)
    (hscr1 : vs1.scratch_buf = vs0.scratch_buf)
    (hszl1 : watchSize vs1.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat)
    (hcpyl1 : ∀ k < watchSize vs0.watch_vec l.toNat,
      vs1.watch_stk[watchOff vs1.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?)
    (hooff_eq : ooff.toNat = watchOff vs1.watch_vec ot.toNat)
    (hosz_eq : osz.toNat = watchSize vs1.watch_vec ot.toNat) (hop_lt : op.toNat < osz.toNat)
    (hsl_pre : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
      ot.toNat ooff.toNat op.toNat)
    (hsl_suf : DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
      ot.toNat (ooff.toNat + op.toNat) (osz.toNat - op.toNat))
    (hm1 : (Eq (h0.At hp) ⋆ array (t := i32) h0.watch_vec vs1.watch_vec ⋆
      array (t := i32) h0.watch_stk vs1.watch_stk ⋆ ArrSet h0 elsArWatRest vs1 ⋆ R) m1)
    (hJop : ∀ op' : BitVec 64, op.toNat < op'.toNat → op'.toNat ≤ osz.toNat →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
        ot.toNat ooff.toNat op'.toNat →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
        ot.toNat (ooff.toNat + op'.toNat) (osz.toNat - op'.toNat) →
      Jop.1 (op', ()) m1)
    (hJout_f : ElsBinP F0 F_cur hp l h0 vs0 vs1 R h0 vs1 m1 → Jout.1 (op, false, ()) m1)
    (hShift : ∀ rem : Nat, op.toNat + 1 < osz.toNat → osz.toNat - op.toNat = rem + 2 →
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
        ot.toNat (ooff.toNat + op.toNat + 2) rem →
      wp Γ Q X k_shift m1) :
    wp Γ Q X (elsArBinOpIterSlice cr h0.watch_stk ooff osz Jout Jop op k_shift) m1 := by
  have hmv := st1.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hcv_le := st1.bounds.dense.cur_vars_le
  have hwcap := st1.bounds.dense.wcap_lt; unfold dimacsBound at hwcap
  have hwl_le := st1.bounds.dense.wlen_le
  have hws_len : vs1.watch_stk.length = h0.wcap.toNat := st1.lens .watch_stk (by decide)
  have hbd_ot := st1.inv.watches.layout.bounds ot.toNat hot_lt
  have hbd_cap : ooff.toNat + osz.toNat ≤ h0.wcap.toNat :=
    Nat.le_trans (hooff_eq.symm ▸ hosz_eq.symm ▸ hbd_ot) hwl_le
  have hosz_cap : osz.toNat ≤ h0.wcap.toNat := Nat.le_trans (Nat.le_add_left _ _) hbd_cap
  have hidx_bd : ooff.toNat + op.toNat < vs1.watch_stk.length :=
    hws_len.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hop_lt _) hbd_cap
  have hop1_nat : (op + 1#64).toNat = op.toNat + 1 := ar_bv64_addk 1 hop_lt hosz_cap hwcap
  have hidx_eq : op.toNat + ooff.toNat = ooff.toNat + op.toNat := Nat.add_comm _ _
  have hShB : True ∧ _ := ⟨trivial, hShift⟩; clear hShift; unfold elsArBinOpIterSlice
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state (ts := [i64, .bool]) (proj := fun s : BitVec 64 × Bool => (s.1, s.2, ()))
      (fun (op', _) mN => m1 = mN ∧ op.toNat < op'.toNat ∧ op'.toNat ≤ osz.toNat ∧
        DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
          ot.toNat ooff.toNat op'.toNat ∧
        DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
          ot.toNat (ooff.toNat + op'.toNat) (osz.toNat - op'.toNat))
      (fun _ ⟨op', _⟩ _ ⟨rfl, hlt', hle', hpre', hsuf'⟩ => by
        rw [Blocks.get_here]; exact hJop op' hlt' hle' hpre' hsuf') ?_
    intro _ hJstep
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hbin_w : (vs1.watch_stk[ooff.toNat + op.toNat]'hidx_bd &&& 0x80000000#32) ≠ 0#32 := by
          assumption
        generalize hrem : osz.toNat - op.toNat = rem at hsl_suf
        cases hsl_suf with
        | empty => exact absurd (Nat.sub_pos_of_lt hop_lt) (hrem ▸ Nat.lt_irrefl 0)
        | bin hget hb hne_s hpay hent_w hrest =>
          have hpre' := denseWatchSliceOk_append_bin (fun _ _ => rfl) hsl_pre hget hb hne_s hpay
            hent_w
          exact hJstep (op + 1#64, false) m1 ⟨rfl, hop1_nat ▸ Nat.lt_succ_self _, hop1_nat ▸ hop_lt,
            hop1_nat ▸ hpre', denseWatchSliceOk_cast (by rw [hop1_nat, Nat.add_assoc])
              (by rw [hop1_nat, ← Nat.sub_sub, hrem, Nat.add_sub_cancel]) hrest⟩
        | occ hget _ hnb _ _ _ _ =>
          rw [List.getElem?_eq_getElem hidx_bd] at hget
          rw [← Option.some.inj hget] at hnb; exact absurd hnb hbin_w
      · ftactic =>
        have hnb_w : (vs1.watch_stk[ooff.toNat + op.toNat]'hidx_bd &&& 0x80000000#32) = 0#32 := by
          assumption
        have hop1_lt : op.toNat + 1 < osz.toNat := hop1_nat ▸ ‹(op + 1#64).toNat < osz.toNat›
        generalize hrem : osz.toNat - op.toNat = rem at hsl_suf
        cases hsl_suf with
        | empty => exact absurd (Nat.sub_pos_of_lt hop_lt) (hrem ▸ Nat.lt_irrefl 0)
        | bin hget hb _ _ _ _ =>
          rw [List.getElem?_eq_getElem hidx_bd] at hget
          rw [← Option.some.inj hget] at hb; exact absurd hnb_w hb
        | occ _ _ _ _ _ _ hrest2 => exact hShB.2 _ hop1_lt hrem hrest2
      · ftactic =>
        have hnb_w : (vs1.watch_stk[ooff.toNat + op.toNat]'hidx_bd &&& 0x80000000#32) = 0#32 := by
          assumption
        have hop1_lt : op.toNat + 1 < osz.toNat := hop1_nat ▸ ‹(op + 1#64).toNat < osz.toNat›
        have hop2_nat : (op + 2#64).toNat = op.toNat + 2 := ar_bv64_addk 2 hop1_lt hosz_cap hwcap
        generalize hrem : osz.toNat - op.toNat = rem at hsl_suf
        cases hsl_suf with
        | empty => exact absurd (Nat.sub_pos_of_lt hop_lt) (hrem ▸ Nat.lt_irrefl 0)
        | bin hget hb _ _ _ _ =>
          rw [List.getElem?_eq_getElem hidx_bd] at hget
          rw [← Option.some.inj hget] at hb; exact absurd hnb_w hb
        | occ hget0 hget1 hnb0 hsz0 hcr1_lt hcr1_ref hrest2 =>
          have hpre2 := denseWatchSliceOk_append_occ (fun _ _ => rfl) hsl_pre hget0 hget1
            hnb0 hsz0 hcr1_lt hcr1_ref
          exact hJstep (op + 2#64, false) m1 ⟨rfl,
            hop2_nat ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self _), hop2_nat ▸ hop1_lt,
            hop2_nat ▸ hpre2, denseWatchSliceOk_cast (by rw [hop2_nat, Nat.add_assoc])
              (by rw [hop2_nat, ← Nat.sub_sub, hrem, Nat.add_sub_cancel]) hrest2⟩
      · ftactic => exact hJout_f ⟨st1, rfl, hscr1, hszl1, hcpyl1, elsAr_pack_wat rfl hm1⟩
private theorem elsAr_bin_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp ooff osz : BitVec 64}
    {h0 : FullHdr} {vs0 vs1 : ArrVals} {cr l rl ot sz32 : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64} (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs1)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs1.arena h0.arena_len.toNat)
    (hcr_bd : cr.toNat < vs1.arena.length)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hot_lt : ot.toNat < 2 * h0.cur_vars.toNat) (hot_ne_l : ot.toNat ≠ l.toNat)
    (hent_rl_ot : (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, ot.toNat]))
    (hent_ot_rl : (cnfOfClauses F_cur).EntailsClause (cnfClause [ot.toNat, rl.toNat]))
    (hooff_eq : ooff.toNat = watchOff vs1.watch_vec ot.toNat)
    (hosz_eq : osz.toNat = watchSize vs1.watch_vec ot.toNat)
    (hscr1 : vs1.scratch_buf = vs0.scratch_buf)
    (hszl1 : watchSize vs1.watch_vec l.toNat = watchSize vs0.watch_vec l.toNat)
    (hcpyl1 : ∀ k < watchSize vs0.watch_vec l.toNat,
      vs1.watch_stk[watchOff vs1.watch_vec l.toNat + k]? =
        vs0.watch_stk[watchOff vs0.watch_vec l.toNat + k]?)
    (hm1 : (Eq (h0.At hp) ⋆ array (t := i32) h0.watch_vec vs1.watch_vec ⋆
      array (t := i32) h0.watch_stk vs1.watch_stk ⋆ ArrSet h0 elsArWatRest vs1 ⋆ R) m1)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) :
    wp Γ Q X (elsArBinSub hp cr rl h0.arena (vs1.arena[cr.toNat]'hcr_bd) sz32 ot
      h0.watch_vec h0.watch_stk ooff osz) m1 := by
  rw [elsArBinSub_decomp]; have hsl_ot := st1.inv.watches.slices ot.toNat hot_lt hot_ne_l
  unfold elsArBinLoopSlice
  refine wp_join_state (ts := [i64, .bool])
    (proj := fun s : BitVec 64 × Bool × FullHdr × ArrVals => (s.1, s.2.1, ()))
    (fun (_, _, hA, vsA) mA => ElsBinP F0 F_cur hp l h0 vs0 vs1 R hA vsA mA)
    (fun _ ⟨_, _, hA, vsA⟩ mA hbinA => by
      rw [Blocks.get_here]
      exact elsAr_bin_tail_wp hPush hMarkAdd hcr_ref hcr_bd hl_lt hrl_lt hot_lt hot_ne_l
        hent_rl_ot hent_ot_rl hbinA hQ) ?_
  intro Jout hJout
  refine wp_while_state1 (t := i64) (α := BitVec 64) (fun op => op) (fun op => osz.toNat - op.toNat)
    (fun op mL => m1 = mL ∧ op.toNat ≤ osz.toNat ∧
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
        ot.toNat ooff.toNat op.toNat ∧
      DenseWatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat vs1.arena vs1.watch_stk
        ot.toNat (ooff.toNat + op.toNat) (osz.toNat - op.toNat)) ?_ ?_
  · intro _ _
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rfl, Nat.zero_le _, DenseWatchSliceOk.empty, by
          rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero, Nat.sub_zero,
            hooff_eq, hosz_eq]; exact hsl_ot⟩
  · rintro Jop op mL ⟨rfl, hop_le, hsl_pre, hsl_suf⟩ hJop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hop_lt : op.toNat < osz.toNat := ‹_›; rw [elsArBinOpIterSub_decomp]
        exact elsAr_bin_op_iter_wp st1 hot_lt hscr1 hszl1 hcpyl1 hooff_eq hosz_eq hop_lt
          hsl_pre hsl_suf hm1
          (fun op' hlt' hle' hpre' hsuf' =>
            hJop op' m1 (ar_sub_lt_sub hlt' hle') ⟨rfl, hle', hpre', hsuf'⟩)
          (fun hb => hJout (op, false, h0, vs1) m1 hb)
          (fun rem hop1_lt hrem hrest2 =>
            elsAr_bin_shift_wp st1 hl_lt hrl_lt hot_lt hot_ne_l hent_ot_rl hscr1 hszl1 hcpyl1
              hooff_eq hosz_eq hop1_lt hrem hsl_pre hrest2 hm1
              (fun hA vsA mA hb => hJout (op, true, hA, vsA) mA hb))
      · ftactic =>
        exact hJout (op, false, h0, vs1) m1 ⟨st1, rfl, hscr1, hszl1, hcpyl1, elsAr_pack_wat rfl hm1⟩
private theorem elsAr_scan_perm {H A V T R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ (A ⋆ (V ⋆ (T ⋆ (R1 ⋆ R2))))) m) : (H ⋆ A ⋆ V ⋆ T ⋆ R1 ⋆ R2) m := by
  fperm hm
private theorem elsAr_sat_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 vs1 : ArrVals}
    {cr l rl sz32 : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64}
    (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs1)
    (hvs1_ar : vs1.arena = vs0.arena) (hvs1_wv : vs1.watch_vec = vs0.watch_vec)
    (hvs1_ws : vs1.watch_stk = vs0.watch_stk) (hvs1_scr : vs1.scratch_buf = vs0.scratch_buf)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs1.arena h0.arena_len.toNat)
    (hcr_bd : cr.toNat < vs0.arena.length)
    (hm1_pk : (Eq (h0.At hp) ⋆ ArrSet h0 sweepElsArArrs vs1 ⋆ R) m1)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) :
    wp Γ Q X (elsArSatSub hp cr h0.arena (vs0.arena[cr.toNat]'hcr_bd) sz32) m1 := by
  let hdr := vs0.arena[cr.toNat]'hcr_bd
  unfold elsArSatSub
  refine els_call_forward_mark_removed hMarkRem st1 hcr_ref hm1_pk ?_
  intro fl2 m2; dsimp only; intro st2 hm2
  let vs2 := { vs1 with flags := fl2 }
  have hm2_u := elsAr_unpack_one hm2; clear hm2
  have hcr_bd2 : cr.toNat < vs2.arena.length := by dsimp only [vs2]; rw [hvs1_ar]; exact hcr_bd
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i arG harG_eq _ _ mG hmG
      let agG := h0.arena_garbage + 3#64 + BitVec.setWidth 64 sz32
      let hG := h0.set_arena_garbage agG
      have hhdr_eq : arenaHdr vs2.arena cr.toNat = hdr := by
        unfold arenaHdr; dsimp only [vs2]; rw [hvs1_ar, List.getElem?_eq_getElem hcr_bd,
          Option.getD_some]
      have harG_eq' :
          arG = vs2.arena.set cr.toNat (arenaHdr vs2.arena cr.toNat ||| 0x00080000#32) := by
        rw [harG_eq, hhdr_eq]
      have hcr_ref2 : cr.toNat ∈ arenaClauseRefs vs2.arena h0.arena_len.toNat := hcr_ref
      have hmg_st : ElsState F0 F_cur l.toNat h0 vs0 hG { vs2 with arena := arG } := by
        rw [harG_eq']; exact (elsState_markGarb st2 hcr_ref2 agG).1
      let satP (hF : FullHdr) (mF : Mem 64) : Prop :=
        ElsState F0 F_cur l.toNat h0 vs0 hF { vs2 with arena := arG } ∧
        (Eq (hF.At hp) ⋆ array (t := i32) h0.arena arG ⋆ ArrSet h0 elsArOneRest vs2 ⋆ R) mF
      refine wp_join_state0 satP ?_ ?_
      · rintro _ hF mF ⟨stF, hmF⟩; rw [Blocks.get_here]
        sym => fsteps_nogrp; ftactic =>
          exact elsAr_ret stF hvs1_scr (by dsimp only [vs2]; rw [hvs1_wv])
            (fun k _ => by dsimp only [vs2]; rw [hvs1_wv, hvs1_ws])
            (Or.inr (Or.inl (by decide))) (fun h => by cases h)
            (fun h => by cases h) (elsAr_pack_one stF.frame.hdr.cfg hmF) hQ
      · intro _ hJsat
        sym =>
          fsteps_nogrp
          · ftactic =>
            refine wp_join_state0 satP
              (fun _ hF mF h => by rw [Blocks.get_here]; exact hJsat hF mF h) fun _ hJr => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    rename_i mR hmR
                    exact hJr (hG.set_num_redundant (h0.num_redundant - 1#64)) mR
                      ⟨elsState_set_num_redundant hmg_st _, by fperm hmR⟩
                  · ftactic =>
                    exact hJr hG mG ⟨hmg_st, by fperm hmG⟩
          · ftactic =>
            refine wp_join_state0 satP
              (fun _ hF mF h => by rw [Blocks.get_here]; exact hJsat hF mF h) fun _ hJi => by
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    rename_i mI hmI
                    exact hJi (hG.set_num_irred (h0.num_irred - 1#64)) mI
                      ⟨elsState_set_num_irred hmg_st _, by fperm hmI⟩
                  · ftactic =>
                    exact hJi hG mG ⟨hmg_st, by fperm hmG⟩

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArSatSub
private theorem elsAr_unit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {l rl : BitVec 32} {tmp1 : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 { vs0 with tmp_lits := tmp1 })
    (h0_lt : 0 < tmp1.length)
    (ht0_lt : (tmp1[0]'h0_lt).toNat < 2 * h0.cur_vars.toNat)
    (ht0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(tmp1[0]'h0_lt).toNat]))
    (hm1 : ElsArScanMem hp h0 vs0 tmp1 R m1)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) :
    wp Γ Q X (elsArUnitSub hp h0.tmp_lits) m1 := by
  have hm1_pk := elsAr_pack_scan hm1; unfold elsArUnitSub
  sym => fsteps_nogrp; ftactic =>
    refine els_call_assign_unit hUnit st1 ht0_lt ht0_ent hm1_pk ?_
    intro _ hU vsU mU stU _ hwvU hwsU _ hscrU _ hmU
    sym => fsteps_nogrp; ftactic =>
      exact elsAr_ret stU hscrU (by rw [hwvU]) (fun _ _ => by rw [hwvU, hwsU])
        (Or.inl (by decide)) (fun h => by cases h) (fun h => by cases h) hmU hQ

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArUnitSub
private theorem elsAr_bin_pre_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {l rl : BitVec 32} {tmp1 : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {k_bin_loop : Val i32 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 { vs0 with tmp_lits := tmp1 })
    (h0_lt : 0 < tmp1.length) (h1_lt : 1 < tmp1.length)
    (hot_lt : ((tmp1[0]'h0_lt) ^^^ (tmp1[1]'h1_lt) ^^^ rl).toNat < 2 * h0.cur_vars.toNat)
    (hm1 : ElsArScanMem hp h0 vs0 tmp1 R m1)
    (hNext : ∀ (ooff osz : BitVec 64),
      let ot := (tmp1[0]'h0_lt) ^^^ (tmp1[1]'h1_lt) ^^^ rl
      ooff.toNat = watchOff vs0.watch_vec ot.toNat →
      osz.toNat = watchSize vs0.watch_vec ot.toNat →
      (Eq (h0.At hp) ⋆ array (t := i32) h0.watch_vec vs0.watch_vec ⋆
        array (t := i32) h0.watch_stk vs0.watch_stk ⋆
        ArrSet h0 elsArWatRest { vs0 with tmp_lits := tmp1 } ⋆ R) m1 →
      wp Γ Q X (k_bin_loop ot h0.watch_vec h0.watch_stk ooff osz) m1) :
    wp Γ Q X (elsArBinPreSlice hp rl h0.tmp_lits k_bin_loop) m1 := by
  let vs1 := { vs0 with tmp_lits := tmp1 }
  have hcv_le := st1.bounds.dense.cur_vars_le
  have hmv := st1.bounds.dense.max_vars_lt; unfold dimacsBound at hmv
  have hwv_len : vs1.watch_vec.length = 4 * h0.max_vars.toNat := st1.lens .watch_vec (by decide)
  have hm1_pk := elsAr_pack_scan hm1; have hNB : True ∧ _ := ⟨trivial, hNext⟩; clear hNext
  unfold elsArBinPreSlice
  sym =>
    fsteps_nogrp
    ftactic =>
      have hm1_w := elsAr_unpack_wat hm1_pk; clear hm1 hm1_pk
      sym =>
        fsteps_nogrp
        ftactic =>
          let ot := (tmp1[0]'h0_lt) ^^^ (tmp1[1]'h1_lt) ^^^ rl
          have hot_2mv : ot.toNat < 2 * h0.max_vars.toNat :=
            Nat.lt_of_lt_of_le hot_lt (Nat.mul_le_mul_left 2 hcv_le)
          have hot21 : 2 * ot.toNat + 1 < vs0.watch_vec.length := by
            change 2 * ot.toNat + 1 < vs1.watch_vec.length; rw [hwv_len]
            have h1 : 2 * ot.toNat + 2 = 2 * (ot.toNat + 1) := (Nat.mul_add 2 _ 1).symm
            have h2 : 2 * (ot.toNat + 1) ≤ 4 * h0.max_vars.toNat := by
              rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_assoc]
              exact Nat.mul_le_mul_left 2 hot_2mv
            exact Nat.lt_of_lt_of_le (h1 ▸ Nat.add_lt_add_left (by decide : 1 < 2) _) h2
          have hot2 : 2 * ot.toNat < vs0.watch_vec.length := Nat.lt_of_succ_lt hot21
          have hooff_eq : (BitVec.setWidth 64 (vs0.watch_vec[2 * ot.toNat]'hot2)).toNat =
                watchOff vs0.watch_vec ot.toNat := by
            simp only [watchOff, BitVec.toNat_setWidth, List.getElem?_eq_getElem hot2,
              Option.getD_some]
            exact Nat.mod_eq_of_lt
              (Nat.lt_trans (vs0.watch_vec[2 * ot.toNat]'hot2).isLt (by decide))
          have hosz_eq : (BitVec.setWidth 64 (vs0.watch_vec[2 * ot.toNat + 1]'hot21)).toNat =
                watchSize vs0.watch_vec ot.toNat := by
            simp only [watchSize, BitVec.toNat_setWidth, List.getElem?_eq_getElem hot21,
              Option.getD_some]
            exact Nat.mod_eq_of_lt
              (Nat.lt_trans (vs0.watch_vec[2 * ot.toNat + 1]'hot21).isLt (by decide))
          exact hNB.2 _ _ hooff_eq hosz_eq hm1_w
private theorem elsAr_post_scan_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {cr l rl sz32 nsz1 k1 : BitVec 32} {sat1 repr1 found1 : Bool}
    {tmp1 : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (st0 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs0)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hcr_bd : cr.toNat < vs0.arena.length)
    (hl_lt : l.toNat < 2 * h0.cur_vars.toNat) (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (hng_cr : arenaClauseGarb vs0.arena cr.toNat = false)
    (hsz_c : arenaClauseSize vs0.arena cr.toNat = sz32.toNat)
    (hsz_le_cv : sz32.toNat ≤ h0.cur_vars.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vs0.arena.length)
    (hent_cr : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits vs0.arena cr.toNat)))
    (hsc1 : ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl
      sz32 k1.toNat nsz1.toNat sat1 repr1 found1 tmp1)
    (hk1_eq : sat1 = false → k1.toNat = sz32.toNat) (hm1 : ElsArScanMem hp h0 vs0 tmp1 R m1)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q) :
    wp Γ Q X (elsArPostScanSub hp cr rl h0.arena (vs0.arena[cr.toNat]'hcr_bd) sz32 h0.tmp_lits
      sat1 repr1 found1 nsz1) m1 := by
  rw [elsArPostScanSub_decomp]; have hcv_le := st0.bounds.dense.cur_vars_le
  let vs1 := { vs0 with tmp_lits := tmp1 }
  have st1 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs1 := elsState_set_tmp st0 hsc1.tmp_len
  unfold elsArPostScanSlice
  sym =>
    fsteps_nogrp
    · ftactic =>
      exact elsAr_sat_wp hMarkRem st1 rfl rfl rfl rfl hcr_ref hcr_bd (elsAr_pack_scan hm1) hQ
    · ftactic =>
      have hsat_f : sat1 = false := ‹_›; have hfound_t : found1 = true := ‹_›
      subst hsat_f; subst hfound_t
      have hsc1' : ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena
          cr l rl sz32 sz32.toNat nsz1.toNat false repr1 true tmp1 := hk1_eq rfl ▸ hsc1
      have hnsz_pos : 1 ≤ nsz1.toNat := by
        obtain ⟨j, hj, _⟩ := hsc1'.found_iff.mp rfl; exact Nat.lt_of_le_of_lt (Nat.zero_le j) hj
      have : nsz1 = 0#32 := ‹_›; subst this; simp at hnsz_pos
    · ftactic =>
      have hsat_f : sat1 = false := ‹_›; have hfound_t : found1 = true := ‹_›
      have hnsz_eq1 : nsz1 = 1#32 := ‹_›; subst hsat_f; subst hfound_t
      have hsc1' : ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena
          cr l rl sz32 sz32.toNat nsz1.toNat false repr1 true tmp1 := hk1_eq rfl ▸ hsc1
      have hent_tmp := elsScanInv_entails_tmp hsc1' hcv_le hsz_le_cv hsz_c hsz_bd hent_cr
      have h0_lt : 0 < tmp1.length :=
        hsc1'.tmp_len.symm ▸ Nat.lt_of_lt_of_le (by rw [hnsz_eq1]; decide : 0 < nsz1.toNat)
          (Nat.le_trans (Nat.le_trans hsc1'.nsz_le hsz_le_cv) hcv_le)
      have ht0_lt : (tmp1[0]'h0_lt).toNat < 2 * h0.cur_vars.toNat := by
        have := hsc1'.tmp_lt 0 (by rw [hnsz_eq1]; decide)
        rwa [List.getElem?_eq_getElem h0_lt, Option.getD_some] at this
      have ht0_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [(tmp1[0]'h0_lt).toNat]) := by
        rw [hnsz_eq1] at hent_tmp
        have hm1' : (tmp1.take (1#32).toNat).map BitVec.toNat = [(tmp1[0]'h0_lt).toNat] := by
          cases tmp1 with | nil => cases h0_lt | cons => rfl
        rwa [hm1'] at hent_tmp
      exact elsAr_unit_wp hUnit st1 h0_lt ht0_lt ht0_ent hm1 hQ
    · ftactic =>
      rw [elsArBinPreSub_decomp]; have hsat_f : sat1 = false := ‹_›
      have hfound_t : found1 = true := ‹_›; have hnsz_eq2 : nsz1 = 2#32 := ‹_›
      subst hsat_f; subst hfound_t
      have hsc1' : ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena
          cr l rl sz32 sz32.toNat 2 false repr1 true tmp1 := by
        have h2 : nsz1.toNat = 2 := by rw [hnsz_eq2]; decide
        exact h2 ▸ hk1_eq rfl ▸ hsc1
      have h2_tl : 2 ≤ tmp1.length :=
        hsc1'.tmp_len.symm ▸ Nat.le_trans (Nat.le_trans hsc1'.nsz_le hsz_le_cv) hcv_le
      have h0_lt : 0 < tmp1.length := Nat.lt_of_lt_of_le (by decide) h2_tl
      have h1_lt : 1 < tmp1.length := Nat.lt_of_lt_of_le (by decide) h2_tl
      have hent_tmp := elsScanInv_entails_tmp hsc1' hcv_le hsz_le_cv hsz_c hsz_bd hent_cr
      obtain ⟨hot_lt, hot_ne_l, hent_rl_ot, hent_ot_rl⟩ :=
        elsScanInv_bin_ot hsc1' hcv_le hsz_le_cv hent_tmp
      refine elsAr_bin_pre_wp st1 h0_lt h1_lt hot_lt hm1 fun ooff osz hooff_eq hosz_eq hm1_w => ?_
      exact elsAr_bin_wp hPush hMarkAdd st1 hcr_ref hcr_bd hl_lt hrl_lt hot_lt
        hot_ne_l hent_rl_ot hent_ot_rl hooff_eq hosz_eq rfl rfl (fun _ _ => rfl) hm1_w hQ
    · ftactic =>
      have hsat_f : sat1 = false := ‹_›; have hfound_t : found1 = true := ‹_›
      have hne0 : nsz1 ≠ 0#32 := ‹_›; have hne1 : nsz1 ≠ 1#32 := ‹_›
      have hne2 : nsz1 ≠ 2#32 := ‹_›; subst hsat_f; subst hfound_t
      have hsc1' : ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena
          cr l rl sz32 sz32.toNat nsz1.toNat false repr1 true tmp1 := hk1_eq rfl ▸ hsc1
      have h3n : 3 ≤ nsz1.toNat := by
        have h0 : nsz1.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
        have h1 : nsz1.toNat ≠ 1 := fun h => hne1 (BitVec.eq_of_toNat_eq h)
        have h2 : nsz1.toNat ≠ 2 := fun h => hne2 (BitVec.eq_of_toNat_eq h)
        cases hn : nsz1.toNat with
        | zero => exact absurd hn h0
        | succ a => cases a with
          | zero => exact absurd hn h1
          | succ b => cases b with
            | zero => exact absurd hn h2
            | succ c => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c)))
      have hmap1 : ElsTmpOk h0.max_vars.toNat h0.cur_vars.toNat vs1.tmp_lits nsz1.toNat :=
        ⟨hsc1'.tmp_len, hcv_le, Nat.le_trans hsc1'.nsz_le hsz_le_cv, hsc1'.tmp_lt, hsc1'.nodup⟩
      have hent_tmp := elsScanInv_entails_tmp hsc1' hcv_le hsz_le_cv hsz_c hsz_bd hent_cr
      exact elsAr_rewrite_wp hMarkAdd st1 hcr_ref hng_cr hcr_bd hsz_c hsz_bd h3n
        hsc1'.nsz_le hmap1 hent_tmp rfl rfl (fun _ _ => rfl) (elsAr_pack_scan hm1) hQ
    · ftactic =>
      exact elsAr_ret st1 rfl rfl (fun _ _ => rfl) (Or.inr (Or.inl (by decide)))
        (fun h => by cases h) (fun h => by cases h) (elsAr_pack_scan hm1) hQ

/-! ## 5. Literal Scan Loop & Prologue Sub-WP Proofs -/

private theorem elsAr_scan_l_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {cr l rl sz32 nszL kL : BitVec 32} {rwL fL : Bool} {tmpL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mL : Mem 64} {Jstep : Tup Cont [[.bool, .bool, .bool, i32]]}
    (hb0 : SweepHdrBounds h0) (hinv0 : SweepDenseInvExceptL F0 F_cur h0 vs0 l.toNat)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (heqv_l_rl : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hng_cr : arenaClauseGarb vs0.arena cr.toNat = false)
    (hsz_c : arenaClauseSize vs0.arena cr.toNat = sz32.toNat)
    (hsz_le_cv : sz32.toNat ≤ h0.cur_vars.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vs0.arena.length) (hkL_lt : kL.toNat < sz32.toNat)
    (hcur_l : vs0.arena[cr.toNat + 3 + kL.toNat]'(ar_lit_lt hkL_lt hsz_bd) = l)
    (hscL : ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl
      sz32 kL.toNat nszL.toNat false rwL fL tmpL) (hmL : ElsArScanMem hp h0 vs0 tmpL R mL)
    (hJstep : ∀ (nszB : BitVec 32) (tmpB : List (BitVec 32)) mB,
      ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
        (kL.toNat + 1) nszB.toNat false rwL true tmpB → ElsArScanMem hp h0 vs0 tmpB R mB →
      Jstep.1 (false, rwL, true, nszB, ()) mB) :
    wp Γ Q X (elsArScanLSub hp rl h0.tmp_lits rwL nszL Jstep) mL := by
  have hmv := hb0.dense.max_vars_lt; unfold dimacsBound at hmv; have hcv_le := hb0.dense.cur_vars_le
  have htlL := hscL.tmp_len; have hnszL_le := hscL.nsz_le
  have hnsz_sz : nszL.toNat < sz32.toNat := Nat.lt_of_le_of_lt hscL.nsz_le hkL_lt
  have hnsz_mv : nszL.toNat < h0.max_vars.toNat :=
    Nat.lt_of_lt_of_le hnsz_sz (Nat.le_trans hsz_le_cv hcv_le)
  have hnsz1_nat : (nszL + 1).toNat = nszL.toNat + 1 :=
    ar_bv32_add1 hnsz_mv (Nat.le_refl _) hb0.dense.max_vars_lt
  unfold elsArScanLSub
  refine wp_join_state1 (fun nszB : BitVec 32 => nszB) (fun nszB mB => ∃ tmpB : List (BitVec 32),
      ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
        (kL.toNat + 1) nszB.toNat false rwL true tmpB ∧ ElsArScanMem hp h0 vs0 tmpB R mB) ?_ ?_
  · rintro _ nszB mB ⟨tmpB, hscB, hmB⟩; rw [Blocks.get_here]; dsimp only
    sym => fsteps_nogrp; ftactic => exact hJstep nszB tmpB mB hscB hmB
  · intro _ _
    sym => fsteps_nogrp; ftactic =>
      rename_i mS tmpS htmpS_eq _ hmS
      refine ⟨tmpS, ?_, elsAr_scan_perm hmS⟩
      rw [htmpS_eq, hnsz1_nat]
      exact elsScanInv_step_l hscL hinv0.arena_nodup hcr_ref hng_cr hsz_c hsz_bd hkL_lt
        hnsz_mv hrl_lt heqv_l_rl hcur_l

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArScanLSub
private theorem elsAr_scan_else_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {cr l rl sz32 nszL kL other : BitVec 32} {rwL fL : Bool} {tmpL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mL : Mem 64} {Jout : Tup Cont [[.bool, .bool, .bool, i32, i32]]}
    {Jstep : Tup Cont [[.bool, .bool, .bool, i32]]}
    (hb0 : SweepHdrBounds h0) (hinv0 : SweepDenseInvExceptL F0 F_cur h0 vs0 l.toNat)
    (hlen0 : ArrLensOk h0 sweepElsArArrs vs0)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hng_cr : arenaClauseGarb vs0.arena cr.toNat = false)
    (hsz_c : arenaClauseSize vs0.arena cr.toNat = sz32.toNat)
    (hsz_le_cv : sz32.toNat ≤ h0.cur_vars.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vs0.arena.length) (hkL_lt : kL.toNat < sz32.toNat)
    (hoth_eq : vs0.arena[cr.toNat + 3 + kL.toNat]'(ar_lit_lt hkL_lt hsz_bd) = other)
    (hoth_lt : other.toNat < 2 * h0.cur_vars.toNat) (hne_l : other ≠ l)
    (hscL : ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl
      sz32 kL.toNat nszL.toNat false rwL fL tmpL) (hmL : ElsArScanMem hp h0 vs0 tmpL R mL)
    (hJout_sat : Jout.1 (true, rwL, fL, nszL, kL, ()) mL)
    (hJstep : ∀ (rwB : Bool) (nszB : BitVec 32) (tmpB : List (BitVec 32)) mB,
      ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
        (kL.toNat + 1) nszB.toNat false rwB fL tmpB → ElsArScanMem hp h0 vs0 tmpB R mB →
      Jstep.1 (false, rwB, fL, nszB, ()) mB) : wp Γ Q X
      (elsArScanElseSub hp rl h0.values h0.tmp_lits Jout rwL fL nszL kL other Jstep) mL := by
  have hmv := hb0.dense.max_vars_lt; unfold dimacsBound at hmv; have hcv_le := hb0.dense.cur_vars_le
  have hva_len : vs0.values.length = 2 * h0.max_vars.toNat := hlen0 .values (by decide)
  have htlL := hscL.tmp_len; have hnszL_le := hscL.nsz_le
  have hoth_va : other.toNat < vs0.values.length :=
    hva_len.symm ▸ Nat.lt_of_lt_of_le hoth_lt (Nat.mul_le_mul_left 2 hcv_le)
  have hnsz_mv : nszL.toNat < h0.max_vars.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hscL.nsz_le hkL_lt) (Nat.le_trans hsz_le_cv hcv_le)
  have hnsz1_nat : (nszL + 1).toNat = nszL.toNat + 1 :=
    ar_bv32_add1 hnsz_mv (Nat.le_refl _) hb0.dense.max_vars_lt
  unfold elsArScanElseSub
  refine wp_join_state (ts := [.bool, .bool, i32])
    (proj := fun p : Bool × Bool × BitVec 32 => (p.1, p.2.1, p.2.2, ()))
    (fun (satB, rwB, nszB) mB => satB = false ∧ ∃ tmpB : List (BitVec 32),
        ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
          (kL.toNat + 1) nszB.toNat false rwB fL tmpB ∧ ElsArScanMem hp h0 vs0 tmpB R mB) ?_ ?_
  · rintro _ ⟨satB, rwB, nszB⟩ mB ⟨rfl, tmpB, hscB, hmB⟩; rw [Blocks.get_here]; dsimp only
    sym => fsteps_nogrp; ftactic => exact hJstep rwB nszB tmpB mB hscB hmB
  · intro _ hJelse
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hoth_rl : other = rl := by assumption
        exact hJelse (false, true, nszL) mL
          ⟨rfl, tmpL, elsScanInv_step_rl hscL hsz_bd hkL_lt (hoth_eq.trans hoth_rl), hmL⟩
      · ftactic => exact hJout_sat
      · ftactic => exact hJout_sat
      · ftactic =>
        have hne_rl : other ≠ rl := by assumption
        have hne_rl1 : other ≠ (rl ^^^ 1#32) := by assumption
        have hnot_gt : (0#32).slt
            (BitVec.signExtend 32 (vs0.values[other.toNat]'hoth_va)) = false := by assumption
        refine wp_join_state1 (fun nszB : BitVec 32 => nszB)
          (fun nszB mB => ∃ tmpB : List (BitVec 32),
            ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
              (kL.toNat + 1) nszB.toNat false rwL fL tmpB ∧ ElsArScanMem hp h0 vs0 tmpB R mB) ?_ ?_
        · rintro _ nszB mB ⟨tmpB, hscB, hmB⟩; rw [Blocks.get_here]; dsimp only
          sym => fsteps_nogrp; ftactic => exact hJelse (false, rwL, nszB) mB ⟨rfl, tmpB, hscB, hmB⟩
        · intro _ _
          sym =>
            fsteps_nogrp
            · ftactic =>
              rename_i mS tmpS htmpS_eq _ hmS
              refine ⟨tmpS, ?_, elsAr_scan_perm hmS⟩
              rw [htmpS_eq, hnsz1_nat]
              exact elsScanInv_step_push hscL hinv0.arena_nodup hcr_ref hng_cr hsz_c hsz_bd
                hkL_lt hnsz_mv hoth_lt hoth_eq hne_l hne_rl hne_rl1
            · ftactic =>
              have hne0 : BitVec.signExtend 32 (vs0.values[other.toNat]'hoth_va) ≠
                  BitVec.signExtend 32 0#8 := by assumption
              have hdom := hinv0.trail_ok.vals_domain other.toNat hoth_lt
              rw [List.getElem?_eq_getElem hoth_va, Option.getD_some] at hdom
              have hff : vs0.values[other.toNat]?.getD 0#8 = 0xFF#8 := by
                rw [List.getElem?_eq_getElem hoth_va, Option.getD_some]
                rcases hdom with h | h | h
                · rw [h] at hne0; exact absurd rfl hne0
                · rw [h] at hnot_gt; cases hnot_gt
                · exact h
              exact ⟨tmpL, elsScanInv_step_false hscL hsz_bd hkL_lt hoth_eq
                (els_exceptL_vals_false_entails hinv0 hoth_lt hff), hmL⟩

set_option allowUnsafeReducibility true in
attribute [irreducible] elsArScanElseSub
private theorem elsAr_scan_iter_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {cr l rl sz32 kL : BitVec 32} {rwL fL : Bool} {tmpL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mL : Mem 64} {Jlp : Tup Cont [[.bool, .bool, i32, i32]]}
    {k_l : Tup Cont [[.bool, .bool, .bool, i32]] → Expr Val Cont [i64]}
    {k_else : Val i32 → Tup Cont [[.bool, .bool, .bool, i32]] → Expr Val Cont [i64]}
    (hb0 : SweepHdrBounds h0) (hsz_le_cv : sz32.toNat ≤ h0.cur_vars.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vs0.arena.length) (hkL_lt : kL.toNat < sz32.toNat)
    (hmL : ElsArScanMem hp h0 vs0 tmpL R mL)
    (hJlp : ∀ (rwB fB : Bool) (nszB : BitVec 32) (tmpB : List (BitVec 32)) mB,
      ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
        (kL + 1#32).toNat nszB.toNat false rwB fB tmpB → ElsArScanMem hp h0 vs0 tmpB R mB →
      Jlp.1 (rwB, fB, nszB, kL + 1#32, ()) mB)
    (hKL : vs0.arena[cr.toNat + 3 + kL.toNat]'(ar_lit_lt hkL_lt hsz_bd) = l →
      ∀ Jstep : Tup Cont [[.bool, .bool, .bool, i32]],
        (∀ (nszB : BitVec 32) (tmpB : List (BitVec 32)) mB,
          ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
            (kL.toNat + 1) nszB.toNat false rwL true tmpB → ElsArScanMem hp h0 vs0 tmpB R mB →
          Jstep.1 (false, rwL, true, nszB, ()) mB) → wp Γ Q X (k_l Jstep) mL)
    (hKElse : ∀ other : BitVec 32,
      vs0.arena[cr.toNat + 3 + kL.toNat]'(ar_lit_lt hkL_lt hsz_bd) = other → other ≠ l →
      ∀ Jstep : Tup Cont [[.bool, .bool, .bool, i32]],
        (∀ (rwB : Bool) (nszB : BitVec 32) (tmpB : List (BitVec 32)) mB,
          ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl sz32
            (kL.toNat + 1) nszB.toNat false rwB fL tmpB → ElsArScanMem hp h0 vs0 tmpB R mB →
          Jstep.1 (false, rwB, fL, nszB, ()) mB) → wp Γ Q X (k_else other Jstep) mL) :
    wp Γ Q X (elsArScanIterSlice cr l h0.arena Jlp kL k_l k_else) mL := by
  have hk1_nat : (kL + 1#32).toNat = kL.toNat + 1 :=
    ar_bv32_add1 hkL_lt (Nat.le_trans hsz_le_cv hb0.dense.cur_vars_le) hb0.dense.max_vars_lt
  have hidx_bd : cr.toNat + 3 + kL.toNat < vs0.arena.length := ar_lit_lt hkL_lt hsz_bd
  have hidx_bd' : cr.toNat + kL.toNat + 3 < vs0.arena.length :=
    ar_comm_3 cr.toNat kL.toNat ▸ hidx_bd
  have hoth_eq : vs0.arena[cr.toNat + 3 + kL.toNat]'hidx_bd =
      vs0.arena[cr.toNat + kL.toNat + 3]'hidx_bd' := by congr 1; exact ar_comm_3 cr.toNat kL.toNat
  have hLB : True ∧ _ := ⟨trivial, hKL⟩; clear hKL
  have hEB : True ∧ _ := ⟨trivial, hKElse⟩; clear hKElse; unfold elsArScanIterSlice
  sym => fsteps_nogrp; ftactic =>
    refine wp_join_state (ts := [.bool, .bool, .bool, i32])
      (proj := fun p : Bool × Bool × Bool × BitVec 32 => (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
      (fun (satB, rwB, fB, nszB) mB => satB = false ∧ ∃ tmpB : List (BitVec 32),
          ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena
            cr l rl sz32 (kL.toNat + 1) nszB.toNat false rwB fB tmpB ∧
          ElsArScanMem hp h0 vs0 tmpB R mB)
      (by
        rintro _ ⟨satB, rwB, fB, nszB⟩ mB ⟨rfl, tmpB, hscB, hmB⟩; rw [Blocks.get_here]; dsimp only
        sym => fsteps_nogrp; ftactic => exact hJlp rwB fB nszB tmpB mB (by rwa [hk1_nat]) hmB) ?_
    intro Jstep hJstep
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hoth_l : vs0.arena[cr.toNat + kL.toNat + 3]'hidx_bd' = l := by assumption
        exact hLB.2 (hoth_eq.trans hoth_l) (Jstep, ())
          (fun nszB tmpB mB hscB hmB => hJstep (false, rwL, true, nszB) mB ⟨rfl, tmpB, hscB, hmB⟩)
      · ftactic =>
        have hne_l : vs0.arena[cr.toNat + kL.toNat + 3]'hidx_bd' ≠ l := by assumption
        exact hEB.2 _ hoth_eq hne_l (Jstep, ())
          (fun rwB nszB tmpB mB hscB hmB =>
            hJstep (false, rwB, fL, nszB) mB ⟨rfl, tmpB, hscB, hmB⟩)
private theorem elsAr_scan_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 : FullHdr} {vs0 : ArrVals}
    {cr l rl hdr sz32 : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hb0 : SweepHdrBounds h0) (hinv0 : SweepDenseInvExceptL F0 F_cur h0 vs0 l.toNat)
    (hlen0 : ArrLensOk h0 sweepElsArArrs vs0)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hrl_lt : rl.toNat < 2 * h0.cur_vars.toNat)
    (heqv_l_rl : LitEquiv (cnfOfClauses F_cur) l.toNat rl.toNat)
    (hng_cr : arenaClauseGarb vs0.arena cr.toNat = false)
    (hsz_c : arenaClauseSize vs0.arena cr.toNat = sz32.toNat)
    (hsz_le_cv : sz32.toNat ≤ h0.cur_vars.toNat)
    (hsz_bd : cr.toNat + 3 + sz32.toNat ≤ vs0.arena.length)
    (hm : ElsArScanMem hp h0 vs0 vs0.tmp_lits R m)
    (hPost : ∀ (sat1 repr1 found1 : Bool) (nsz1 k1 : BitVec 32) (m1 : Mem 64)
      (tmp1 : List (BitVec 32)),
      ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl
        sz32 k1.toNat nsz1.toNat sat1 repr1 found1 tmp1 → (sat1 = false → k1.toNat = sz32.toNat) →
      ElsArScanMem hp h0 vs0 tmp1 R m1 →
      wp Γ Q X (elsArPostScanSub hp cr rl h0.arena hdr sz32 h0.tmp_lits sat1 repr1 found1 nsz1)
        m1) :
    wp Γ Q X (elsArScanGroupSub hp cr l rl h0.arena hdr sz32 h0.values h0.tmp_lits) m := by
  rw [elsArScanGroupSub_decomp]
  have htmp_len : vs0.tmp_lits.length = h0.max_vars.toNat := hlen0 .tmp_lits (by decide)
  unfold elsArScanLoopSlice
  refine wp_join_state (ts := [.bool, .bool, .bool, i32, i32])
    (proj := fun p : Bool × Bool × Bool × BitVec 32 × BitVec 32 =>
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ()))
    (fun (sat1, repr1, found1, nsz1, k1) m1 => ∃ tmp1 : List (BitVec 32),
      ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl
        sz32 k1.toNat nsz1.toNat sat1 repr1 found1 tmp1 ∧
      (sat1 = false → k1.toNat = sz32.toNat) ∧ ElsArScanMem hp h0 vs0 tmp1 R m1)
    (fun _ ⟨sat1, repr1, found1, nsz1, k1⟩ m1 ⟨tmp1, hsc1, hk1_eq, hm1⟩ => by
      rw [Blocks.get_here]; exact hPost sat1 repr1 found1 nsz1 k1 m1 tmp1 hsc1 hk1_eq hm1) ?_
  intro Jout hJout
  refine wp_while_state (ts := [.bool, .bool, i32, i32])
    (fun s : Bool × Bool × BitVec 32 × BitVec 32 × List (BitVec 32) =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, ())) (fun s => sz32.toNat - s.2.2.2.1.toNat)
    (fun (rwL, fL, nszL, kL, tmpL) mL =>
      ElsScanInv F_cur h0.max_vars.toNat h0.cur_vars.toNat vs0.arena cr l rl
        sz32 kL.toNat nszL.toNat false rwL fL tmpL ∧ ElsArScanMem hp h0 vs0 tmpL R mL) ?_ ?_
  · intro _ hJlp
    sym => fsteps_nogrp; ftactic =>
      exact hJlp (false, false, 0#32, 0#32, vs0.tmp_lits) m ⟨elsScanInv_init htmp_len, hm⟩
  · rintro Jlp ⟨rwL, fL, nszL, kL, tmpL⟩ mL ⟨hscL, hmL⟩ hJlp
    rw [Blocks.get_here]; dsimp only; have hkL_le := hscL.k_le
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hkL_lt : kL.toNat < sz32.toNat := by assumption
        have hk1_nat : (kL + 1#32).toNat = kL.toNat + 1 :=
          ar_bv32_add1 hkL_lt (Nat.le_trans hsz_le_cv hb0.dense.cur_vars_le) hb0.dense.max_vars_lt
        rw [elsArScanIterSub_decomp]
        refine elsAr_scan_iter_wp (fL := fL) hb0 hsz_le_cv hsz_bd hkL_lt hmL
          (fun rwB fB nszB tmpB mB hscB hmB =>
            hJlp (rwB, fB, nszB, kL + 1#32, tmpB) mB
              (by dsimp only; rw [hk1_nat]; exact ar_sub_lt_sub (Nat.lt_succ_self _) hkL_lt)
              ⟨hscB, hmB⟩)
          (fun hcur_l Jstep hJstep =>
            elsAr_scan_l_wp hb0 hinv0 hcr_ref hrl_lt heqv_l_rl hng_cr hsz_c hsz_le_cv hsz_bd
              hkL_lt hcur_l hscL hmL hJstep) (fun other hoth_eq hne_l Jstep hJstep => ?_)
        have hidx_bd : cr.toNat + 3 + kL.toNat < vs0.arena.length := ar_lit_lt hkL_lt hsz_bd
        have hoth_lt : other.toNat < 2 * h0.cur_vars.toNat :=
          hoth_eq ▸ hinv0.arena.lits_lt cr.toNat hcr_ref hng_cr _ (by
            rw [arenaClauseLits_mem_iff (by rw [hsz_c]; exact hsz_bd)]
            exact ⟨kL.toNat, by rw [hsz_c]; exact hkL_lt, by
              rw [List.getElem?_eq_getElem hidx_bd, Option.getD_some]⟩)
        exact elsAr_scan_else_wp hb0 hinv0 hlen0 hcr_ref hng_cr hsz_c hsz_le_cv hsz_bd hkL_lt
          hoth_eq hoth_lt hne_l hscL hmL (hJout (true, rwL, fL, nszL, kL) mL
            ⟨tmpL, ⟨hscL.tmp_len, hscL.k_le, hscL.nsz_le, hscL.tmp_lt, hscL.nodup, hscL.src,
              hscL.found_iff, hscL.found_src, (fun h => by cases h)⟩, (fun h => by cases h), hmL⟩)
          hJstep
      · ftactic =>
        have hk_eq : kL.toNat = sz32.toNat :=
          Nat.le_antisymm hkL_le (Nat.not_lt.mp ‹¬ kL.toNat < sz32.toNat›)
        exact hJout (false, rwL, fL, nszL, kL) mL ⟨tmpL, hscL, fun _ => hk_eq, hmL⟩
private theorem elsAr_prologue_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {hp : BitVec 64} {cr l rl : BitVec 32}
    {h0 : FullHdr} {F0 : CNF Nat} {F_cur : List (List Nat)} {vs0 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    {k_scan : Val i64 → Val i32 → Val i32 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (st0 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs0)
    (hb0 : SweepHdrBounds h0) (hinv0 : SweepDenseInvExceptL F0 F_cur h0 vs0 l.toNat)
    (hlen0 : ArrLensOk h0 sweepElsArArrs vs0)
    (hcr_ref : cr.toNat ∈ arenaClauseRefs vs0.arena h0.arena_len.toNat)
    (hm0 : (Eq (h0.At hp) ⋆ ArrSet h0 sweepElsArArrs vs0 ⋆ R) m)
    (hQ : ElsArPostQ F0 F_cur hp h0 vs0 l rl R Q)
    (hScan : ∀ (hcr_bd : cr.toNat < vs0.arena.length) (hcr2_bd : cr.toNat + 2 < vs0.arena.length),
      arenaClauseGarb vs0.arena cr.toNat = false →
      arenaClauseSize vs0.arena cr.toNat = (vs0.arena[cr.toNat + 2]'hcr2_bd).toNat →
      (vs0.arena[cr.toNat + 2]'hcr2_bd).toNat ≤ h0.cur_vars.toNat →
      cr.toNat + 3 + (vs0.arena[cr.toNat + 2]'hcr2_bd).toNat ≤ vs0.arena.length →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits vs0.arena cr.toNat)) →
      ElsArScanMem hp h0 vs0 vs0.tmp_lits R m →
      wp Γ Q X (k_scan h0.arena (vs0.arena[cr.toNat]'hcr_bd) (vs0.arena[cr.toNat + 2]'hcr2_bd)
        h0.values h0.tmp_lits) m) : wp Γ Q X (elsArPrologueSlice hp cr k_scan) m := by
  have har_len : vs0.arena.length = h0.arena_cap.toNat := hlen0 .arena (by decide)
  have hal_le := hb0.dense.arena_len_le
  have hal_ar : h0.arena_len.toNat ≤ vs0.arena.length := har_len ▸ hal_le
  have hwf := hinv0.arena.refs_wf cr.toNat hcr_ref
  have hcr_sz_le : cr.toNat + 3 + arenaClauseSize vs0.arena cr.toNat ≤ h0.arena_len.toNat :=
    Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have hcr_sz_bd : cr.toNat + 3 + arenaClauseSize vs0.arena cr.toNat ≤ vs0.arena.length :=
    Nat.le_trans hcr_sz_le hal_ar
  have hcr_bd : cr.toNat < vs0.arena.length :=
    Nat.add_zero cr.toNat ▸ ar_hdr_lt (by decide : 0 < 3) hcr_sz_bd
  have hcr2_bd : cr.toNat + 2 < vs0.arena.length := ar_hdr_lt (by decide : 2 < 3) hcr_sz_bd
  have hm := elsAr_unpack_scan hm0; clear hm0; have hSB : True ∧ _ := ⟨trivial, hScan⟩; clear hScan
  unfold elsArPrologueSlice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state0 (fun (_ : Unit) mj => mj = m) ?_ ?_
      · rintro _ _ mj rfl
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          ftactic =>
            exact elsAr_ret st0 rfl rfl (fun _ _ => rfl) (Or.inr (Or.inl (by decide)))
              (fun h => by cases h) (fun h => by cases h) (elsAr_pack_scan hm) hQ
      · intro _ hJret
        sym =>
          fsteps_nogrp
          · ftactic => exact hJret () m rfl
          · ftactic => exact hJret () m rfl
          · ftactic => exact hJret () m rfl
          · ftactic =>
            have hng_cr : arenaClauseGarb vs0.arena cr.toNat = false := by
              unfold arenaClauseGarb arenaHdr
              rw [List.getElem?_eq_getElem hcr_bd, Option.getD_some]
              have h0' : ((vs0.arena[cr.toNat]'hcr_bd) &&& 524288#32) = 0#32 := by assumption
              simpa using h0'
            have hsz_c : arenaClauseSize vs0.arena cr.toNat =
                (vs0.arena[cr.toNat + 2]'hcr2_bd).toNat := by
              unfold arenaClauseSize; rw [List.getElem?_eq_getElem hcr2_bd, Option.getD_some]
            have hsz_le_cv : (vs0.arena[cr.toNat + 2]'hcr2_bd).toNat ≤ h0.cur_vars.toNat :=
              hsz_c ▸ elsAr_clause_sz_le_cv hinv0.arena hinv0.arena_nodup hcr_ref hng_cr hal_ar
            have hsz_bd : cr.toNat + 3 + (vs0.arena[cr.toNat + 2]'hcr2_bd).toNat ≤
                vs0.arena.length := hsz_c ▸ hcr_sz_bd
            have hent_cr := hinv0.arena.entails cr.toNat hcr_ref hng_cr
            exact hSB.2 hcr_bd hcr2_bd hng_cr hsz_c hsz_le_cv hsz_bd hent_cr hm

public theorem kissat_sweep_substitute_arena_wp (Γ : Env)
    (hMarkRem : Γ.Has "kissat_forward_mark_removed_clause" forwardMarkRemovedClauseSpec)
    (hUnit : Γ.Has "kissat_assign_unit" Clause.assignUnitSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hMarkAdd : Γ.Has "kissat_mark_added_literal" markAddedLiteralSpec) :
    ∀ args m Q X, sweepElsArSpec args m Q X →
      Func.wp Γ kissat_sweep_substitute_arena_body args m Q X := by
  rintro ⟨hp, cr, l, rl, ⟨⟩⟩ m Q X
    ⟨h0, F0, F_cur, vs0, R, hb0, hinv0, hlen0, hcr_ref, hl_lt, hrl_lt, _hneq_var, heqv_l_rl,
      hm0, hQ⟩
  have st0 : ElsState F0 F_cur l.toNat h0 vs0 h0 vs0 :=
    ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hinv0.cur_level_zero⟩, rfl, rfl,
     hb0, hinv0, hlen0, fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl⟩
  rw [Func.wp, elsAr_body_eq]
  refine elsAr_prologue_wp st0 hb0 hinv0 hlen0 hcr_ref hm0 hQ ?_
  intro hcr_bd _hcr2_bd hng_cr hsz_c hsz_le_cv hsz_bd hent_cr hm
  refine elsAr_scan_loop_wp hb0 hinv0 hlen0 hcr_ref hrl_lt heqv_l_rl hng_cr hsz_c hsz_le_cv
    hsz_bd hm ?_
  intro sat1 repr1 found1 nsz1 k1 m1 tmp1 hsc1 hk1_eq hm1
  exact elsAr_post_scan_wp hMarkRem hUnit hPush hMarkAdd st0 hcr_ref hcr_bd hl_lt
    hrl_lt hng_cr hsz_c hsz_le_cv hsz_bd hent_cr hsc1 hk1_eq hm1 hQ

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
