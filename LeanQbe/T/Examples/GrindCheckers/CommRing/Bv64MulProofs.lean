/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnProofKit
import LeanQbe.T.Examples.GrindCheckers.CommRing.RpnEvalStepKit
import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.Logic.FrameCalcExt.LoopTacticLemmas

/-!
# `GrindCheckers.CommRing.Bv64MulProofs`: Profile A Multiplication & Exponentiation WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_bv64_mul_row_wp`
* `crp_bv64_mul_slices_wp`
* `crp_bv64_pow_step_wp`
* `crp_bv64_op_pow_wp`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T LeanQbe.T.FC.Ext LeanQbe.T.Examples.GrindCheckers.Common

private theorem mul_len_set {α : Type} {l : List α} {i n : Nat} {v : α}
    (h : l.length = n) : (l.set i v).length = n := by
  rw [List.length_set, h]

private theorem mul_set_lt {l : List (BitVec 64)} {i k : Nat} {v : BitVec 64}
    (h : k < l.length) : k < (l.set i v).length := by
  rw [List.length_set]; exact h

private theorem addr_add_mul8 (p a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    p + (a + b) * 8 = p + BitVec.ofNat 64 (8 * (a.toNat + b.toNat)) :=
  Common.addr_mul8 p (a + b) _ (Common.bv64_add_toNat a b h)

private theorem sep4_1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_1_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_2_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_3_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ B ⋆ D ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem sep4_4 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ R) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem sep4_4_back {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)

private theorem bv64WorkMem_split4 {work unit : BitVec 64}
    {hdr pool tmon tcoef tmpMon tmpCoef ix ix2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bv64WorkMem work unit.toNat hdr pool tmon tcoef tmpMon tmpCoef ix ix2 ⋆ R) m) :
    hdr.length = 2048 ∧ pool.length = 2 * unit.toNat ∧ tmon.length = unit.toNat ∧
    tcoef.length = unit.toNat ∧ 64 ≤ unit.toNat ∧ 2048 + 8 * unit.toNat < 2 ^ 58 ∧
    ∃ Rrest : Mem 64 → Prop,
      (array64 work hdr ⋆ array64 (bv64PtrPool work) pool ⋆
       array64 (bv64PtrTmon work unit) tmon ⋆ array64 (bv64PtrTcoef work unit) tcoef ⋆ Rrest) m ∧
      ∀ (hdr' pool' tm' tc' : List (BitVec 64)) (m' : Mem 64),
        hdr'.length = 2048 → pool'.length = 2 * unit.toNat →
        tm'.length = unit.toNat → tc'.length = unit.toNat →
        (array64 work hdr' ⋆ array64 (bv64PtrPool work) pool' ⋆
         array64 (bv64PtrTmon work unit) tm' ⋆ array64 (bv64PtrTcoef work unit) tc' ⋆ Rrest) m' →
        (Bv64WorkMem work unit.toNat hdr' pool' tm' tc' tmpMon tmpCoef ix ix2 ⋆ R) m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hsep⟩ := bv64WorkMem_to_sep hm
  let tailP : Mem 64 → Prop :=
    array64 (bv64PtrTmpMon work unit) tmpMon ⋆
    array64 (bv64PtrTmpCoef work unit) tmpCoef ⋆
    array64 (bv64PtrIx work unit) ix ⋆
    array64 (bv64PtrIx2 work unit) ix2 ⋆ R
  refine ⟨h1, h2, h3, h4, h9, h10, tailP, ?_, fun _ _ _ _ _ hh' hp' htm' htc' hm' => ?_⟩
  · simp only [tailP, sep_assoc] at hsep ⊢; exact hsep
  · refine bv64WorkMem_of_sep hh' hp' htm' htc' h5 h6 h7 h8 h9 h10 ?_
    simp only [tailP, sep_assoc] at hm' ⊢; exact hm'

/-! ## 1. `crp_bv64_mul_row_wp` -/

private theorem bv64_mul_row_zero_den (ctx : Context (BitVec 64))
    (pool tmon tcoef : List (BitVec 64)) (ma ca : BitVec 64)
    (bbase j : Nat) (hbm : bbase + j + 1 ≤ tmon.length) (hbc : bbase + j + 1 ≤ tcoef.length)
    (hz : ca * tcoef.getD (bbase + j) 0#64 = 0#64) :
    (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool (polySlice tmon tcoef bbase (j + 1)) =
    (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool (polySlice tmon tcoef bbase j) := by
  rw [polySlice_succ _ _ _ _ hbm hbc, polyDenA_append, Semiring.left_distrib]
  have hterm : (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
      polyDenA ctx pool [(tmon[bbase + j]'(by omega), tcoef[bbase + j]'(by omega))] = 0#64 := by
    simp only [polyDenA, BitVec.add_zero]
    rw [bv64_getElem_getD0 tcoef (by omega) rfl]
    have hrearr : (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
        (tcoef.getD (bbase + j) 0#64 *
          monWordsDen ctx (monSlice pool (tmon[bbase + j]'(by omega)).toNat)) =
        (ca * tcoef.getD (bbase + j) 0#64) *
          (monWordsDen ctx (monSlice pool ma.toNat) *
            monWordsDen ctx (monSlice pool (tmon[bbase + j]'(by omega)).toNat)) := by
      rw [Semiring.mul_assoc, Semiring.mul_assoc]
      congr 1
      rw [← Semiring.mul_assoc (monWordsDen ctx (monSlice pool ma.toNat)),
        CommSemiring.mul_comm (monWordsDen ctx (monSlice pool ma.toNat)),
        Semiring.mul_assoc]
    rw [hrearr, hz, BitVec.zero_mul]
  rw [hterm, BitVec.add_zero]

private theorem bv64_mul_row_nz_den (ctx : Context (BitVec 64))
    {pool pool1 pool2 tmon tcoef tm1 tc1 tm2 tc2 : List (BitVec 64)}
    {mtop0 mtop mtop2 ttop cnt0 cnt bbase j unit : Nat} {ma ca c : BitVec 64}
    (_hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (hp2L : pool2.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hmLe1 : mtop0 ≤ mtop) (hmLe2 : mtop ≤ mtop2) (hm2U : mtop2 ≤ 2 * unit)
    (hp1Pref : pool1.take mtop0 = pool.take mtop0)
    (hp2Pref : pool2.take mtop = pool1.take mtop)
    (hfit : ttop + cnt + 1 ≤ unit) (hbb : bbase + j + 1 ≤ ttop)
    (hmaV : MonValid pool mtop0 ma.toNat)
    (hmbV : MonValid pool mtop0 (tmon.getD (bbase + j) 0#64).toNat)
    (hmV1 : ∀ k < ttop + cnt, MonValid pool1 mtop (tm1.getD k 0#64).toNat)
    (htm2 : tm2 = tm1.set (ttop + cnt) (BitVec.ofNat 64 mtop))
    (htc2 : tc2 = tc1.set (ttop + cnt) c)
    (hcEq : c = ca * tcoef.getD (bbase + j) 0#64)
    (hmonEq : monWordsDen ctx (monSlice pool2 mtop) =
      monWordsDen ctx (monSlice pool1 ma.toNat) *
        monWordsDen ctx (monSlice pool1 (tmon.getD (bbase + j) 0#64).toNat))
    (hden1 : polyDenA ctx pool1 (polySlice tm1 tc1 ttop cnt) =
      polyDenA ctx pool (polySlice tmon tcoef ttop cnt0) +
        (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenA ctx pool (polySlice tmon tcoef bbase j)) :
    polyDenA ctx pool2 (polySlice tm2 tc2 ttop (cnt + 1)) =
      polyDenA ctx pool (polySlice tmon tcoef ttop cnt0) +
        (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
          polyDenA ctx pool (polySlice tmon tcoef bbase (j + 1)) := by
  have htm2L : tm2.length = unit := by rw [htm2]; simp [htm1L]
  have htc2L : tc2.length = unit := by rw [htc2]; simp [htc1L]
  rw [polySlice_succ _ _ _ _ (by omega) (by omega), polyDenA_append]
  have hpref : polySlice tm2 tc2 ttop cnt = polySlice tm1 tc1 ttop cnt :=
    polySlice_prefix (by rw [htm2, bv64_take_set_ge _ _ _ _ (by omega)])
      (by rw [htc2, bv64_take_set_ge _ _ _ _ (by omega)]) (Nat.le_refl _)
      (by omega) (by omega) (by omega) (by omega)
  rw [hpref]
  have htv : TermsMonValid pool1 mtop (polySlice tm1 tc1 ttop cnt) := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hlen : (polySlice tm1 tc1 ttop cnt).length = cnt :=
      polySlice_length _ _ _ _ (by omega) (by omega)
    rw [polySlice_getElem _ _ _ _ i (by omega) (by omega) (by omega),
      bv64_getElem_getD0 tm1 (by omega) rfl]
    exact hmV1 (ttop + i) (by omega)
  rw [(polyDenA_prefix ctx hp2Pref hmLe2 (by omega) htv).2, hden1]
  have htmAt : tm2[ttop + cnt]'(by omega) = BitVec.ofNat 64 mtop := by
    rw [bv64_getElem_getD0 tm2 (by omega) rfl, htm2, bv64_getD_set_self _ _ _ (by omega)]
  have htcAt : tc2[ttop + cnt]'(by omega) = c := by
    rw [bv64_getElem_getD0 tc2 (by omega) rfl, htc2, bv64_getD_set_self _ _ _ (by omega)]
  have hmtopSmall : mtop < 2 ^ 64 := by omega
  have hmaS := (monValid_prefix hp1Pref hmLe1 (by omega) hmaV).2
  have hmbS := (monValid_prefix hp1Pref hmLe1 (by omega) hmbV).2
  rw [polySlice_succ _ _ _ _ (by omega) (by omega), polyDenA_append, Semiring.left_distrib,
    ← BitVec.add_assoc]
  congr 1
  simp only [polyDenA, htmAt, htcAt, BitVec.add_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hmtopSmall, hmonEq, hmaS, hmbS, hcEq]
  rw [bv64_getElem_getD0 tmon (by omega) rfl, bv64_getElem_getD0 tcoef (by omega) rfl]
  rw [Semiring.mul_assoc, Semiring.mul_assoc]
  congr 1
  rw [← Semiring.mul_assoc (tcoef.getD (bbase + j) 0#64),
    CommSemiring.mul_comm (tcoef.getD (bbase + j) 0#64), Semiring.mul_assoc]

/-- `crp_bv64_mul_row` satisfies `bv64MulRowSpec`. -/
public theorem crp_bv64_mul_row_wp (Γ : Env) (hMonMul : Γ.Has "crp_mon_mul" monMulSpec) :
    ∀ xs m Q X, bv64MulRowSpec xs m Q X → Func.wp Γ crp_bv64_mul_row_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (ma : BitVec 64), (ca : BitVec 64),
    (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm,
     hmtop1, hmtopLe, hp0, hfit0, hbbnd, hmaV, hmV0, hQ⟩
  obtain ⟨hhL, hpL, htmL, htcL, _, hu58, Rrest, hsep, hre⟩ := bv64WorkMem_split4 hm
  clear hm
  have hh0 : 0 < hdr.length := hhL ▸ by decide
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have hh14 : 14 < hdr.length := hhL ▸ by decide
  have hmtopEq : hdr[0]'hh0 = hdr.getD 0 0#64 := bv64_getElem_getD0 hdr hh0 rfl
  have httopEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have hcntEq : hdr[14]'hh14 = hdr.getD 14 0#64 := bv64_getElem_getD0 hdr hh14 rfl
  have huLt64 : unit.toNat < 2 ^ 64 := by omega
  have hremEq : (unit - hdr[1]'hh1).toNat = unit.toNat - (hdr[1]'hh1).toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [httopEq]; exact Nat.le_trans (Nat.le_add_right _ _) hfit0))
  have hmcapEq : (2 * unit).toNat = 2 * unit.toNat := by
    rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp crp_bv64_mul_row_body; dsimp only [op1, op2]
  refine kit_wp_mul_add (kit_wp_step_mul_i64
    (kit_wp_mul_add (kit_wp_mul_add (kit_wp_step_mul_i64 ?_))))
  refine kit_wp_mul_add (wp_load_array64 (i := 0) (kit_addr_mul8_imm work 0) hh0 (sep4_1 hsep) ?_)
  refine kit_wp_mul_add (wp_load_array64 (i := 1) (kit_addr_mul8_imm work 1) hh1 (sep4_1 hsep) ?_)
  refine kit_wp_mul_add
    (wp_load_array64 (i := 14) (kit_addr_mul8_imm work 14) hh14 (sep4_1 hsep) ?_)
  refine kit_wp_step_sub_i64 ?_
  refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (mtop, cnt, j, ()) ml =>
      ∃ (pool1 tm1 tc1 : List (BitVec 64)),
        pool1.length = 2 * unit.toNat ∧ tm1.length = unit.toNat ∧ tc1.length = unit.toNat ∧
        (array64 work hdr ⋆ array64 (bv64PtrPool work) pool1 ⋆
         array64 (bv64PtrTmon work unit) tm1 ⋆
         array64 (bv64PtrTcoef work unit) tc1 ⋆ Rrest) ml ∧
        j.toNat ≤ blen.toNat ∧
        (hdr.getD 0 0#64).toNat ≤ mtop.toNat ∧ mtop.toNat ≤ 2 * unit.toNat ∧
        pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
        (hdr.getD 14 0#64).toNat ≤ cnt.toNat ∧
        (hdr.getD 1 0#64).toNat + cnt.toNat ≤ unit.toNat ∧
        tm1.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
          tmon.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
        tc1.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) =
          tcoef.take ((hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat) ∧
        (∀ k < (hdr.getD 1 0#64).toNat + cnt.toNat,
          MonValid pool1 mtop.toNat (tm1.getD k 0#64).toNat) ∧
        (∀ ctx : Context (BitVec 64),
          polyDenA ctx pool1 (polySlice tm1 tc1 (hdr.getD 1 0#64).toNat cnt.toNat) =
            polyDenA ctx pool
              (polySlice tmon tcoef (hdr.getD 1 0#64).toNat (hdr.getD 14 0#64).toNat) +
              (ca * monWordsDen ctx (monSlice pool ma.toNat)) *
                polyDenA ctx pool (polySlice tmon tcoef bbase.toNat j.toNat)))
    (fun (_, _, j, ()) _ => blen.toNat - j.toNat)
    (fun J hJ => ?_)
    (fun J ((mtop : BitVec 64), (cnt : BitVec 64), (j : BitVec 64), ()) ml hinv ih => ?_)
  · rw [wp_jump]; dsimp only [vals, Arg.val]
    refine hJ _ mem ⟨pool, tmon, tcoef, hpL, htmL, htcL, hsep, Nat.zero_le _,
      by rw [hmtopEq]; exact Nat.le_refl _, by rw [hmtopEq]; exact hmtopLe, rfl,
      by rw [hcntEq]; exact Nat.le_refl _, by rw [hcntEq]; exact hfit0, rfl, rfl,
      by rw [hmtopEq, hcntEq]; exact hmV0, fun ctx => by
        rw [hcntEq]; simp [polySlice_zero, polyDenA]⟩
  · rcases hinv with ⟨pool1, tm1, tc1, hp1L, htm1L, htc1L, hml, hjle, hmLe, hmU,
      hp1Pref, hcntLe, hfit, htm1Pref, htc1Pref, hmV1, hden1⟩
    clear hsep
    dsimp only [Blocks.get_here]
    refine kit_wp_jnz_ult (fun hjlt => ?_) fun hjge => ?_
    · -- `j < blen`
      dsimp only [Arg.val] at hjlt
      have hbjLt : bbase.toNat + j.toNat < (hdr.getD 1 0#64).toNat + (hdr.getD 14 0#64).toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt bbase.toNat)
          (Nat.le_trans hbbnd (Nat.le_add_right _ _))
      have hbjU : bbase.toNat + j.toNat < unit.toNat := Nat.lt_of_lt_of_le hbjLt hfit0
      have hsrcLtC : bbase.toNat + j.toNat < tc1.length := htc1L ▸ hbjU
      have hbj64 : bbase.toNat + j.toNat < 2 ^ 64 := Nat.lt_trans hbjU huLt64
      refine kit_wp_add_mul_add (wp_load_array64
        (addr_add_mul8 (bv64PtrTcoef work unit) bbase j hbj64) hsrcLtC (sep4_4 hml) ?_)
      have hsrcC : tc1[bbase.toNat + j.toNat]'hsrcLtC = tcoef.getD (bbase.toNat + j.toNat) 0#64 :=
        getElem_of_take_eq htc1Pref rfl hbjLt hsrcLtC (htcL ▸ hbjU)
      have hj1 : (j + 1).toNat = j.toNat + 1 :=
        bv64_add1_toNat j (Nat.lt_of_le_of_lt
          (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbjU)) huLt64)
      refine kit_wp_step_mul_i64 (kit_wp_jnz_eq (fun hc0 => ?_) fun hcnz => ?_)
      · -- `c == 0`
        dsimp only [Arg.val] at hc0
        have hz : ca * tcoef.getD (bbase.toNat + j.toNat) 0#64 = 0#64 := by
          rw [← hsrcC]; exact hc0
        refine kit_wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        refine ih (mtop, cnt, j + 1, ()) ml (bv64_dec_measure hjlt)
          ⟨pool1, tm1, tc1, hp1L, htm1L, htc1L, hml, by rw [hj1]; exact hjlt, hmLe, hmU,
           hp1Pref, hcntLe, hfit, htm1Pref, htc1Pref, hmV1, fun ctx => ?_⟩
        rw [hj1, bv64_mul_row_zero_den ctx pool tmon tcoef ma ca bbase.toNat j.toNat
          (by rw [htmL]; omega) (by rw [htcL]; omega) hz]
        exact hden1 ctx
      · -- `c != 0`
        refine kit_wp_jnz_uge
          (fun _ => by
            rw [wp_ret]
            exact hQ 0#64 hdr pool1 tm1 tc1 ml
              (hre hdr pool1 tm1 tc1 ml hhL hp1L htm1L htc1L hml) (fun h => absurd rfl h))
          fun hcntLt => ?_
        dsimp only [Arg.val] at hcnz hcntLt
        rw [hremEq, httopEq] at hcntLt
        have hsrcLtM : bbase.toNat + j.toNat < tm1.length := htm1L ▸ hbjU
        refine kit_wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (bv64PtrTmon work unit) bbase j hbj64) hsrcLtM (sep4_3 hml) ?_)
        have hsrcM : tm1[bbase.toNat + j.toNat]'hsrcLtM =
            tmon.getD (bbase.toNat + j.toNat) 0#64 :=
          getElem_of_take_eq htm1Pref rfl hbjLt hsrcLtM (htmL ▸ hbjU)
        have hmaV1 : MonValid pool1 mtop.toNat ma.toNat :=
          (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) hmaV).1
        have hmbV0 : MonValid pool (hdr.getD 0 0#64).toNat
            (tmon.getD (bbase.toNat + j.toNat) 0#64).toNat :=
          hmV0 (bbase.toNat + j.toNat) hbjLt
        have hmbV1 : MonValid pool1 mtop.toNat (tm1[bbase.toNat + j.toNat]'hsrcLtM).toNat := by
          rw [hsrcM]; exact (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU) hmbV0).1
        have hp1Lt59 : pool1.length < 2 ^ 59 := by rw [hp1L]; omega
        refine kit_call_step hMonMul
          (bv64PtrPool work, ma, tm1[bbase.toNat + j.toNat]'hsrcLtM, mtop, 2 * unit, ())
          ⟨pool1, _, sep4_2 hml, hp1Lt59, by rw [hmcapEq]; exact hmU,
           by rw [hmcapEq, hp1L]; exact Nat.le_refl _, hmaV1, hmbV1,
           fun nm pool2 m2 hp2L hm2 hp2Pref hnmPost => ?_⟩
        dsimp only
        have hp2L' : pool2.length = 2 * unit.toNat := hp2L.trans hp1L
        refine kit_wp_jnz_eq
          (fun _ => by
            rw [wp_ret]
            exact hQ 0#64 hdr pool2 tm1 tc1 m2
              (hre hdr pool2 tm1 tc1 m2 hhL hp2L' htm1L htc1L (sep4_2_back hm2))
              (fun h => absurd rfl h))
          fun hnmNz => ?_
        dsimp only [Arg.val] at hnmNz
        obtain ⟨hnmGt, hnmLe, hnmV, hmonMulDen⟩ := hnmPost hnmNz
        have hnmU : nm.toNat ≤ 2 * unit.toNat := hmcapEq ▸ hnmLe
        have htcLtU : (hdr[1]'hh1).toNat + cnt.toNat < unit.toNat := by
          rw [httopEq]; omega
        have htc64 : (hdr[1]'hh1).toNat + cnt.toNat < 2 ^ 64 := Nat.lt_trans htcLtU huLt64
        refine kit_wp_add_mul_add (wp_store_array64
          (addr_add_mul8 (bv64PtrTmon work unit) (hdr[1]'hh1) cnt htc64)
          (htm1L ▸ htcLtU) (sep4_3 (sep4_2_back hm2)) fun m3 hm3 => ?_)
        refine kit_wp_add_mul_add (wp_store_array64
          (addr_add_mul8 (bv64PtrTcoef work unit) (hdr[1]'hh1) cnt htc64)
          (htc1L ▸ htcLtU) (sep4_4 (sep4_3_back hm3)) fun m4 hm4 => ?_)
        refine kit_wp_step_add_i64 (kit_wp_step_add_i64 ?_)
        rw [wp_jump]; dsimp only [vals, Arg.val] at hm4 ⊢
        have hcnt1 : (cnt + 1).toNat = cnt.toNat + 1 :=
          bv64_add1_toNat cnt (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htcLtU)) huLt64)
        have hpk1Eq : tm1.set ((hdr[1]'hh1).toNat + cnt.toNat) mtop =
            tm1.set ((hdr.getD 1 0#64).toNat + cnt.toNat) (BitVec.ofNat 64 mtop.toNat) := by
          rw [httopEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        have hpk2Eq : tc1.set ((hdr[1]'hh1).toNat + cnt.toNat)
            (ca * tc1[bbase.toNat + j.toNat]'hsrcLtC) =
            tc1.set ((hdr.getD 1 0#64).toNat + cnt.toNat)
              (ca * tc1[bbase.toNat + j.toNat]'hsrcLtC) := by
          rw [httopEq]
        refine ih (nm, cnt + 1, j + 1, ()) m4 (bv64_dec_measure hjlt)
          ⟨pool2, _, _, hp2L', mul_len_set htm1L, mul_len_set htc1L, sep4_4_back hm4,
           by rw [hj1]; exact hjlt, Nat.le_trans hmLe (Nat.le_of_lt hnmGt), hnmU,
           take_prefix_trans hmLe hp1Pref hp2Pref,
           by rw [hcnt1]; exact Nat.le_succ_of_le hcntLe,
           by rw [hcnt1]; rw [httopEq] at htcLtU; exact htcLtU,
           by rw [hpk1Eq, bv64_take_set_ge _ _ _ _ (Nat.add_le_add_left hcntLe _)]; exact htm1Pref,
           by rw [hpk2Eq, bv64_take_set_ge _ _ _ _ (Nat.add_le_add_left hcntLe _)]; exact htc1Pref,
           ?_, fun ctx => ?_⟩
        · intro k hk; rw [hcnt1] at hk; rw [httopEq]
          by_cases hlt : k < (hdr.getD 1 0#64).toNat + cnt.toNat
          · rw [bv64_getD_set_ne _ _ _ _ (Nat.ne_of_gt hlt)]
            exact (monValid_prefix hp2Pref (Nat.le_of_lt hnmGt) (hp2L' ▸ hnmU) (hmV1 k hlt)).1
          · have hke : k = (hdr.getD 1 0#64).toNat + cnt.toNat := by omega
            subst hke
            rw [bv64_getD_set_self _ _ _ (htm1L ▸ httopEq ▸ htcLtU)]
            exact hnmV
        · rw [hcnt1, hj1]
          have hmonEq : monWordsDen ctx (monSlice pool2 mtop.toNat) =
              monWordsDen ctx (monSlice pool1 ma.toNat) *
                monWordsDen ctx (monSlice pool1
                  (tmon.getD (bbase.toNat + j.toNat) 0#64).toNat) := by
            have hmD := hmonMulDen ctx; rwa [hsrcM] at hmD
          exact bv64_mul_row_nz_den ctx hpL hp1L hp2L' htmL htcL htm1L htc1L hu58
            hmLe (Nat.le_of_lt hnmGt) hnmU hp1Pref hp2Pref
            (by rw [← httopEq]; exact htcLtU)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjlt _) hbbnd)
            hmaV hmbV0 hmV1 hpk1Eq hpk2Eq (by rw [hsrcC]) hmonEq (hden1 ctx)
    · -- `j == blen`: `work[0] = mtop; work[14] = cnt; return 1;`
      dsimp only [Arg.val] at hjge
      have hjeq : j.toNat = blen.toNat := Nat.le_antisymm hjle hjge
      rw [hjeq] at hden1
      refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 0) hh0
        (sep4_1 hml) fun m2 hm2 => ?_)
      refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 14) (mul_set_lt hh14)
        hm2 fun m3 hm3 => ?_)
      rw [wp_ret]; dsimp only [Arg.val] at hm3
      have hwm3 := hre _ pool1 tm1 tc1 m3 (mul_len_set (mul_len_set hhL)) hp1L htm1L htc1L
        (sep4_1_back hm3)
      refine hQ 1#64 _ pool1 tm1 tc1 m3 hwm3 fun _ => ?_
      have hg0 : ((hdr.set 0 mtop).set 14 cnt).getD 0 0#64 = mtop := by
        rw [bv64_getD_set_ne _ _ _ _ (by decide), bv64_getD_set_self _ _ _ hh0]
      have hg14 : ((hdr.set 0 mtop).set 14 cnt).getD 14 0#64 = cnt :=
        bv64_getD_set_self _ _ _ (mul_set_lt hh14)
      exact ⟨fun u hu0 hu14 => by
          rw [bv64_getD_set_ne _ _ _ _ (Ne.symm hu14), bv64_getD_set_ne _ _ _ _ (Ne.symm hu0)],
        by rw [hg0]; exact hmLe, by rw [hg0]; exact hmU, hp1Pref,
        by rw [hg14]; exact hcntLe, by rw [hg14]; exact hfit, htm1Pref, htc1Pref,
        by rw [hg0, hg14]; exact hmV1, fun ctx => by rw [hg14]; exact hden1 ctx⟩

/-! ## 2. `crp_bv64_mul_slices_wp` -/

private theorem bv64_mul_slices_post {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr2 tm2 tc2 hdr' : List (BitVec 64)}
    {abase alen bbase blen ttop cnt k : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit) (hp1L : pool1.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (htm2L : tm2.length = unit) (htc2L : tc2.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 2 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (hfit : ttop.toNat + cnt.toNat ≤ unit) (hkLe : k.toNat ≤ cnt.toNat)
    (hh1Oth : ∀ u, u ≠ 0 → u ≠ 14 → hdr1.getD u 0#64 = hdr.getD u 0#64)
    (hh2Oth : ∀ u, u ≠ 14 → u ≠ 15 → hdr2.getD u 0#64 = hdr1.getD u 0#64)
    (hh2L : hdr2.length = 2048)
    (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (htm2Pref : tm2.take ttop.toNat = tm1.take ttop.toNat)
    (htc2Pref : tc2.take ttop.toNat = tc1.take ttop.toNat)
    (hmV1 : ∀ u < ttop.toNat + cnt.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
      (tm1.getD u 0#64).toNat)
    (hmV2 : ∀ u < k.toNat, MonValid pool1 (hdr1.getD 0 0#64).toNat
      (tm2.getD (ttop.toNat + u) 0#64).toNat)
    (hden1 : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hcombDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm2 tc2 ttop.toNat k.toNat) =
        polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat cnt.toNat))
    (hhdr' : hdr' = ((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k)
    (hu58 : 2048 + 8 * unit < 2 ^ 58) :
    Bv64StateWf unit hdr' pool1 tm2 tc2 ∧
    Bv64IdealSound hdr' pool1 tm2 tc2 ∧
    Bv64Extends hdr pool tmon tcoef hdr' pool1 tm2 tc2 ∧
    hdr'.getD 2 0#64 = hdr.getD 2 0#64 ∧
    hdr'.getD 4 0#64 = hdr.getD 4 0#64 ∧
    (∀ s < (hdr.getD 2 0#64).toNat,
      hdr'.getD (64 + s) 0#64 = hdr.getD (64 + s) 0#64 ∧
      hdr'.getD (128 + s) 0#64 = hdr.getD (128 + s) 0#64 ∧
      hdr'.getD (192 + s) 0#64 = hdr.getD (192 + s) 0#64) ∧
    (∀ u, 10 ≤ u → u ≤ 13 → hdr'.getD u 0#64 = hdr.getD u 0#64) ∧
    (hdr'.getD 5 0#64).toNat + (hdr'.getD 6 0#64).toNat ≤ (hdr'.getD 1 0#64).toNat ∧
    (∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm2 tc2 (hdr'.getD 5 0#64).toNat
        (hdr'.getD 6 0#64).toNat) =
      polyDenA ctx pool (polySlice tmon tcoef abase.toNat alen.toNat) *
        polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat)) := by
  have _ := hhL; have _ := htm1L; have _ := htc1L
  subst hhdr'
  obtain ⟨hg0', _, hg1, hg5, hg6, hg2, hg3, hg4, hg10_13, hgStk, hgHyp, hgStp⟩ :=
    hdr_set3_mulSlices_slots (hdr := hdr) (v1 := ttop + k) (v2 := ttop) (v3 := k) hh2L
      (fun u h0 _ _ _ h14 h15 => (hh2Oth u h14 h15).trans (hh1Oth u h0 h14))
  have hg0 : (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k).getD 0 0#64 = hdr1.getD 0 0#64 :=
    hg0'.trans (hh2Oth 0 (by decide) (by decide))
  have httk : (ttop + k).toNat = ttop.toNat + k.toNat := bv64_add_toNat ttop k (by omega)
  have htm2p : tm2.take ttop.toNat = tmon.take ttop.toNat := htm2Pref.trans htm1Pref
  have htc2p : tc2.take ttop.toNat = tcoef.take ttop.toNat := htc2Pref.trans htc1Pref
  have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
    rw [list_getD_prefix 0#64 hp1Pref (by exact hwf.1) (by omega) (by omega)]; exact hwf.2.2.1
  have hwf' : Bv64StateWf unit (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k) pool1 tm2 tc2 := by
    refine ⟨by rw [hg0]; have := hwf.1; omega, by rw [hg0]; exact hmU, hp1_0,
      by rw [hg1, httk]; omega, by rw [hg2]; exact hwf.2.2.2.2.1,
      by rw [hg3]; exact hwf.2.2.2.2.2.1, by rw [hg4]; exact hwf.2.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hg0]; rw [hg1, httk] at hu
      by_cases hlt : u < ttop.toNat
      · rw [list_getD_prefix 0#64 htm2Pref hlt (by omega) (by omega)]
        exact hmV1 u (by omega)
      · have hsub : u - ttop.toNat < k.toNat := by omega
        have heq : ttop.toNat + (u - ttop.toNat) = u := by omega
        rw [← heq]; exact hmV2 (u - ttop.toNat) hsub
    · intro s hs
      rw [hg2] at hs
      have hspLe := hwf.2.2.2.2.1
      obtain ⟨hs1, hs2, hs3⟩ := hgStk s (by omega)
      rw [hs1, hs2, hs3, hg1, httk]
      have hss := hwf.2.2.2.2.2.2.2.2.1 s hs
      exact ⟨by rw [← httEq] at hss; omega, hss.2⟩
    · intro h hh
      rw [hg3] at hh; obtain ⟨h1, h2⟩ := hgHyp h
      rw [h1, h2, hg1, httk]
      have hhh := hwf.2.2.2.2.2.2.2.2.2.1 h hh; rw [← httEq] at hhh; omega
    · intro t ht
      rw [hg4] at ht; obtain ⟨t1, t2⟩ := hgStp t
      rw [t1, t2, hg1, httk]
      have htt := hwf.2.2.2.2.2.2.2.2.2.2 t ht; rw [← httEq] at htt; omega
  have hext : Bv64Extends hdr pool tmon tcoef (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k)
      pool1 tm2 tc2 :=
    ⟨by rw [hg0]; exact hmLe, by rw [hg1, httk, ← httEq]; omega, hp1Pref,
      by rw [← httEq]; exact htm2p, by rw [← httEq]; exact htc2p,
      hg3, by rw [hg4]; exact Nat.le_refl _, fun h _ => hgHyp h, fun t _ => hgStp t⟩
  have hideal' : Bv64IdealSound (((hdr2.set 1 (ttop + k)).set 5 ttop).set 6 k) pool1 tm2 tc2 := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 :=
      fun h hh => by
        rw [← bv64Extends_hypDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' hh ctx]
        exact hhyps h (by rw [hg3]; exact hh)
    have hbase := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hg2] at hs
      have hspLe := hwf.2.2.2.2.1
      obtain ⟨hs1, hs2, hs3⟩ := hgStk s (by omega)
      rw [hs3] at hid
      rw [bv64Extends_stkDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' hs hs1 hs2 ctx]
      exact hbase.1 s hs hid
    · rw [hg4] at ht
      rw [bv64Extends_stepDen hwf hpL hp1L htmL htm2L htcL htc2L hext hwf' ht ctx]
      exact hbase.2 t ht
  refine ⟨hwf', hideal', hext, hg2, hg4,
    fun s hs => hgStk s (Nat.lt_of_lt_of_le hs hwf.2.2.2.2.1), hg10_13,
    by rw [hg5, hg6, hg1, httk]; exact Nat.le_refl _, fun ctx => ?_⟩
  rw [hg5, hg6, hcombDen ctx, hden1 ctx]

private theorem bv64_mul_slices_step_den {unit : Nat}
    {hdr pool tmon tcoef hdr1 pool1 tm1 tc1 hdr2 pool2 tm2 tc2 : List (BitVec 64)}
    {abase alen bbase blen ttop i : BitVec 64}
    (hp1L : pool1.length = 2 * unit) (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (htm1L : tm1.length = unit) (htc1L : tc1.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64)
    (habnd : abase.toNat + alen.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hbbnd : bbase.toNat + blen.toNat ≤ (hdr.getD 1 0#64).toNat)
    (hilt : i.toNat < alen.toNat)
    (hh1_1 : hdr1.getD 1 0#64 = ttop)
    (hmLe : (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat)
    (hmU : (hdr1.getD 0 0#64).toNat ≤ 2 * unit)
    (hp1Pref : pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat)
    (htm1Pref : tm1.take ttop.toNat = tmon.take ttop.toNat)
    (htc1Pref : tc1.take ttop.toNat = tcoef.take ttop.toNat)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (hden1 : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool1 (polySlice tm1 tc1 ttop.toNat (hdr1.getD 14 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat i.toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat))
    (hrowDen : ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool2 (polySlice tm2 tc2 (hdr1.getD 1 0#64).toNat (hdr2.getD 14 0#64).toNat) =
        polyDenA ctx pool1 (polySlice tm1 tc1 (hdr1.getD 1 0#64).toNat (hdr1.getD 14 0#64).toNat) +
          (tcoef.getD (abase.toNat + i.toNat) 0#64 *
            monWordsDen ctx (monSlice pool1 (tmon.getD (abase.toNat + i.toNat) 0#64).toNat)) *
            polyDenA ctx pool1 (polySlice tm1 tc1 bbase.toNat blen.toNat)) :
    ∀ ctx : Context (BitVec 64),
      polyDenA ctx pool2 (polySlice tm2 tc2 ttop.toNat (hdr2.getD 14 0#64).toNat) =
        polyDenA ctx pool (polySlice tmon tcoef abase.toNat (i + 1).toNat) *
          polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
  intro ctx
  have hi1 : (i + 1).toNat = i.toNat + 1 := bv64_add1_toNat i (by have := hwf.2.2.2.1; omega)
  have hrd := hrowDen ctx
  rw [hh1_1, hden1 ctx] at hrd
  have hmaS := (monValid_prefix hp1Pref hmLe (by omega)
    (hwf.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat) (by omega))).2
  have hbbDen : polyDenA ctx pool1 (polySlice tm1 tc1 bbase.toNat blen.toNat) =
      polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat) := by
    rw [polySlice_prefix htm1Pref htc1Pref (by rw [httEq]; exact hbbnd)
      (by have := hwf.2.2.2.1; rw [httEq]; omega) (by have := hwf.2.2.2.1; rw [httEq]; omega)
      (by have := hwf.2.2.2.1; rw [httEq]; omega) (by have := hwf.2.2.2.1; rw [httEq]; omega)]
    have htv : TermsMonValid pool (hdr.getD 0 0#64).toNat
        (polySlice tmon tcoef bbase.toNat blen.toNat) := by
      intro t ht
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨u, hu, rfl⟩
      have hlen := polySlice_length tmon tcoef bbase.toNat blen.toNat
        (by have := hwf.2.2.2.1; omega) (by have := hwf.2.2.2.1; omega)
      rw [polySlice_getElem _ _ _ _ u (by omega)
        (by have := hwf.2.2.2.1; omega) (by have := hwf.2.2.2.1; omega),
        bv64_getElem_getD0 tmon (by have := hwf.2.2.2.1; omega) rfl]
      exact hwf.2.2.2.2.2.2.2.1 (bbase.toNat + u) (by omega)
    exact (polyDenA_prefix ctx hp1Pref hmLe (by omega) htv).2
  rw [hrd, hmaS, hbbDen, hi1,
    polySlice_succ _ _ _ _ (by have := hwf.2.2.2.1; omega) (by have := hwf.2.2.2.1; omega),
    polyDenA_append, Semiring.right_distrib]
  congr 1
  simp only [polyDenA, BitVec.add_zero]
  rw [bv64_getElem_getD0 tmon (by have := hwf.2.2.2.1; omega) rfl,
    bv64_getElem_getD0 tcoef (by have := hwf.2.2.2.1; omega) rfl]

/-- `crp_bv64_mul_slices` satisfies `bv64MulSlicesSpec`. -/
public theorem crp_bv64_mul_slices_wp (Γ : Env)
    (hRow : Γ.Has "crp_bv64_mul_row" bv64MulRowSpec)
    (hComb : Γ.Has "crp_bv64_combine" bv64CombineSpec) :
    ∀ xs m Q X, bv64MulSlicesSpec xs m Q X → Func.wp Γ crp_bv64_mul_slices_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (abase : BitVec 64), (alen : BitVec 64),
    (bbase : BitVec 64), (blen : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, habnd, hbbnd, hQ⟩
  obtain ⟨hhL, hmwf0, Rhdr, hsepH, hreH⟩ :=
    bv64RpnKit.splitHdr (st := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩) hm
  have ⟨hpL, htmL, htcL, _, _, _, _, _, hu58⟩ := hmwf0
  clear hm
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have httEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have huLt64 : unit.toNat < 2 ^ 64 := by omega
  unfold Func.wp crp_bv64_mul_slices_body; dsimp only [op1, op2]
  refine kit_wp_mul_add (wp_load_array64 (i := 1) (kit_addr_mul8_imm work 1) hh1 hsepH ?_)
  refine wp_join_group (ts := [])
    (fun () ml => ml = mem ∧ (alen = 0#64 ∨ blen = 0#64))
    (fun _ () ml ⟨hml, h0⟩ => ?_) (fun J0 hJ0 => ?_)
  · subst hml; dsimp only [Blocks.get_here]
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 5) (hhL ▸ by decide)
      hsepH fun m1 hm1 => ?_)
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 6)
      (mul_set_lt (hhL ▸ by decide)) hm1 fun m2 hm2 => ?_)
    rw [wp_ret]; dsimp only [Arg.val] at hm2
    have hpk2' : (hdr.set 5 (hdr[1]'hh1)).set 6 0 = (hdr.set 5 (hdr.getD 1 0#64)).set 6 0#64 := by
      rw [httEq]; rfl
    have hwm2 := hreH _ m2 (mul_len_set (mul_len_set hhL)) hm2
    have hp := bv64RpnKit.mul_slices_zero_post
      (st := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩)
      (abase := abase) (bbase := bbase) hhL hmwf0 hwf
      ((bv64RpnKit_ideal_iff _ _).mpr hideal) h0 hpk2'
    exact hQ 1#64 _ pool tmon tcoef tmpMon tmpCoef ix ix2 m2 hwm2 fun _ =>
      ⟨hp.1, (bv64RpnKit_ideal_iff _ _).mp hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
       hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
       fun ctx => hp.2.2.2.2.2.2.2.2 ⟨⟩ ctx⟩
  · refine kit_wp_jnz_eq
      (fun ha0 => by rw [wp_jump]; exact hJ0 () mem ⟨rfl, Or.inl ha0⟩) fun _ => ?_
    refine kit_wp_jnz_eq
      (fun hb0 => by rw [wp_jump]; exact hJ0 () mem ⟨rfl, Or.inr hb0⟩) fun _ => ?_
    clear hJ0
    refine kit_wp_mul_add (kit_wp_step_mul_i64 (kit_wp_mul_add (kit_wp_mul_add ?_)))
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 14) (hhL ▸ by decide)
      hsepH fun m0 hm0 => ?_)
    dsimp only [Arg.val] at hm0
    have hwm0 := hreH _ m0 (mul_len_set hhL) hm0
    clear hsepH hreH hm0
    refine wp_loop_inv (ts := [i64])
      (fun (i, ()) ml =>
        ∃ (hdr1 pool1 tm1 tc1 : List (BitVec 64)),
          (Bv64WorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpMon tmpCoef ix ix2 ⋆ R) ml ∧
          i.toNat ≤ alen.toNat ∧
          (∀ u, u ≠ 0 → u ≠ 14 → hdr1.getD u 0#64 = hdr.getD u 0#64) ∧
          (hdr.getD 0 0#64).toNat ≤ (hdr1.getD 0 0#64).toNat ∧
          (hdr1.getD 0 0#64).toNat ≤ 2 * unit.toNat ∧
          pool1.take (hdr.getD 0 0#64).toNat = pool.take (hdr.getD 0 0#64).toNat ∧
          (hdr.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat ≤ unit.toNat ∧
          tm1.take (hdr.getD 1 0#64).toNat = tmon.take (hdr.getD 1 0#64).toNat ∧
          tc1.take (hdr.getD 1 0#64).toNat = tcoef.take (hdr.getD 1 0#64).toNat ∧
          (∀ k < (hdr.getD 1 0#64).toNat + (hdr1.getD 14 0#64).toNat,
            MonValid pool1 (hdr1.getD 0 0#64).toNat (tm1.getD k 0#64).toNat) ∧
          (∀ ctx : Context (BitVec 64),
            polyDenA ctx pool1
                (polySlice tm1 tc1 (hdr.getD 1 0#64).toNat (hdr1.getD 14 0#64).toNat) =
              polyDenA ctx pool (polySlice tmon tcoef abase.toNat i.toNat) *
                polyDenA ctx pool (polySlice tmon tcoef bbase.toNat blen.toNat)))
      (fun (i, ()) _ => alen.toNat - i.toNat)
      (fun J hJ => ?_) (fun J ((i : BitVec 64), ()) ml hinv ih => ?_)
    · rw [wp_jump]; dsimp only [vals, Arg.val]
      have hg0 : (hdr.set 14 0).getD 0 0#64 = hdr.getD 0 0#64 :=
        bv64_getD_set_ne _ 14 0 _ (by decide)
      have hg14 : (hdr.set 14 0).getD 14 0#64 = 0#64 :=
        bv64_getD_set_self _ 14 _ (hhL ▸ by decide)
      refine hJ _ m0 ⟨_, pool, tmon, tcoef, hwm0, Nat.zero_le _,
        fun u _ h14 => bv64_getD_set_ne _ 14 u _ h14.symm,
        by rw [hg0]; exact Nat.le_refl _, by rw [hg0]; exact hwf.2.1, rfl,
        by rw [hg14]; simpa using hwf.2.2.2.1, rfl, rfl,
        fun k hk => by rw [hg0]; rw [hg14] at hk; exact hwf.2.2.2.2.2.2.2.1 k (by simpa using hk),
        fun ctx => by rw [hg14]; simp [polySlice_zero, polyDenA]⟩
    · rcases hinv with ⟨hdr1, pool1, tm1, tc1, hwm1, hile, hh1Oth, hmLe, hmU, hp1Pref,
        hfit, htm1Pref, htc1Pref, hmV1, hden1⟩
      clear hwm0
      dsimp only [Blocks.get_here]
      refine kit_wp_jnz_ult (fun hilt => ?_) fun hige => ?_
      · -- `i < alen`
        dsimp only [Arg.val] at hilt
        obtain ⟨_, hp1L, htm1L, htc1L, _, _, Rrest, hsep1, _⟩ := bv64WorkMem_split4 hwm1
        have haiLt : abase.toNat + i.toNat < (hdr.getD 1 0#64).toNat :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hilt _) habnd
        have haiU : abase.toNat + i.toNat < unit.toNat :=
          Nat.lt_of_lt_of_le haiLt hwf.2.2.2.1
        have hai64 : abase.toNat + i.toNat < 2 ^ 64 := Nat.lt_trans haiU huLt64
        have hsrcLtM : abase.toNat + i.toNat < tm1.length := htm1L ▸ haiU
        have hsrcLtC : abase.toNat + i.toNat < tc1.length := htc1L ▸ haiU
        refine kit_wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (bv64PtrTmon work unit) abase i hai64) hsrcLtM (sep4_3 hsep1) ?_)
        refine kit_wp_add_mul_add (wp_load_array64
          (addr_add_mul8 (bv64PtrTcoef work unit) abase i hai64) hsrcLtC (sep4_4 hsep1) ?_)
        clear hsep1
        have hsrcM : tm1[abase.toNat + i.toNat]'hsrcLtM =
            tmon.getD (abase.toNat + i.toNat) 0#64 :=
          getElem_of_take_eq htm1Pref rfl haiLt hsrcLtM (htmL ▸ haiU)
        have hsrcC : tc1[abase.toNat + i.toNat]'hsrcLtC =
            tcoef.getD (abase.toNat + i.toNat) 0#64 :=
          getElem_of_take_eq htc1Pref rfl haiLt hsrcLtC (htcL ▸ haiU)
        have hp1_0 : pool1.getD 0 0#64 = 0#64 := by
          rw [list_getD_prefix 0#64 hp1Pref hwf.1 (hpL ▸ hwf.2.1)
            (hp1L ▸ Nat.le_trans hmLe hmU)]
          exact hwf.2.2.1
        have hh1_1 : hdr1.getD 1 0#64 = hdr.getD 1 0#64 :=
          hh1Oth 1 (by decide) (by decide)
        have hmaV1 : MonValid pool1 (hdr1.getD 0 0#64).toNat
            (tm1[abase.toNat + i.toNat]'hsrcLtM).toNat := by
          rw [hsrcM]
          exact (monValid_prefix hp1Pref hmLe (hp1L ▸ hmU)
            (hwf.2.2.2.2.2.2.2.1 (abase.toNat + i.toNat) haiLt)).1
        refine kit_call_step hRow
          (work, unit, tm1[abase.toNat + i.toNat]'hsrcLtM,
           tc1[abase.toNat + i.toNat]'hsrcLtC, bbase, blen, ())
          ⟨hdr1, pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2, R, hwm1,
           Nat.le_trans hwf.1 hmLe, hmU, hp1_0, by rw [hh1_1]; exact hfit,
           by rw [hh1_1]; exact hbbnd, hmaV1, by rw [hh1_1]; exact hmV1,
           fun r hdr2 pool2 tm2 tc2 m2 hm2 hrowPost => ?_⟩
        dsimp only
        refine kit_wp_jnz_eq
          (fun _ => by
            rw [wp_ret]
            exact hQ 0#64 hdr2 pool2 tm2 tc2 tmpMon tmpCoef ix ix2 m2 hm2 (fun h => absurd rfl h))
          fun hrnz => ?_
        dsimp only [Arg.val] at hrnz
        obtain ⟨hh2Oth, hm2Le, hm2U, hp2Pref, _, hfit2, htm2Pref, htc2Pref,
          hmV2, hrowDen⟩ := hrowPost hrnz
        rw [hh1_1] at hfit2 htm2Pref htc2Pref hmV2
        refine kit_wp_step_add_i64 ?_; rw [wp_jump]; dsimp only [vals, Arg.val]
        have hi1 : (i + 1).toNat = i.toNat + 1 :=
          bv64_add1_toNat i (Nat.lt_of_le_of_lt
            (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) haiU)) huLt64)
        refine ih (i + 1, ()) m2 (bv64_dec_measure hilt)
          ⟨hdr2, pool2, tm2, tc2, hm2, by rw [hi1]; exact hilt,
           fun u hu0 hu14 => (hh2Oth u hu0 hu14).trans (hh1Oth u hu0 hu14),
           Nat.le_trans hmLe hm2Le, hm2U, take_prefix_trans hmLe hp1Pref hp2Pref,
           hfit2,
           take_prefix_trans (Nat.le_add_right _ _) htm1Pref htm2Pref,
           take_prefix_trans (Nat.le_add_right _ _) htc1Pref htc2Pref,
           hmV2, ?_⟩
        exact bv64_mul_slices_step_den hp1L htmL htcL htm1L htc1L hwf rfl habnd hbbnd hilt
          hh1_1 hmLe hmU hp1Pref htm1Pref htc1Pref hu58 hden1
          (fun ctx => by have h := hrowDen ctx; rwa [hsrcM, hsrcC] at h)
      · -- `i == alen`
        dsimp only [Arg.val] at hige
        have hieq : i.toNat = alen.toNat := Nat.le_antisymm hile hige
        rw [hieq] at hden1
        obtain ⟨hh1L, mwf1, Rh1, hsepH1, _⟩ :=
          bv64RpnKit.splitHdr (st := ⟨pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2⟩) hwm1
        obtain ⟨hp1L, htm1L, htc1L, _, _, _, _, _, _⟩ := mwf1
        have hh14 : 14 < hdr1.length := hh1L ▸ by decide
        have hcntEq : hdr1[14]'hh14 = hdr1.getD 14 0#64 := bv64_getElem_getD0 hdr1 hh14 rfl
        refine kit_wp_mul_add (wp_load_array64 (i := 14) (kit_addr_mul8_imm work 14) hh14 hsepH1 ?_)
        clear hsepH1
        refine kit_call_step hComb (work, unit, hdr[1]'hh1, hdr1[14]'hh14, ())
          ⟨hdr1, pool1, tm1, tc1, tmpMon, tmpCoef, ix, ix2, (hdr1.getD 0 0#64).toNat, R, hwm1,
           hp1L ▸ hmU, by rw [httEq, hcntEq]; exact hfit,
           fun j hj => by
             rw [httEq]; rw [hcntEq] at hj
             exact hmV1 ((hdr.getD 1 0#64).toNat + j) (Nat.add_lt_add_left hj _),
           fun k hdr2 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 m3 hm3 hh2Oth hkLe
             htm2Pref htc2Pref hmV2 hcombDen => ?_⟩
        dsimp only
        obtain ⟨hh2L, mwf2, Rh2, hsepH2, hreH2⟩ :=
          bv64RpnKit.splitHdr (st := ⟨pool1, tm2, tc2, tmpMon2, tmpCoef2, ix2_1, ix2_2⟩) hm3
        obtain ⟨_, htm2L, htc2L, _, _, _, _, _, _⟩ := mwf2
        clear hm3 hwm1
        refine kit_wp_mul_add (kit_wp_step_add_i64
          (wp_store_array64 (kit_addr_mul8_imm work 1) (hh2L ▸ by decide) hsepH2
            fun m4 hm4 => ?_))
        refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 5)
          (mul_set_lt (hh2L ▸ by decide)) hm4 fun m5 hm5 => ?_)
        refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 6)
          (mul_set_lt (mul_set_lt (hh2L ▸ by decide))) hm5 fun mF hmF => ?_)
        rw [wp_ret]; dsimp only [Arg.val] at hmF
        have hwmF := hreH2 _ mF (mul_len_set (mul_len_set (mul_len_set hh2L))) hmF
        exact hQ 1#64 _ pool1 tm2 tc2 tmpMon2 tmpCoef2 ix2_1 ix2_2 mF hwmF fun _ =>
          bv64_mul_slices_post hhL hpL hp1L htmL htcL htm1L htc1L htm2L htc2L hwf hideal
            httEq hmLe hmU hp1Pref (by rw [httEq, hcntEq]; exact hfit) hkLe hh1Oth hh2Oth hh2L
            (httEq.symm ▸ htm1Pref) (httEq.symm ▸ htc1Pref) htm2Pref htc2Pref
            (by rw [httEq, hcntEq]; exact hmV1) hmV2
            (by rw [httEq, hcntEq]; exact hden1) hcombDen rfl hu58

/-! ## 3. `crp_bv64_pow_step_wp` & `crp_bv64_op_pow_wp` -/

/-- `crp_bv64_pow_step` satisfies `bv64PowStepSpec`. -/
public theorem crp_bv64_pow_step_wp (Γ : Env)
    (hMul : Γ.Has "crp_bv64_mul_slices" bv64MulSlicesSpec) :
    ∀ xs m Q X, bv64PowStepSpec xs m Q X → Func.wp Γ crp_bv64_pow_step_body xs m Q X := by
  rintro ⟨work, unit, e, ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hePos, hrBnd, hcBnd, hQ⟩
  refine bv64RpnKit.pow_step_wp Γ (bv64_has_mulSlices hMul) (work, unit, e, ()) mem Q X
    ⟨hdr, ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩, R, hm, hwf,
      (bv64RpnKit_ideal_iff _ _).mpr hideal, hePos, hrBnd, hcBnd,
      fun r hdr' st' m' hm' hpost => hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef
        st'.ix st'.ix2 m' hm' fun hr => ?_⟩
  obtain ⟨hwf', hideal', hext', h2, h4, hstk, hr', hc', hden⟩ := hpost hr
  exact ⟨hwf', (bv64RpnKit_ideal_iff _ _).mp hideal', hext', h2, h4, hstk, hr', hc',
    fun ctx => hden ⟨⟩ ctx⟩

private theorem bv64_op_pow_init_one {unit : Nat}
    {hdr pool tmon tcoef tm1 tc1 hdr1 : List (BitVec 64)} {ttop : BitVec 64}
    (hhL : hdr.length = 2048) (hpL : pool.length = 2 * unit)
    (htmL : tmon.length = unit) (htcL : tcoef.length = unit)
    (hwf : Bv64StateWf unit hdr pool tmon tcoef) (hideal : Bv64IdealSound hdr pool tmon tcoef)
    (httEq : ttop = hdr.getD 1 0#64) (httLt : ttop.toNat < unit)
    (hu58 : 2048 + 8 * unit < 2 ^ 58)
    (htm1 : tm1 = tmon.set ttop.toNat 0#64) (htc1 : tc1 = tcoef.set ttop.toNat 1#64)
    (hhdr1 : hdr1 = hdr.set 1 (ttop + 1#64)) :
    Bv64StateWf unit hdr1 pool tm1 tc1 ∧
    Bv64IdealSound hdr1 pool tm1 tc1 ∧
    Bv64Extends hdr pool tmon tcoef hdr1 pool tm1 tc1 ∧
    ttop.toNat + 1 ≤ (hdr1.getD 1 0#64).toNat ∧
    (∀ ctx : Context (BitVec 64), polyDenA ctx pool (polySlice tm1 tc1 ttop.toNat 1) = 1#64) := by
  have htm1L : tm1.length = unit := by rw [htm1]; simp [htmL]
  have htc1L : tc1.length = unit := by rw [htc1]; simp [htcL]
  have htt1 : (ttop + 1#64).toNat = ttop.toNat + 1 := bv64_add1_toNat ttop (by omega)
  have hg1 : hdr1.getD 1 0#64 = ttop + 1#64 := by rw [hhdr1, bv64_getD_set_self _ _ _ (by omega)]
  have hgOth : ∀ u, u ≠ 1 → hdr1.getD u 0#64 = hdr.getD u 0#64 := fun u h1 => by
    rw [hhdr1, bv64_getD_set_ne _ _ _ _ (by omega)]
  have hwf1 : Bv64StateWf unit hdr1 pool tm1 tc1 := by
    refine ⟨by rw [hgOth 0 (by omega)]; exact hwf.1,
      by rw [hgOth 0 (by omega)]; exact hwf.2.1, hwf.2.2.1,
      by rw [hg1, htt1]; omega,
      by rw [hgOth 2 (by omega)]; exact hwf.2.2.2.2.1,
      by rw [hgOth 3 (by omega)]; exact hwf.2.2.2.2.2.1,
      by rw [hgOth 4 (by omega)]; exact hwf.2.2.2.2.2.2.1,
      fun k hk => by
        rw [hgOth 0 (by omega)]; rw [hg1, htt1] at hk; rw [htm1]
        by_cases hlt : k < ttop.toNat
        · rw [bv64_getD_set_ne _ _ _ _ (by omega)]
          exact hwf.2.2.2.2.2.2.2.1 k (by rw [← httEq]; exact hlt)
        · have hke : k = ttop.toNat := by omega
          subst hke; rw [bv64_getD_set_self _ _ _ (by omega)]
          have hm1 : 1 ≤ (hdr.getD 0 0#64).toNat := hwf.1
          have hp0' : (pool.getD 0 0#64).toNat = 0 := by rw [hwf.2.2.1]; rfl
          refine ⟨by change 0 < _; omega, by rw [hpL]; exact hwf.2.1, ?_⟩
          change 0 + 1 + (pool.getD 0 0#64).toNat ≤ _; omega,
      fun s hs => by
        rw [hgOth 2 (by omega)] at hs
        rw [hgOth (64 + s) (by omega), hgOth (128 + s) (by omega), hgOth (192 + s) (by omega),
          hg1, htt1]
        have hss := hwf.2.2.2.2.2.2.2.2.1 s hs
        exact ⟨by rw [← httEq] at hss; omega, hss.2⟩,
      fun h hh => by
        rw [hgOth 3 (by omega)] at hh
        rw [hgOth (256 + h) (by omega), hgOth (512 + h) (by omega), hg1, htt1]
        have hhh := hwf.2.2.2.2.2.2.2.2.2.1 h hh; rw [← httEq] at hhh; omega,
      fun t ht => by
        rw [hgOth 4 (by omega)] at ht
        rw [hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega), hg1, htt1]
        have htt := hwf.2.2.2.2.2.2.2.2.2.2 t ht; rw [← httEq] at htt; omega⟩
  have hext1 : Bv64Extends hdr pool tmon tcoef hdr1 pool tm1 tc1 :=
    ⟨by rw [hgOth 0 (by omega)]; exact Nat.le_refl _, by rw [hg1, htt1, ← httEq]; omega, rfl,
      by rw [← httEq, htm1, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)],
      by rw [← httEq, htc1, bv64_take_set_ge _ _ _ _ (Nat.le_refl _)],
      by rw [hgOth 3 (by omega)],
      by rw [hgOth 4 (by omega)]; exact Nat.le_refl _,
      fun h _ => ⟨hgOth (256 + h) (by omega), hgOth (512 + h) (by omega)⟩,
      fun t _ => ⟨hgOth (768 + t) (by omega), hgOth (1280 + t) (by omega)⟩⟩
  have hideal1 : Bv64IdealSound hdr1 pool tm1 tc1 := by
    intro ctx hhyps
    have hhyps0 : ∀ h < (hdr.getD 3 0#64).toNat, bv64HypDen ctx hdr pool tmon tcoef h = 0#64 := by
      intro h hh
      rw [← bv64Extends_hypDen hwf hpL hpL htmL htm1L htcL htc1L hext1 hwf1 hh ctx]
      exact hhyps h (by rw [hgOth 3 (by omega)]; exact hh)
    have hb := hideal ctx hhyps0
    refine ⟨fun s hs hid => ?_, fun t ht => ?_⟩
    · rw [hgOth 2 (by omega)] at hs; rw [hgOth (192 + s) (by omega)] at hid
      rw [bv64Extends_stkDen hwf hpL hpL htmL htm1L htcL htc1L hext1 hwf1 hs
        (hgOth (64 + s) (by omega)) (hgOth (128 + s) (by omega)) ctx]
      exact hb.1 s hs hid
    · rw [hgOth 4 (by omega)] at ht
      rw [bv64Extends_stepDen hwf hpL hpL htmL htm1L htcL htc1L hext1 hwf1 ht ctx]
      exact hb.2 t ht
  refine ⟨hwf1, hideal1, hext1, by rw [hg1, htt1]; exact Nat.le_refl _, fun ctx => ?_⟩
  rw [show (1 : Nat) = 0 + 1 from rfl, polySlice_succ _ _ _ _ (by omega) (by omega),
    polySlice_zero, List.nil_append]
  have h1 : tm1[ttop.toNat + 0]'(by omega) = 0#64 := by
    rw [bv64_getElem_getD0 tm1 (by omega) (Nat.add_zero _), htm1,
      bv64_getD_set_self _ _ _ (by omega)]
  have h2 : tc1[ttop.toNat + 0]'(by omega) = 1#64 := by
    rw [bv64_getElem_getD0 tc1 (by omega) (Nat.add_zero _), htc1,
      bv64_getD_set_self _ _ _ (by omega)]
  rw [h1, h2]
  exact polyDenA_const ctx pool 1#64 hwf.2.2.1

/-- `crp_bv64_op_pow` satisfies `bv64OpPowSpec`. -/
public theorem crp_bv64_op_pow_wp (Γ : Env)
    (hStep : Γ.Has "crp_bv64_pow_step" bv64PowStepSpec) :
    ∀ xs m Q X, bv64OpPowSpec xs m Q X → Func.wp Γ crp_bv64_op_pow_body xs m Q X := by
  rintro ⟨(work : BitVec 64), (unit : BitVec 64), (exp : BitVec 64), ⟨⟩⟩ mem Q X
    ⟨hdr, pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2, R, hm, hwf, hideal, hQ⟩
  have hfail : Q (0#64, ()) mem :=
    hQ 0#64 hdr pool tmon tcoef tmpMon tmpCoef ix ix2 mem hm (fun h => absurd rfl h)
  have hm0 : Bv64RpnMemWf unit.toNat ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩ :=
    (bv64RpnKit.splitHdr (st := ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩) hm).2.1
  obtain ⟨hhL, hpL, htmL, htcL, _, hu58, Rrest, hsep, hre⟩ := bv64WorkMem_split4 hm
  clear hm
  have hh1 : 1 < hdr.length := hhL ▸ by decide
  have hh2 : 2 < hdr.length := hhL ▸ by decide
  have hspEq : hdr[2]'hh2 = hdr.getD 2 0#64 := bv64_getElem_getD0 hdr hh2 rfl
  have httEq : hdr[1]'hh1 = hdr.getD 1 0#64 := bv64_getElem_getD0 hdr hh1 rfl
  have hspLe : (hdr[2]'hh2).toNat ≤ 64 := hspEq.symm ▸ hwf.2.2.2.2.1
  unfold Func.wp crp_bv64_op_pow_body; dsimp only [op1, op2]
  refine kit_wp_mul_add (wp_load_array64 (i := 2) (kit_addr_mul8_imm work 2) hh2 (sep4_1 hsep) ?_)
  refine kit_wp_jnz_ult (fun _ => by rw [wp_ret]; exact hfail) fun hsp1' => ?_
  dsimp only [Arg.val] at hsp1'
  have hsp1 : 1 ≤ (hdr.getD 2 0#64).toNat := hspEq ▸ hsp1'
  have hhB : 64 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  have hhLv : 128 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  have hhI : 192 + ((hdr[2]'hh2).toNat - 1) < hdr.length := by rw [hhL]; omega
  refine kit_wp_add_sub_mul_add (wp_load_array64
    (kit_addr_slot_sub work 64 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
    hhB (sep4_1 hsep) ?_)
  refine kit_wp_add_sub_mul_add (wp_load_array64
    (kit_addr_slot_sub work 128 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
    hhLv (sep4_1 hsep) ?_)
  refine kit_wp_add_sub_mul_add (wp_load_array64
    (kit_addr_slot_sub work 192 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
    hhI (sep4_1 hsep) ?_)
  refine kit_wp_mul_add (wp_load_array64 (i := 1) (kit_addr_mul8_imm work 1) hh1 (sep4_1 hsep) ?_)
  refine kit_wp_jnz_uge (fun _ => by rw [wp_ret]; exact hfail) fun httLt' => ?_
  dsimp only [Arg.val] at httLt'
  have httLt : (hdr.getD 1 0#64).toNat < unit.toNat := httEq ▸ httLt'
  refine kit_wp_mul_add (kit_wp_step_mul_i64 (kit_wp_mul_add (kit_wp_mul_add ?_)))
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_var (bv64PtrTmon work unit) _)
    (htmL ▸ httLt') (sep4_3 hsep) fun m1 hm1 => ?_)
  refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_var (bv64PtrTcoef work unit) _)
    (htcL ▸ httLt') (sep4_4 (sep4_3_back hm1)) fun m2 hm2 => ?_)
  refine kit_wp_mul_add (kit_wp_step_add_i64 (wp_store_array64 (kit_addr_mul8_imm work 1) hh1
    (sep4_1 (sep4_4_back hm2)) fun m3 hm3 => ?_))
  dsimp only [Arg.val] at hm3
  have hpkM : tmon.set (hdr[1]'hh1).toNat 0 = tmon.set (hdr.getD 1 0#64).toNat 0#64 := by
    rw [httEq]; rfl
  have hpkC : tcoef.set (hdr[1]'hh1).toNat 1 = tcoef.set (hdr.getD 1 0#64).toNat 1#64 := by
    rw [httEq]; rfl
  have hpkH1 : hdr.set 1 (hdr[1]'hh1 + 1) = hdr.set 1 (hdr.getD 1 0#64 + 1#64) := by
    rw [httEq]; rfl
  obtain ⟨hwf1, hideal1, hext1, h1Bnd, honeDen⟩ :=
    bv64_op_pow_init_one hhL hpL htmL htcL hwf hideal rfl httLt hu58 hpkM hpkC hpkH1
  refine kit_wp_jnz_eq (fun hcExp0 => ?_) fun hcExpNe => ?_
  · -- exp == 0
    refine kit_wp_add_sub_mul_add (wp_store_array64
      (kit_addr_slot_sub work 64 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
      (mul_set_lt hhB) hm3 fun m4 hm4 => ?_)
    refine kit_wp_add_sub_mul_add (wp_store_array64
      (kit_addr_slot_sub work 128 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
      (mul_set_lt (mul_set_lt hhLv)) hm4 fun m5 hm5 => ?_)
    refine kit_wp_add_sub_mul_add (wp_store_array64
      (kit_addr_slot_sub work 192 1 (hdr[2]'hh2) (by decide) (by decide) hsp1' hspLe)
      (mul_set_lt (mul_set_lt (mul_set_lt hhI))) hm5 fun mF hmF => ?_)
    rw [wp_ret]; dsimp only [Arg.val] at hcExp0 hmF
    have hpkH4 : ((((hdr.set 1 (hdr[1]'hh1 + 1)).set (64 + ((hdr[2]'hh2).toNat - 1))
        (hdr[1]'hh1)).set (128 + ((hdr[2]'hh2).toNat - 1)) 1).set
        (192 + ((hdr[2]'hh2).toNat - 1)) 0) =
        (((hdr.set 1 (hdr[1]'hh1 + 1)).set (64 + ((hdr.getD 2 0#64).toNat - 1))
          (hdr.getD 1 0#64)).set (128 + ((hdr.getD 2 0#64).toNat - 1)) 1#64).set
          (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 := by
      rw [hspEq, httEq]; rfl
    have hwmF := hre _ pool _ _ mF
      (mul_len_set (mul_len_set (mul_len_set (mul_len_set hhL))))
      hpL (mul_len_set htmL) (mul_len_set htcL) (sep4_1_back hmF)
    have hm1' : Bv64RpnMemWf unit.toNat ⟨pool, _, _, tmpMon, tmpCoef, ix, ix2⟩ :=
      (bv64RpnKit.splitHdr (st := ⟨pool, _, _, tmpMon, tmpCoef, ix, ix2⟩) hwmF).2.1
    have hpost := bv64RpnKit.op_pow_exp0_finish (exp := exp) hhL hm0 hm1' hwf
      ((bv64RpnKit_ideal_iff _ _).mpr hideal) hwf1
      ((bv64RpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 (by rw [hcExp0]; rfl) h1Bnd
      (fun _ ctx => honeDen ctx) hpkH1 hpkH4
    exact hQ 1#64 _ pool _ _ tmpMon tmpCoef ix ix2 mF hwmF
      fun _ => ⟨hpost.1, hpost.2.1, (bv64RpnKit_ideal_iff _ _).mp hpost.2.2.1,
        hpost.2.2.2.1, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1,
        fun ctx => hpost.2.2.2.2.2.2.2 ⟨⟩ ctx⟩
  · -- exp > 0
    have hexpPos : 0 < exp.toNat := by
      dsimp only [Arg.val] at hcExpNe
      exact Nat.pos_of_ne_zero fun hz => hcExpNe (BitVec.eq_of_toNat_eq hz)
    have hh10 : 10 < hdr.length := hhL ▸ by decide
    have hh11 : 11 < hdr.length := hhL ▸ by decide
    have hh12 : 12 < hdr.length := hhL ▸ by decide
    have hh13 : 13 < hdr.length := hhL ▸ by decide
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 10) (mul_set_lt hh10)
      hm3 fun m4 hm4 => ?_)
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 11)
      (mul_set_lt (mul_set_lt hh11)) hm4 fun m5 hm5 => ?_)
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 12)
      (mul_set_lt (mul_set_lt (mul_set_lt hh12))) hm5 fun m6 hm6 => ?_)
    refine kit_wp_mul_add (wp_store_array64 (kit_addr_mul8_imm work 13)
      (mul_set_lt (mul_set_lt (mul_set_lt (mul_set_lt hh13)))) hm6 fun mF hmF => ?_)
    dsimp only [Arg.val] at hmF
    have hwmF := hre _ pool _ _ mF
      (mul_len_set (mul_len_set (mul_len_set (mul_len_set (mul_len_set hhL)))))
      hpL (mul_len_set htmL) (mul_len_set htcL) (sep4_1_back hmF)
    have hcbEq : hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB =
        hdr.getD (64 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
      bv64_getElem_getD0 hdr hhB (by rw [hspEq])
    have hclEq : hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv =
        hdr.getD (128 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
      bv64_getElem_getD0 hdr hhLv (by rw [hspEq])
    have haidEq : hdr[192 + ((hdr[2]'hh2).toNat - 1)]'hhI =
        hdr.getD (192 + ((hdr.getD 2 0#64).toNat - 1)) 0#64 :=
      bv64_getElem_getD0 hdr hhI (by rw [hspEq])
    exact bv64RpnKit.op_pow_loop_wp "crp_bv64_pow_step" Γ (bv64_has_powStep hStep)
      work unit exp (hdr[1]'hh1) (hdr[64 + ((hdr[2]'hh2).toNat - 1)]'hhB)
      (hdr[128 + ((hdr[2]'hh2).toNat - 1)]'hhLv) (hdr[192 + ((hdr[2]'hh2).toNat - 1)]'hhI)
      (hdr[2]'hh2) hdr (hdr.set 1 (hdr[1]'hh1 + 1)) _
      ⟨pool, tmon, tcoef, tmpMon, tmpCoef, ix, ix2⟩
      ⟨pool, _, _, tmpMon, tmpCoef, ix, ix2⟩ R mF Q X
      hhL hm0 hwf ((bv64RpnKit_ideal_iff _ _).mpr hideal) hwmF
      hwf1 ((bv64RpnKit_ideal_iff _ _).mpr hideal1) hext1 hsp1 hexpPos
      hspEq httEq hcbEq hclEq haidEq (httEq.symm ▸ h1Bnd)
      (fun _ ctx => httEq.symm ▸ honeDen ctx) rfl rfl
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon st'.tmpCoef st'.ix st'.ix2
          m' hm' fun hr =>
            let hp := hpost hr
            ⟨hp.1, hp.2.1, (bv64RpnKit_ideal_iff _ _).mp hp.2.2.1, hp.2.2.2.1,
              hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
              fun ctx => hp.2.2.2.2.2.2.2 ⟨⟩ ctx⟩

end LeanQbe.T.Examples.GrindCheckers.CommRing
