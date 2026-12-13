/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntCheckLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CommRing.IntCertProofs`: Profile B Certificate Checker WP Proofs

Proves (`<= std3`, `0` sorry):
* `crp_int_check_cert_eq_wp`
* `crp_int_check_cert_unsat_wp`
-/

set_option autoImplicit false
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.CommRing

open Std Std.ExtHashMap Lean.Grind Lean.Grind.CommRing
open LeanQbe.T

open LeanQbe.T.Examples.GrindCheckers.Common
/-! ## 1. Opaque Head-Only WP Step Helpers (Zero `simp`, Zero `local macro`) -/

/-! ## 2. `crp_int_check_cert_eq_wp` -/

/-- `crp_int_check_cert_eq` satisfies `intCheckCertEqSpec`. -/
public theorem crp_int_check_cert_eq_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec)
    (hAddSub : Γ.Has "crp_int_op_addsub" intOpAddSubSpec) :
    ∀ xs m Q X, intCheckCertEqSpec xs m Q X → Func.wp Γ crp_int_check_cert_eq_body xs m Q X := by
  rintro ⟨cert, cwords, work, unit, ⟨⟩⟩ mem Q X hspec
  rcases hspec with ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    cs, R, hs⟩
  rcases hs with ⟨hm, hcsL, hcs58, hsp0, hwf0, hideal0, hQ⟩
  refine func_wp_of_renameCalls bv64ToIntSym Γ crp_bv64_check_cert_eq_body
    crp_int_check_cert_eq_body (cert, cwords, work, unit, ()) mem Q X rfl ?_
  exact intRpnKit.check_cert_eq_wp (fun s => Γ (bv64ToIntSym s)) (int_has_evalRpn hRpn)
    (int_has_opAddSub hAddSub) (cert, cwords, work, unit, ()) mem Q X
    ⟨hdr0, ⟨pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0⟩, cs, R,
      hm, hcsL, hcs58, hsp0, hwf0, (intRpnKit_ideal_iff _ _).mpr hideal0,
      fun r hdr' st' m' hm' hpost =>
        hQ r hdr' st'.pool st'.tmon st'.tcoef st'.tmpMon
          st'.tmpCoef st'.ix st'.ix2 st'.bnPool st'.bnA st'.bnB st'.bnOut m' hm'
          fun hr {α : Type} [inst : CommRing α] ctx hhyps => hpost hr ⟨α, inst⟩ ctx hhyps⟩

/-! ## 3. `crp_int_check_cert_unsat_wp` -/

/-- `crp_int_check_cert_unsat` satisfies `intCheckCertUnsatSpec`. -/
public theorem crp_int_check_cert_unsat_wp (Γ : Env)
    (hRpn : Γ.Has "crp_int_eval_rpn" intEvalRpnSpec) :
    ∀ xs m Q X, intCheckCertUnsatSpec xs m Q X →
      Func.wp Γ crp_int_check_cert_unsat_body xs m Q X := by
  rintro ⟨(cert : BitVec 64), (cwords : BitVec 64), (work : BitVec 64), (unit : BitVec 64), ⟨⟩⟩
    mem Q X hspec
  rcases hspec with ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    cs, R, hs⟩
  rcases hs with ⟨hm, hcsL, hcs58, _, hwf0, hideal0, hQ⟩
  have hmA : (IntWorkMem work unit.toNat hdr0 pool0 tm0 tc0 tmpM0 tmpC0 ix0 ix20
      bp0 bnA0 bnB0 bnO0 ⋆ (array64 cert cs ⋆ R)) mem := (by fperm hm)
  have hs0 := intWorkMem_to_sep hmA
  have hp0L : pool0.length = 3 * unit.toNat := hs0.2.1
  have htm0L : tm0.length = unit.toNat := hs0.2.2.1
  have htc0L : tc0.length = unit.toNat := hs0.2.2.2.1
  have hbp0L : bp0.length = 4 * unit.toNat := hs0.2.2.2.2.2.2.2.2.1
  clear hs0 hmA
  unfold Func.wp crp_int_check_cert_unsat_body
  dsimp only [op1, op2]
  refine call_step hRpn ⟨hdr0, pool0, tm0, tc0, tmpM0, tmpC0, ix0, ix20, bp0, bnA0, bnB0, bnO0,
    cs, R, hm, Nat.le_of_eq hcsL.symm, Nat.lt_trans hcs58 (by decide), hwf0, hideal0, ?_⟩
  intro rC hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1 hevalC
  dsimp only [vals, Tup.map, Arg.val] at hm1 hevalC ⊢
  have hfail : Q (0#64, ()) m1 :=
    hQ 0#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1
      (fun h => absurd h (by decide))
  refine wp_jnz_eq (fun _ => hfail) fun hrcNe => ?_
  obtain ⟨hwf1, hideal1, hext1, _⟩ := hevalC hrcNe
  have hm1A : (IntWorkMem work unit.toNat hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b
      bp1 bnA1 bnB1 bnO1 ⋆ (array64 cert cs ⋆ R)) m1 := (by fperm hm1)
  have hsp1_ro := intWorkMem_split_hptc_ro hm1A
  have hh1L := hsp1_ro.1; have hp1L := hsp1_ro.2.1
  have htm1L := hsp1_ro.2.2.1; have htc1L := hsp1_ro.2.2.2.1; have hbp1L := hsp1_ro.2.2.2.2.1
  rcases hsp1_ro.2.2.2.2.2.2.2 with ⟨R1, hsep1, _⟩
  clear hevalC hsp1_ro hm1A
  refine wp_mul_add (wp_load_array64 (i := 2) (addr_mul8_imm work 2) (hh1L ▸ by decide)
    (sep4_1 hsep1) ?_)
  refine wp_jnz_ne (fun _ => hfail) fun hcSp => ?_
  refine wp_mul_add (wp_load_array64 (i := 192) (addr_mul8_imm work 192) (hh1L ▸ by decide)
    (sep4_1 hsep1) ?_)
  refine wp_jnz_ne (fun _ => hfail) fun hcId => ?_
  refine wp_mul_add (wp_load_array64 (i := 128) (addr_mul8_imm work 128) (hh1L ▸ by decide)
    (sep4_1 hsep1) ?_)
  refine wp_jnz_ne (fun _ => hfail) fun hcLen => ?_
  refine wp_mul_add (wp_load_array64 (i := 64) (addr_mul8_imm work 64) (hh1L ▸ by decide)
    (sep4_1 hsep1) ?_)
  refine wp_mul_add (wp_step_mul_i64 (wp_mul_add (wp_mul_add ?_)))
  have hsp1 : hdr1.getD 2 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcSp
  have hid1 : hdr1.getD 192 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcId
  have hlen1 : hdr1.getD 128 0#64 = 1#64 := by
    rw [← bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl]; exact hcLen
  have hb0Eq : hdr1[64]'(hh1L ▸ by decide) = hdr1.getD 64 0#64 :=
    bv64_getElem_getD0 hdr1 (hh1L ▸ by decide) rfl
  have hb0Lt : (hdr1.getD 64 0#64).toNat < unit.toNat := by
    have h1 := (hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
    rw [Nat.add_zero, Nat.add_zero, hlen1] at h1
    exact Nat.lt_of_lt_of_le h1 hwf1.2.2.2.2.2.1
  have hb0LtM : (hdr1[64]'(hh1L ▸ by decide)).toNat < tm1.length := by
    rw [hb0Eq, htm1L]; exact hb0Lt
  have hb0LtC : (hdr1[64]'(hh1L ▸ by decide)).toNat < tc1.length := by
    rw [hb0Eq, htc1L]; exact hb0Lt
  refine wp_mul_add (wp_load_array64 (addr_mul8_var (intPtrTmon work unit) _)
    hb0LtM (sep4_3 hsep1) ?_)
  refine wp_mul_add (wp_load_array64 (addr_mul8_var (intPtrTcoef work unit) _)
    hb0LtC (sep4_4 hsep1) ?_)
  have hm0Eq : tm1[(hdr1[64]'(hh1L ▸ by decide)).toNat]'hb0LtM =
      tm1.getD (hdr1.getD 64 0#64).toNat 0#64 := by
    rw [bv64_getElem_getD0 tm1 hb0LtM rfl, hb0Eq]
  have hm0Lt : (tm1[(hdr1[64]'(hh1L ▸ by decide)).toNat]'hb0LtM).toNat < pool1.length := by
    rw [hm0Eq]
    have hmV := (hwf1.2.2.2.2.2.2.2.2.2.1 (hdr1.getD 64 0#64).toNat
      (by
        have h1 := (hwf1.2.2.2.2.2.2.2.2.2.2.1 0 (by rw [hsp1]; decide)).1
        rw [Nat.add_zero, Nat.add_zero, hlen1] at h1; exact h1)).1
    have h1 := hmV.2.1; have h2 := hmV.2.2; omega
  refine wp_mul_add (wp_load_array64 (addr_mul8_var (intPtrPool work) _) hm0Lt (sep4_2 hsep1) ?_)
  refine wp_jnz_ne (fun _ => hfail) fun hcP0 => ?_
  refine wp_jnz_ne (fun hcC0 => ?_) (fun _ => hfail)
  have hp0Eq : pool1.getD (tm1.getD (hdr1.getD 64 0#64).toNat 0#64).toNat 0#64 = 0#64 := by
    rw [← hm0Eq, ← bv64_getElem_getD0 pool1 hm0Lt rfl]; exact hcP0
  have hc0Ne : tc1.getD (hdr1.getD 64 0#64).toNat 0#64 ≠ 1#64 := by
    rw [← hb0Eq, ← bv64_getElem_getD0 tc1 hb0LtC rfl]; exact hcC0
  refine hQ 1#64 hdr1 pool1 tm1 tc1 tmpM1 tmpC1 ix1a ix1b bp1 bnA1 bnB1 bnO1 m1 hm1
    fun _ α _ _ ctx hhyps0 =>
      int_cert_unsat_contradiction htm1L htc1L hwf1 hideal1 hsp1 hid1 hlen1
        hp0Eq hc0Ne ctx fun h hh => ?_
  rw [hext1.2.2.2.2.2.2.2.1] at hh
  rw [intExtends_hypDen hwf0 hp0L hp1L htm0L htm1L htc0L htc1L hbp0L hbp1L
    hext1 hwf1 hh ctx]
  exact hhyps0 h hh

end LeanQbe.T.Examples.GrindCheckers.CommRing
