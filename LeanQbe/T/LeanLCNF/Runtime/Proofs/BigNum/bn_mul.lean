/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.Mul4x4
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulLoops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.MulSqr
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proofs for `bn_mul` (`Runtime.Proofs.BigNum.bn_mul`)

Dispatches `bn_mul_body` across all Phase 2 fast paths:
- `bn_mul_wp`: proves `bnMulSpec` (`na == 0 || nb == 0`, inline `4×4` `mul4x4_wp`, swap `nb < na`,
  small `mulSmall_wp`, and 4×-unrolled `mul_1_u4` + dual-carry `addmul_1_u4` `mulFast_wp`).
- `bn_mul_sqr_wp`: proves aliased squaring `bnMulSqrSpec` (`a = b ∧ na = nb`) non-vacuously
  across `na == 0`, `na == 4` (`mul4x4_wp`), `na == 1`, and fused `bn_sqr_basecase` (`mulSqr_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-- Aliased squaring specification for `bn_mul(a, na, a, na, out)` (`a = b ∧ na = nb`, single
`array64 a aXs` footprint disjoint from `array64 out outXs`). -/
@[expose] public def bnMulSqrSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
    fun (a, na, b, nb, out, ()) m Q _ =>
  a = b ∧ na = nb ∧
  ∃ (aXs outXs : List (BitVec 64)) (R : Mem 64 → Prop),
    let sq := limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat)
    let tn := limbLenNat sq
    na.toNat ≤ aXs.length ∧
    na.toNat + na.toNat ≤ outXs.length ∧ na.toNat + na.toNat < 2 ^ 64 ∧
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m ∧
    ∀ outXs' m',
      outXs'.length = outXs.length → tn ≤ outXs.length →
      limbsVal (outXs'.take tn) = sq →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      Q (BitVec.ofNat 64 tn, ()) m'

private theorem bv64_0_bm : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_4_bm : (4 : BitVec 64) = 4#64 := rfl

local macro "step_top" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_cmp_eq,
      LeanQbe.T.Ty.hasFloat, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
      LeanQbe.T.Blocks.get,
      bv64_0_bm, bv64_4_bm,
      cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

private theorem take4_eq_list4 (xs : List (BitVec 64)) (h4 : 4 ≤ xs.length) :
    xs.take 4 = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] := by
  apply List.ext_getElem
  · simp [h4]
  · intro k hk1 hk2
    have hk : k < 4 := by simpa using hk2
    simp only [List.getElem_take]
    rcases k with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

/-- WP soundness proof for `bn_mul` against `bnMulSpec`. -/
public theorem bn_mul_wp (Γ : Env)
    (_hZero : Γ.Has "bn_zero" bnZeroSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnMulSpec xs m Q X → Func.wp Γ bn_mul_body xs m Q X := by
  intro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨aXs, bXs, outXs, R, hna, hnb, hnout, hsum64, hm, hQ⟩
  unfold Func.wp bn_mul_body
  step_top
  by_cases hna0 : na.toNat = 0
  · have hnaEq0 : na = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hna0)
    refine wp_jnz_true (by rw [hnaEq0]; rfl) ?_
    rw [wp_ret]
    have hprod0 : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by simp [hna0]
    rw [hprod0] at hQ
    exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
  · have hnaPos : 0 < na.toNat := Nat.pos_of_ne_zero hna0
    have hnaNe0 : (na == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h; simp [hna0] at this
    refine wp_jnz_false hnaNe0 ?_
    step_top
    by_cases hnb0 : nb.toNat = 0
    · have hnbEq0 : nb = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hnb0)
      refine wp_jnz_true (by rw [hnbEq0]; rfl) ?_
      rw [wp_ret]
      have hprod0 : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by
        simp [hnb0]
      rw [hprod0] at hQ
      exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
    · have hnbPos : 0 < nb.toNat := Nat.pos_of_ne_zero hnb0
      have hnbNe0 : (nb == 0#64) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; have := congrArg BitVec.toNat h; simp [hnb0] at this
      refine wp_jnz_false hnbNe0 ?_
      -- Group 1: `if (na == 4 && nb == 4)`
      refine wp_join_tup _ _ (fun _ m1 => m1 = m) ?_ ?_
      · -- Post-`mul4x4`: `if (a == b && na == nb)` (impossible since `array64 a ⋆ array64 b`!)
        rintro ⟨⟩ m1 hm1; rw [hm1] at *
        have habNe : a ≠ b :=
          array64_ne_of_pos (aXs := aXs) (bXs := bXs) (R := array64 out outXs ⋆ R)
            (by omega) (by omega) (sep_cast hm (by ac_rfl))
        have habFalse : (a == b) = false := beq_false_of_ne habNe
        refine wp_join_tup _ _ (fun _ m2 => m2 = m) ?_ ?_
        · -- Post-`sqr`: `if (nb < na)` swap join
          rintro ⟨⟩ m2 hm2; rw [hm2] at *
          refine wp_join_tup _ _
            (fun p m3 => m3 = m ∧
              ∃ aXs' bXs' : List (BitVec 64),
                0 < p.2.1.toNat ∧ 0 < p.2.2.2.1.toNat ∧
                p.2.1.toNat ≤ aXs'.length ∧ p.2.2.2.1.toNat ≤ bXs'.length ∧
                p.2.1.toNat + p.2.2.2.1.toNat ≤ outXs.length ∧
                p.2.1.toNat + p.2.2.2.1.toNat < 2 ^ 64 ∧
                limbsVal (aXs'.take p.2.1.toNat) * limbsVal (bXs'.take p.2.2.2.1.toNat) =
                  limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) ∧
                (array64 out outXs ⋆ (array64 p.1 aXs' ⋆ array64 p.2.2.1 bXs' ⋆ R)) m ∧
                (∀ outXs' m',
                  (array64 out outXs' ⋆ (array64 p.1 aXs' ⋆ array64 p.2.2.1 bXs' ⋆ R)) m' →
                  (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m'))
            ?_ ?_
          · -- Body after swap: `if (nb' < 4)` -> `mulSmall_wp` vs `mulFast_wp`
            rintro ⟨a', na', b', nb', ⟨⟩⟩ m3
              ⟨hm3, aXs', bXs', hna'P, hnb'P, hna', hnb', hnout', hsum', hProdEq, hm', hBack⟩
            rw [hm3] at *
            step_top
            by_cases hlt4 : nb'.toNat < 4
            · have hultT : nb'.ult 4#64 = true := by
                rw [BitVec.ult, decide_eq_true_eq]; exact hlt4
              refine wp_jnz_true hultT ?_
              exact mulSmall_wp hTrim (a0 := a) (na0 := na) (b0 := b) (nb0 := nb)
                hna'P hnb'P hna' hnb' hnout' hsum' hm'
                fun outXs' m' hlen' htnLe hval hm'' => by
                  rw [hProdEq] at htnLe hval ⊢
                  exact hQ outXs' m' hlen' htnLe hval (hBack outXs' m' hm'')
            · have hge4 : 4 ≤ nb'.toNat := by omega
              have hultF : nb'.ult 4#64 = false := by
                rw [BitVec.ult, decide_eq_false_iff_not]; exact hlt4
              refine wp_jnz_false hultF ?_
              exact mulFast_wp hTrim (a0 := a) (na0 := na) (b0 := b) (nb0 := nb)
                hna'P hge4 hna' hnb' hnout' hsum' hm'
                fun outXs' m' hlen' htnLe hval hm'' => by
                  rw [hProdEq] at htnLe hval ⊢
                  exact hQ outXs' m' hlen' htnLe hval (hBack outXs' m' hm'')
          · -- Entry of swap `if (nb < na)`
            intro Jsw hJsw
            step_top
            by_cases hswap : nb.toNat < na.toNat
            · refine wp_jnz_true (by simp [Arg.val, BitVec.ult, hswap]) ?_
              rw [wp_jump]
              exact hJsw (b, nb, a, na, ()) m ⟨rfl, bXs, aXs, hnbPos, hnaPos, hnb, hna,
                by dsimp only; omega, by dsimp only; omega, Nat.mul_comm _ _,
                by dsimp only; exact sep_cast hm (by ac_rfl),
                fun _ _ hm' => sep_cast (by dsimp only at hm'; exact hm') (by ac_rfl)⟩
            · refine wp_jnz_false (by simp [Arg.val, BitVec.ult, hswap]) ?_
              rw [wp_jump]
              exact hJsw (a, na, b, nb, ()) m ⟨rfl, aXs, bXs, hnaPos, hnbPos, hna, hnb,
                hnout, hsum64, rfl, by dsimp only; exact sep_cast hm (by ac_rfl),
                fun _ _ hm' => sep_cast (by dsimp only at hm'; exact hm') (by ac_rfl)⟩
        · -- Entry of `if (a == b && na == nb)`
          intro Jsq hJsq
          step_top
          refine wp_jnz_false habFalse ?_
          rw [wp_jump]; exact hJsq () m rfl
      · -- Entry of `if (na == 4 && nb == 4)`
        intro J4 hJ4
        step_top
        by_cases hna4 : na.toNat = 4
        · have hnaEq4 : na = 4#64 := BitVec.eq_of_toNat_eq (by simpa using hna4)
          refine wp_jnz_true (by rw [hnaEq4]; rfl) ?_
          step_top
          by_cases hnb4 : nb.toNat = 4
          · have hnbEq4 : nb = 4#64 := BitVec.eq_of_toNat_eq (by simpa using hnb4)
            refine wp_jnz_true (by rw [hnbEq4]; rfl) ?_
            have hmA : (array64 a aXs ⋆ (array64 b bXs ⋆ array64 out outXs ⋆ R)) m :=
              sep_cast hm (by ac_rfl)
            have hA0 := loadVal_array64 (i := 0) (by omega) hmA
            have hA1 := loadVal_array64 (i := 1) (by omega) hmA
            have hA2 := loadVal_array64 (i := 2) (by omega) hmA
            have hA3 := loadVal_array64 (i := 3) (by omega) hmA
            exact mul4x4_wp hTrim (na := na) (nb := nb) (bXs := bXs) (outXs := outXs)
              (R := array64 a aXs ⋆ R) hA0 hA1 hA2 hA3 (by omega) (by omega)
              (sep_cast hm (by ac_rfl)) fun outXs' m' hlen' htnLe hval hm' => by
                have hta : aXs.take na.toNat = [aXs[0]'(by omega), aXs[1]'(by omega),
                    aXs[2]'(by omega), aXs[3]'(by omega)] := by
                  rw [hna4]; exact take4_eq_list4 aXs (by omega)
                have htb : bXs.take nb.toNat = [bXs[0]'(by omega), bXs[1]'(by omega),
                    bXs[2]'(by omega), bXs[3]'(by omega)] := by
                  rw [hnb4]; exact take4_eq_list4 bXs (by omega)
                rw [← hta, ← htb] at htnLe hval ⊢
                exact hQ outXs' m' hlen' htnLe hval (sep_cast hm' (by ac_rfl))
          · have hnbNe4 : (nb == 4#64) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; have := congrArg BitVec.toNat h; simp [hnb4] at this
            refine wp_jnz_false hnbNe4 ?_
            rw [wp_jump]; exact hJ4 () m rfl
        · have hnaNe4 : (na == 4#64) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            intro h; have := congrArg BitVec.toNat h; simp [hna4] at this
          refine wp_jnz_false hnaNe4 ?_
          rw [wp_jump]; exact hJ4 () m rfl

/-- Non-vacuous WP soundness proof for aliased squaring `bn_mul(a, na, a, na, out)` against
`bnMulSqrSpec`, covering `na == 0`, inline `mul4x4_wp` (`na == 4`), `na == 1`, and fused
`bn_sqr_basecase` (`mulSqr_wp`, `na ≥ 2`). -/
public theorem bn_mul_sqr_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnMulSqrSpec xs m Q X → Func.wp Γ bn_mul_body xs m Q X := by
  intro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨hab, hnab, aXs, outXs, R, hna, hnout, hsum64, hm, hQ⟩
  subst hab; subst hnab
  unfold Func.wp bn_mul_body
  step_top
  by_cases hna0 : na.toNat = 0
  · have hnaEq0 : na = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hna0)
    refine wp_jnz_true (by rw [hnaEq0]; rfl) ?_
    rw [wp_ret]
    have hsq0 : limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) = 0 := by simp [hna0]
    rw [hsq0] at hQ
    exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
  · have hnaPos : 0 < na.toNat := Nat.pos_of_ne_zero hna0
    have hnaNe0 : (na == 0#64) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h; simp [hna0] at this
    refine wp_jnz_false hnaNe0 ?_
    step_top
    refine wp_jnz_false hnaNe0 ?_
    refine wp_join_tup _ _ (fun _ m1 => m1 = m) ?_ ?_
    · -- Post-`mul4x4`: enters `if (a == a && na == na)` -> `mulSqr_wp`!
      rintro ⟨⟩ m1 hm1; rw [hm1] at *
      refine wp_join_tup _ _ (fun _ _ => False) (by rintro _ _ hF; exact hF.elim) ?_
      intro _ _
      step_top
      refine wp_jnz_true rfl ?_
      step_top
      refine wp_jnz_true rfl ?_
      exact mulSqr_wp hTrim (b := a) (nb := na) (R := R) hnaPos hna hnout hsum64
        (sep_cast hm (by ac_rfl))
        fun outXs' m' hlen' htnLe hval hm' =>
          hQ outXs' m' hlen' htnLe hval (sep_cast hm' (by ac_rfl))
    · -- Entry of `if (na == 4 && na == 4)`
      intro J4 hJ4
      step_top
      by_cases hna4 : na.toNat = 4
      · have hnaEq4 : na = 4#64 := BitVec.eq_of_toNat_eq (by simpa using hna4)
        refine wp_jnz_true (by rw [hnaEq4]; rfl) ?_
        step_top
        refine wp_jnz_true (by rw [hnaEq4]; rfl) ?_
        have hmA : (array64 a aXs ⋆ (array64 out outXs ⋆ R)) m := sep_cast hm (by ac_rfl)
        have hA0 := loadVal_array64 (i := 0) (by omega) hmA
        have hA1 := loadVal_array64 (i := 1) (by omega) hmA
        have hA2 := loadVal_array64 (i := 2) (by omega) hmA
        have hA3 := loadVal_array64 (i := 3) (by omega) hmA
        exact mul4x4_wp hTrim (na := na) (nb := na) (bXs := aXs) (outXs := outXs) (R := R)
          hA0 hA1 hA2 hA3 (by omega) (by omega)
          (sep_cast hm (by ac_rfl)) fun outXs' m' hlen' htnLe hval hm' => by
            have hta : aXs.take na.toNat = [aXs[0]'(by omega), aXs[1]'(by omega),
                aXs[2]'(by omega), aXs[3]'(by omega)] := by
              rw [hna4]; exact take4_eq_list4 aXs (by omega)
            rw [← hta] at htnLe hval ⊢
            exact hQ outXs' m' hlen' htnLe hval (sep_cast hm' (by ac_rfl))
      · have hnaNe4 : (na == 4#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h; have := congrArg BitVec.toNat h; simp [hna4] at this
        refine wp_jnz_false hnaNe4 ?_
        rw [wp_jump]; exact hJ4 () m rfl

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
