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
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers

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
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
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

private theorem take4_eq_list4 (xs : List (BitVec 64)) (h4 : 4 ≤ xs.length) :
    xs.take 4 = [xs[0]'(Nat.lt_of_lt_of_le (by decide) h4),
      xs[1]'(Nat.lt_of_lt_of_le (by decide) h4),
      xs[2]'(Nat.lt_of_lt_of_le (by decide) h4),
      xs[3]'(Nat.lt_of_lt_of_le (by decide) h4)] := by
  rw [List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le (by decide) h4),
    List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le (by decide) h4),
    List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le (by decide) h4),
    List.take_succ_eq_append_getElem (Nat.lt_of_lt_of_le (by decide) h4)]
  rfl

/-- WP soundness proof for `bn_mul` against `bnMulSpec`. -/
public theorem bn_mul_wp (Γ : Env)
    (_hZero : Γ.Has "bn_zero" bnZeroSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnMulSpec xs m Q X → Func.wp Γ bn_mul_body xs m Q X := by
  intro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨aXs, bXs, outXs, R, hna, hnb, hnout, hsum64, hm, hQ⟩
  unfold Func.wp bn_mul_body; dsimp only
  c0_hstraight
  by_cases hna0 : na.toNat = 0
  · refine wp_jnz_true (bv64_beq_ofNat_true hna0) ?_
    rw [wp_ret]
    have hprod0 : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by simp [hna0]
    rw [hprod0] at hQ
    exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
  · have hnaPos : 0 < na.toNat := Nat.pos_of_ne_zero hna0
    refine wp_jnz_false (bv64_beq_ofNat_false hna0) ?_
    c0_hstraight
    by_cases hnb0 : nb.toNat = 0
    · refine wp_jnz_true (bv64_beq_ofNat_true hnb0) ?_
      rw [wp_ret]
      have hprod0 : limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) = 0 := by
        simp [hnb0]
      rw [hprod0] at hQ
      exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
    · have hnbPos : 0 < nb.toNat := Nat.pos_of_ne_zero hnb0
      refine wp_jnz_false (bv64_beq_ofNat_false hnb0) ?_
      refine wp_join_tup _ _ (fun _ m1 => m1 = m) ?_ ?_
      · rintro ⟨⟩ m1 hm1; rw [hm1] at *
        have habFalse : (a == b) = false := beq_false_of_ne
          (array64_ne_of_pos (aXs := aXs) (bXs := bXs) (R := array64 out outXs ⋆ R)
            (Nat.lt_of_lt_of_le hnaPos hna) (Nat.lt_of_lt_of_le hnbPos hnb)
            (sep_cast hm (by ac_rfl)))
        refine wp_join_tup _ _ (fun _ m2 => m2 = m) ?_ ?_
        · rintro ⟨⟩ m2 hm2; rw [hm2] at *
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
          · rintro ⟨a', na', b', nb', ⟨⟩⟩ m3
              ⟨hm3, aXs', bXs', hna'P, hnb'P, hna', hnb', hnout', hsum', hProdEq, hm', hBack⟩
            rw [hm3] at *
            dsimp only [Blocks.get_here]; c0_hstraight
            by_cases hlt4 : nb'.toNat < 4
            · refine wp_jnz_true (by rw [Arg.val_var, BitVec.ult, decide_eq_true_eq]; exact hlt4) ?_
              exact mulSmall_wp hTrim (a0 := a) (na0 := na) (b0 := b) (nb0 := nb)
                hna'P hnb'P hna' hnb' hnout' hsum' hm'
                fun outXs' m' hlen' htnLe hval hm'' => by
                  rw [hProdEq] at htnLe hval ⊢
                  exact hQ outXs' m' hlen' htnLe hval (hBack outXs' m' hm'')
            · refine wp_jnz_false
                (by rw [Arg.val_var, BitVec.ult, decide_eq_false_iff_not]; exact hlt4) ?_
              exact mulFast_wp hTrim (a0 := a) (na0 := na) (b0 := b) (nb0 := nb)
                hna'P (Nat.le_of_not_lt hlt4) hna' hnb' hnout' hsum' hm'
                fun outXs' m' hlen' htnLe hval hm'' => by
                  rw [hProdEq] at htnLe hval ⊢
                  exact hQ outXs' m' hlen' htnLe hval (hBack outXs' m' hm'')
          · intro Jsw hJsw
            c0_hstraight
            by_cases hswap : nb.toNat < na.toNat
            · refine wp_jnz_true (by rw [Arg.val_var, BitVec.ult, decide_eq_true_eq]; exact hswap)
                ?_
              rw [wp_jump]
              exact hJsw (b, nb, a, na, ()) m ⟨rfl, bXs, aXs, hnbPos, hnaPos, hnb, hna,
                by dsimp only; exact Nat.add_comm na.toNat nb.toNat ▸ hnout,
                by dsimp only; exact Nat.add_comm na.toNat nb.toNat ▸ hsum64,
                Nat.mul_comm _ _,
                by dsimp only; exact sep_cast hm (by ac_rfl),
                fun _ _ hm' => sep_cast (by dsimp only at hm'; exact hm') (by ac_rfl)⟩
            · refine wp_jnz_false
                (by rw [Arg.val_var, BitVec.ult, decide_eq_false_iff_not]; exact hswap) ?_
              rw [wp_jump]
              exact hJsw (a, na, b, nb, ()) m ⟨rfl, aXs, bXs, hnaPos, hnbPos, hna, hnb,
                hnout, hsum64, rfl, by dsimp only; exact sep_pick3_4 hm,
                fun _ _ hm' => sep_unpick3_4 (by dsimp only at hm'; exact hm')⟩
        · intro Jsq hJsq
          c0_hstraight
          refine wp_jnz_false habFalse ?_
          rw [wp_jump]; exact hJsq () m rfl
      · intro J4 hJ4
        c0_hstraight
        by_cases hna4 : na.toNat = 4
        · refine wp_jnz_true (bv64_beq_ofNat_true hna4) ?_
          c0_hstraight
          by_cases hnb4 : nb.toNat = 4
          · refine wp_jnz_true (bv64_beq_ofNat_true hnb4) ?_
            have ha4 : 4 ≤ aXs.length := hna4 ▸ hna
            have hb4 : 4 ≤ bXs.length := hnb4 ▸ hnb
            have hmA : (array64 a aXs ⋆ (array64 b bXs ⋆ array64 out outXs ⋆ R)) m := by
              simpa [sep_assoc] using hm
            exact mul4x4_wp hTrim (na := na) (nb := nb) (bXs := bXs) (outXs := outXs)
              (R := array64 a aXs ⋆ R)
              (loadVal_array64 (i := 0) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
              (loadVal_array64 (i := 1) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
              (loadVal_array64 (i := 2) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
              (loadVal_array64 (i := 3) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
              hb4 (by rw [hna4, hnb4] at hnout; exact hnout)
              (sep_cast hm (by ac_rfl)) fun outXs' m' hlen' htnLe hval hm' => by
                have hta : aXs.take na.toNat = [aXs[0]'(Nat.lt_of_lt_of_le (by decide) ha4),
                    aXs[1]'(Nat.lt_of_lt_of_le (by decide) ha4),
                    aXs[2]'(Nat.lt_of_lt_of_le (by decide) ha4),
                    aXs[3]'(Nat.lt_of_lt_of_le (by decide) ha4)] := by
                  rw [hna4]; exact take4_eq_list4 aXs ha4
                have htb : bXs.take nb.toNat = [bXs[0]'(Nat.lt_of_lt_of_le (by decide) hb4),
                    bXs[1]'(Nat.lt_of_lt_of_le (by decide) hb4),
                    bXs[2]'(Nat.lt_of_lt_of_le (by decide) hb4),
                    bXs[3]'(Nat.lt_of_lt_of_le (by decide) hb4)] := by
                  rw [hnb4]; exact take4_eq_list4 bXs hb4
                rw [← hta, ← htb] at htnLe hval ⊢
                exact hQ outXs' m' hlen' htnLe hval (sep_cast hm' (by ac_rfl))
          · refine wp_jnz_false (bv64_beq_ofNat_false hnb4) ?_
            rw [wp_jump]; exact hJ4 () m rfl
        · refine wp_jnz_false (bv64_beq_ofNat_false hna4) ?_
          rw [wp_jump]; exact hJ4 () m rfl

/-- Non-vacuous WP soundness proof for aliased squaring `bn_mul(a, na, a, na, out)` against
`bnMulSqrSpec`, covering `na == 0`, inline `mul4x4_wp` (`na == 4`), `na == 1`, and fused
`bn_sqr_basecase` (`mulSqr_wp`, `na ≥ 2`). -/
public theorem bn_mul_sqr_wp (Γ : Env) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnMulSqrSpec xs m Q X → Func.wp Γ bn_mul_body xs m Q X := by
  intro ⟨a, na, b, nb, out, ⟨⟩⟩ m Q X ⟨hab, hnab, aXs, outXs, R, hna, hnout, hsum64, hm, hQ⟩
  subst hab; subst hnab
  unfold Func.wp bn_mul_body; dsimp only
  c0_hstraight
  by_cases hna0 : na.toNat = 0
  · refine wp_jnz_true (bv64_beq_ofNat_true hna0) ?_
    rw [wp_ret]
    have hsq0 : limbsVal (aXs.take na.toNat) * limbsVal (aXs.take na.toNat) = 0 := by simp [hna0]
    rw [hsq0] at hQ
    exact hQ outXs m rfl (by simp [limbLenNat]) (by simp [limbLenNat]) hm
  · have hnaPos : 0 < na.toNat := Nat.pos_of_ne_zero hna0
    have hnaNe0 : (na == 0#64) = false := bv64_beq_ofNat_false hna0
    refine wp_jnz_false hnaNe0 ?_
    c0_hstraight
    refine wp_jnz_false hnaNe0 ?_
    refine wp_join_tup _ _ (fun _ m1 => m1 = m) ?_ ?_
    · rintro ⟨⟩ m1 hm1; rw [hm1] at *
      refine wp_join_tup _ _ (fun _ _ => False) (by rintro _ _ hF; exact hF.elim) ?_
      intro _ _
      c0_hstraight
      refine wp_jnz_true (beq_self_eq_true a) ?_
      c0_hstraight
      refine wp_jnz_true (beq_self_eq_true na) ?_
      exact mulSqr_wp hTrim (b := a) (nb := na) (R := R) hnaPos hna hnout hsum64
        (sep_pick2_3 hm)
        fun outXs' m' hlen' htnLe hval hm' =>
          hQ outXs' m' hlen' htnLe hval (sep_unpick2_3 hm')
    · intro J4 hJ4
      c0_hstraight
      by_cases hna4 : na.toNat = 4
      · have hna4T : (na == 4#64) = true := bv64_beq_ofNat_true hna4
        refine wp_jnz_true hna4T ?_
        c0_hstraight
        refine wp_jnz_true hna4T ?_
        have ha4 : 4 ≤ aXs.length := hna4 ▸ hna
        have hmA : (array64 a aXs ⋆ (array64 out outXs ⋆ R)) m := by rwa [← sep_assoc]
        exact mul4x4_wp hTrim (na := na) (nb := na) (bXs := aXs) (outXs := outXs) (R := R)
          (loadVal_array64 (i := 0) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
          (loadVal_array64 (i := 1) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
          (loadVal_array64 (i := 2) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
          (loadVal_array64 (i := 3) (Nat.lt_of_lt_of_le (by decide) ha4) hmA)
          ha4 (by rw [hna4] at hnout; exact hnout)
          (sep_pick2_3 hm) fun outXs' m' hlen' htnLe hval hm' => by
            have hta : aXs.take na.toNat = [aXs[0]'(Nat.lt_of_lt_of_le (by decide) ha4),
                aXs[1]'(Nat.lt_of_lt_of_le (by decide) ha4),
                aXs[2]'(Nat.lt_of_lt_of_le (by decide) ha4),
                aXs[3]'(Nat.lt_of_lt_of_le (by decide) ha4)] := by
              rw [hna4]; exact take4_eq_list4 aXs ha4
            rw [← hta] at htnLe hval ⊢
            exact hQ outXs' m' hlen' htnLe hval (sep_unpick2_3 hm')
      · refine wp_jnz_false (bv64_beq_ofNat_false hna4) ?_
        rw [wp_jump]; exact hJ4 () m rfl

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
