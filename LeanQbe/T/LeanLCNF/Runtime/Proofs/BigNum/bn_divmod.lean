/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModLoops
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.DivModNb2
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `bn_divmod` (`Runtime.Proofs.BigNum.bn_divmod`)

Zero-scratch in-place Möller-Granlund `inv21` 2-by-1 limb division with split-chain 4× `submul_1`,
proved directly against `bnDivModSpec` (0 calls, 0 scratch) by assembling the modular sub-expression
WP proofs from `DivModLoops` and `DivModNb2`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bv64_0_eq : (0 : BitVec 64) = 0#64 := rfl
private theorem bv64_1_eq : (1 : BitVec 64) = 1#64 := rfl
private theorem bv64_8_eq : (8 : BitVec 64) = 8#64 := rfl

local macro "step_pure" : tactic =>
  `(tactic| (
    simp only [
      LeanQbe.T.wp_let_copy_eq, LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq,
      LeanQbe.T.wp_let_mul_eq, LeanQbe.T.wp_let_cmp_eq, LeanQbe.T.wp_let_clz_eq,
      LeanQbe.T.wp_let_udiv_eq, LeanQbe.T.wp_let_urem_eq,
      LeanQbe.T.wp_let_udiv0_eq, LeanQbe.T.wp_let_urem0_eq,
      LeanQbe.T.Ty.hasFloat, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.CmpOp.evalBits,
      LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
      LeanQbe.T.vals_nil, LeanQbe.T.vals_cons, LeanQbe.T.Blocks.get,
      bv64_0_eq, bv64_1_eq, bv64_8_eq,
      cast_eq, Bool.false_eq_true, ↓reduceIte]
    try dsimp only [Prod.fst, Prod.snd, LeanQbe.T.Arg.val]))

local macro "step_jump" : tactic =>
  `(tactic| simp only [LeanQbe.T.wp_jump, LeanQbe.T.vals_nil, LeanQbe.T.vals_cons,
    LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm, LeanQbe.T.Arg.val,
    bv64_0_eq, bv64_1_eq, bv64_8_eq])

private theorem bn_divmod_fast1_post {a na b nb q r : BitVec 64}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hna1 : na.toNat = 1) (hnb1 : nb.toNat = 1) (ha0 : 0 < aXs.length)
    (hb0 : 0 < bXs.length) (hq0 : 0 < qXs.length) (hr0 : 0 < rXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆
      array64 q (qXs.set 0 (aXs[0] / bXs[0])) ⋆
      array64 r (rXs.set 0 (aXs[0] % bXs[0])) ⋆ R) m)
    (hQ : ∀ qXs' rXs' m', qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) =
        limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) =
        limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' → Q () m') :
    Q () m := by
  let q1 := qXs.set 0 (aXs[0] / bXs[0])
  let r1 := rXs.set 0 (aXs[0] % bXs[0])
  have hTake1 : ∀ {xs : List (BitVec 64)} (h : 0 < xs.length),
      limbsVal (xs.take 1) = xs[0].toNat := fun {xs} h => by
    simp [list_take_succ_append h]
  have hq1Val : limbsVal (q1.take na.toNat) =
      limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) := by
    dsimp [q1]
    rw [hna1, hnb1, hTake1 (by rw [List.length_set]; exact hq0), hTake1 ha0, hTake1 hb0,
      List.getElem_set_self, BitVec.toNat_udiv]
  have hr1Val : limbsVal (r1.take nb.toNat) =
      limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) := by
    dsimp [r1]
    rw [hna1, hnb1, hTake1 (by rw [List.length_set]; exact hr0), hTake1 ha0, hTake1 hb0,
      List.getElem_set_self, BitVec.toNat_umod]
  exact hQ q1 r1 m (by rw [List.length_set]) (by rw [List.length_set]) hq1Val hr1Val hm

/-- WP soundness proof for `bn_divmod` against `bnDivModSpec`. -/
public theorem bn_divmod_wp (Γ : Env) :
    ∀ xs m Q X, bnDivModSpec xs m Q X → Func.wp Γ bn_divmod_body xs m Q X := by
  intro ⟨a, na, b, nb, q, r, ⟨⟩⟩ m Q X
    ⟨aXs, bXs, qXs, rXs, R, hnaPos, hnbPos, hna, hnb, hnq, hnr, hbLast, hm, hQ⟩
  have haLenMax : aXs.length ≤ 2 ^ 61 := by
    rw [sep_assoc, sep_assoc, sep_assoc] at hm; exact array64_length_le_pow61 hm
  have hbLenMax : bXs.length ≤ 2 ^ 61 := by
    rw [sep_comm (array64 a aXs), sep_assoc, sep_assoc, sep_assoc] at hm
    exact array64_length_le_pow61 hm
  have hqLenMax : qXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick3_5 hm)
  have hrLenMax : rXs.length ≤ 2 ^ 61 := array64_length_le_pow61 (sep_pick4_5 hm)
  let bVal := limbsVal (bXs.take nb.toNat)
  have hbTakeNe : bXs.take nb.toNat ≠ [] := fun h => by
    have hlen := congrArg List.length h; simp [List.length_take_of_le hnb] at hlen; omega
  have hbLastElem : bXs[nb.toNat - 1]'(by omega) ≠ 0#64 := by
    have h0 : bXs[nb.toNat - 1]! = bXs[nb.toNat - 1]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [← h0]; exact hbLast
  have hbTakeLast : (bXs.take nb.toNat).getLast hbTakeNe ≠ 0#64 := by
    rw [List.getLast_eq_getElem]
    have hlen : (bXs.take nb.toNat).length = nb.toNat := List.length_take_of_le hnb
    simp only [hlen, List.getElem_take]
    exact hbLastElem
  have hbGePow : 2 ^ (64 * (nb.toNat - 1)) ≤ bVal := by
    have h := limbsVal_ge_pow_of_nonzero_last hbTakeNe hbTakeLast
    rwa [List.length_take_of_le hnb] at h
  have hbPos : 0 < bVal := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hbGePow
  unfold Func.wp bn_divmod_body
  step_pure
  -- 1. `na == 0 || nb == 0` (both false)
  have hnaNe0 : (na == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hnaPos
  have hnbNe0 : (nb == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hnbPos
  refine wp_jnz_false hnaNe0 ?_
  step_pure
  refine wp_jnz_false hnbNe0 ?_
  step_pure
  -- 2. `if (na < nb)`
  by_cases hlt : na.toNat < nb.toNat
  · have hltT : na.ult nb = true := by rw [BitVec.ult, decide_eq_true_eq]; exact hlt
    refine wp_jnz_true hltT ?_
    exact divmodLt_wp hlt hna hnq hnr haLenMax hrLenMax hbGePow hm hQ
  · have hltF : na.ult nb = false := by rw [BitVec.ult, decide_eq_false_iff_not]; exact hlt
    have hnbLeNa : nb.toNat ≤ na.toNat := Nat.le_of_not_lt hlt
    refine wp_jnz_false hltF ?_
    -- 3. `if (na == 1 && nb == 1)` join group
    refine LeanQbe.T.wp_join_group (fun (_ : Tup Val []) mJ => mJ = m) ?_ ?_
    · intro _ ⟨⟩ mJ hmJ
      subst mJ
      step_pure
      -- Load `top_b = b[nb - 1]` and compute `s = c0_clz64(top_b)`
      have hnb1Addr : b + (nb - 1#64) * 8#64 = b + BitVec.ofNat 64 (8 * (nb.toNat - 1)) := by
        congr 1; apply BitVec.eq_of_toNat_eq
        have hsub : (nb - 1#64).toNat = nb.toNat - 1 :=
          BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ nb.toNat; omega))
        rw [BitVec.toNat_mul, hsub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mul_comm]
      refine wp_load_array64 (base := b) (xs := bXs)
        (R := array64 a aXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R)
        (i := nb.toNat - 1) (by dsimp only [Arg.val]; exact hnb1Addr) (by omega)
        (sep_cast hm (by ac_rfl)) ?_
      step_pure
      let topB := bXs[nb.toNat - 1]'(by omega)
      let s := topB.clz
      have hclz := clz64_bounds_of_ne_zero hbLastElem
      -- 4. `if (na == nb && s == 0)` join group
      refine LeanQbe.T.wp_join_group (fun (_ : Tup Val []) mJ => mJ = m) ?_ ?_
      · intro _ ⟨⟩ mJ hmJ
        subst mJ
        -- 5. `divmodAfterEqS0_wp`: compute `d1`, `inv` with `inv21Spec d1 inv`
        refine divmodAfterEqS0_wp hnbPos hnb hbLenMax hbLastElem hm ?_
        intro d1 inv hd1Ge hd1Val hinv
        unfold divmodPostInvExpr
        step_pure
        -- 6. `if (nb == 1)` vs `nb >= 2`
        by_cases hnb1 : nb.toNat = 1
        · have hnb1T : (nb == 1#64) = true := by
            rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hnb1]
          refine wp_jnz_true hnb1T ?_
          -- Join group for `nb == 1` returning to `wp_ret`
          refine LeanQbe.T.wp_join_group (fun (_ : Tup Val [i64, i64]) mF => Q () mF) ?_ ?_
          · intro _ _ mF hQF; simp only [Blocks.get]; rw [wp_ret]; exact hQF
          · intro J1 hJ1
            step_pure
            by_cases hs0 : s = 0#64
            · have hs0T : (s == 0#64) = true := beq_iff_eq.mpr hs0
              refine wp_jnz_true hs0T ?_
              have hd1EqB : d1.toNat = limbsVal (bXs.take nb.toNat) := by
                have h := hd1Val
                change d1.toNat = limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat /
                  2 ^ (64 * (nb.toNat - 1)) at h
                rw [hs0, show nb.toNat - 1 = 0 by omega] at h
                simpa using h
              exact divmodNb1S0_wp (Js := (J1, ())) hnb1 hna hnq hnr haLenMax hrLenMax hbPos
                hd1Ge hd1EqB hinv hm (fun xs mF hQF => hJ1 xs mF hQF) hQ
            · have hs0F : (s == 0#64) = false := beq_eq_false_iff_ne.mpr hs0
              have hsPos : 0 < s.toNat := by
                rcases Nat.eq_zero_or_pos s.toNat with h | h
                · exact absurd (BitVec.eq_of_toNat_eq h) hs0
                · exact h
              refine wp_jnz_false hs0F ?_
              have hd1Eq : d1.toNat = limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat := by
                have h := hd1Val
                change d1.toNat = limbsVal (bXs.take nb.toNat) * 2 ^ s.toNat /
                  2 ^ (64 * (nb.toNat - 1)) at h
                rw [show nb.toNat - 1 = 0 by omega] at h
                simpa using h
              exact divmodNb1SPos_wp (Js := (J1, ())) hnaPos hnb1 hsPos hclz.1 hna hnq hnr
                haLenMax hqLenMax hrLenMax hbPos hd1Ge hd1Eq hinv hm
                (fun xs mF hQF => hJ1 xs mF hQF) hQ
        · have hnb1F : (nb == 1#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h; apply hnb1; rw [h]; decide
          have hnbGe2 : 2 ≤ nb.toNat := by omega
          refine wp_jnz_false hnb1F ?_
          exact divmodNb2_wp hnbGe2 hnbLeNa hclz.1 hna hnb hnq hnr (by omega) (by omega)
            hbLastElem rfl hbPos hd1Ge hd1Val hinv hm hQ
      · intro J2 hJ2
        step_pure
        by_cases hnaEqNb : na = nb
        · have heqT : (na == nb) = true := beq_iff_eq.mpr hnaEqNb
          refine wp_jnz_true heqT ?_
          step_pure
          by_cases hs0 : s = 0#64
          · have hs0T : (s == 0#64) = true := beq_iff_eq.mpr hs0
            refine wp_jnz_true hs0T ?_
            exact divmodEqS0_wp hnbPos hnaEqNb hna hnb hnq hnr hs0 hbLastElem
              haLenMax hbLenMax hqLenMax hm hQ
          · have hs0F : (s == 0#64) = false := beq_eq_false_iff_ne.mpr hs0
            refine wp_jnz_false hs0F ?_
            step_jump; exact hJ2 () m rfl
        · have heqF : (na == nb) = false := beq_eq_false_iff_ne.mpr hnaEqNb
          refine wp_jnz_false heqF ?_
          step_jump; exact hJ2 () m rfl
    · intro J0 hJ0
      step_pure
      by_cases hna1 : na.toNat = 1
      · have hna1T : (na == 1#64) = true := by
          rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hna1]
        refine wp_jnz_true hna1T ?_
        step_pure
        by_cases hnb1 : nb.toNat = 1
        · have hnb1T : (nb == 1#64) = true := by
            rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [hnb1]
          refine wp_jnz_true hnb1T ?_
          -- Fast 1×1 limb division
          step_pure
          refine wp_load_array64 (base := a) (xs := aXs)
            (R := array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R)
            (i := 0) (by simp [Arg.val]) (by omega) (sep_cast hm (by ac_rfl)) ?_
          step_pure
          refine wp_load_array64 (base := b) (xs := bXs)
            (R := array64 a aXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R)
            (i := 0) (by simp [Arg.val]) (by omega) (sep_cast hm (by ac_rfl)) ?_
          step_pure
          have hb0Ne : bXs[0]'(by omega) ≠ 0#64 := by
            simpa [hnb1] using hbLastElem
          refine ⟨hb0Ne, ?_⟩
          refine wp_store_array64 (base := q) (xs := qXs)
            (R := array64 a aXs ⋆ array64 b bXs ⋆ array64 r rXs ⋆ R)
            (i := 0) (by simp [Arg.val]) (by omega) (sep_cast hm (by ac_rfl)) ?_
          intro m1 hm1
          step_pure
          refine ⟨hb0Ne, ?_⟩
          refine wp_store_array64 (base := r) (xs := rXs)
            (R := array64 a aXs ⋆ array64 b bXs ⋆
              array64 q (qXs.set 0 (aXs[0] / bXs[0])) ⋆ R)
            (i := 0) (by simp [Arg.val]) (by omega) (sep_cast hm1 (by ac_rfl)) ?_
          intro m2 hm2
          rw [wp_ret]
          exact bn_divmod_fast1_post hna1 hnb1 (by omega) (by omega) (by omega) (by omega)
            (sep_cast hm2 (by ac_rfl)) hQ
        · have hnb1F : (nb == 1#64) = false := by
            rw [beq_eq_false_iff_ne]; intro h; apply hnb1; rw [h]; decide
          refine wp_jnz_false hnb1F ?_
          step_jump; exact hJ0 () m rfl
      · have hna1F : (na == 1#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; apply hna1; rw [h]; decide
        refine wp_jnz_false hna1F ?_
        step_jump; exact hJ0 () m rfl

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
