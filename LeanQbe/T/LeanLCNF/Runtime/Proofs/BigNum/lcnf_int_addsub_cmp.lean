/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_int
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_addsub_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2eHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.lcnf_int_addsub_cmp_cases
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation

/-!
# FrameCalc Proof for `lcnf_int_addsub_cmp` (`Runtime.Proofs.BigNum.lcnf_int_addsub_cmp`)

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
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
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem addsub_arith_branch_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    {Q : Post [i64]} {X : XPost} {rt op scr : BitVec 64}
    {na nb : Nat} {aVal bVal : Int}
    {st : RtC0State} {sA' sB' sOut : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hna_max : na ≤ mpzMaxLimbs) (hnb_max : nb ≤ mpzMaxLimbs)
    (hsA'_len : sA'.length = na) (hsA'_val : limbsVal sA' = aVal.natAbs)
    (hsB'_len : sB'.length = nb) (hsB'_val : limbsVal sB' = bVal.natAbs)
    (hsOut_le : max na nb + 1 ≤ sOut.length)
    (hna_eq : na = limbLenNat aVal.natAbs) (hnb_eq : nb = limbLenNat bVal.natAbs)
    (hwf_b : st.Bounded48)
    (hop45 : op.toNat ∈ [4, 5])
    (hopAdd : have z := if op.toNat = 4 then aVal + bVal else aVal - bVal
      limbLenNat z.natAbs ≤ mpzMaxLimbs ∧
        (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z →
          canAllocBytes st (16 + 8 * limbLenNat z.natAbs)))
    (hm : (rtC0Inv rt st ⋆ array64 scr sA' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
      array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
      lcnfHeap objs ⋆ F) m)
    (hk : ∀ res st' objs' sOut' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res (if op.toNat = 4 then aVal + bVal else aVal - bVal) objs' →
      (∀ o ∈ objs, o ∈ objs') → sOut'.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 scr sA' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut' ⋆
        lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m') :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _Js => Blocks.cons (fun negB_eff =>
        .let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 na), Arg.imm 0, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
            (Arg.var rt, Arg.var negB_eff.fst,
             Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb), ())
            fun p => .ret (Arg.var p.fst, ()))
          (.let_ ⟨OpCode.eq i64, (Arg.var (BitVec.ofNat 64 nb), Arg.imm 0, ())⟩ fun p_1 =>
          .jnz (Arg.var p_1.fst)
            (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
              (Arg.var rt, Arg.var (if aVal < 0 then 1#64 else 0#64),
               Arg.var scr, Arg.var (BitVec.ofNat 64 na), ())
              fun p => .ret (Arg.var p.fst, ()))
            (.let_ ⟨OpCode.eq i64,
                (Arg.var (if aVal < 0 then 1#64 else 0#64), Arg.var negB_eff.fst, ())⟩ fun p_2 =>
            .jnz (Arg.var p_2.fst)
              (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
                (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
                 Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
                 Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), ())
                fun p => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                  (Arg.var rt, Arg.var (if aVal < 0 then 1#64 else 0#64),
                   Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), Arg.var p.fst, ())
                  fun p => .ret (Arg.var p.fst, ()))
              (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
                (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
                 Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb), ())
                fun p_3 =>
                .let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_4 =>
                .let_ ⟨OpCode.eq i64, (Arg.var p_3.fst, Arg.var p_4.fst, ())⟩ fun p_5 =>
                .jnz (Arg.var p_5.fst) (.ret (Arg.imm 1, ()))
                  (.let_ ⟨OpCode.sext 32 64, (Arg.imm 0, ())⟩ fun p_6 =>
                  .let_ ⟨OpCode.sgt i64, (Arg.var p_3.fst, Arg.var p_6.fst, ())⟩ fun p_7 =>
                  .jnz (Arg.var p_7.fst)
                    (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                      (Arg.var scr, Arg.var (BitVec.ofNat 64 na),
                       Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
                       Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), ())
                      fun p => .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                        (Arg.var rt, Arg.var (if aVal < 0 then 1#64 else 0#64),
                         Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), Arg.var p.fst, ())
                        fun p => .ret (Arg.var p.fst, ()))
                    (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
                      (Arg.var (scr + BitVec.ofNat 64 (8 * na)), Arg.var (BitVec.ofNat 64 nb),
                       Arg.var scr, Arg.var (BitVec.ofNat 64 na),
                       Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), ())
                      fun p_8 =>
                      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
                        (Arg.var rt, Arg.var negB_eff.fst,
                         Arg.var (scr + BitVec.ofNat 64 (8 * (na + nb))), Arg.var p_8.fst, ())
                        fun p => .ret (Arg.var p.fst, ()))))))) Blocks.nil)
      fun Js =>
      Expr.let_ ⟨OpCode.eq i64, (Arg.var op, Arg.imm 5, ())⟩ fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ ⟨OpCode.ugt i64, (Arg.var (BitVec.ofNat 64 nb), Arg.imm 0, ())⟩ fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ ⟨OpCode.sub i64,
              (Arg.imm 1, Arg.var (if bVal < 0 then 1#64 else 0#64), ())⟩ fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ()))
          (Expr.jump Js.fst (Arg.var (if bVal < 0 then 1#64 else 0#64), ())))
        (Expr.jump Js.fst (Arg.var (if bVal < 0 then 1#64 else 0#64), ()))) m := by
  let bEff : Int := if op.toNat = 4 then bVal else -bVal
  have hbEff_val : (if op.toNat = 4 then aVal + bVal else aVal - bVal) = aVal + bEff := by
    simp only [bEff]; split <;> omega
  have hz_meta : limbLenNat (aVal + bEff).natAbs ≤ mpzMaxLimbs ∧
      ((aVal + bEff) < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ (aVal + bEff) →
        canAllocBytes st (16 + 8 * limbLenNat (aVal + bEff).natAbs)) := by
    simpa only [hbEff_val] using hopAdd
  have hbeff_nat : bEff.natAbs = bVal.natAbs := by
    simp only [bEff]; split <;> simp [Int.natAbs_neg]
  have hbeff_val : limbsVal sB' = bEff.natAbs := by rw [hsB'_val, hbeff_nat]
  have hna_lt : na < 2 ^ 60 := by unfold mpzMaxLimbs at hna_max; omega
  have hnb_lt : nb < 2 ^ 60 := by unfold mpzMaxLimbs at hnb_max; omega
  have hk_eff : ∀ res st' objs' sOut' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res (aVal + bEff) objs' → (∀ o ∈ objs, o ∈ objs') →
      sOut'.length = sOut.length →
      (rtC0Inv rt st' ⋆ array64 scr sA' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
        array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut' ⋆
        lcnfHeap objs' ⋆ F) m' →
      Q (res, ()) m' := by
    intro res st' objs' sOut' m' hpm hrem hb' hrep' hpres' hsOut' hm'
    exact hk res st' objs' sOut' m' hpm hrem hb' (by simpa only [hbEff_val] using hrep')
      hpres' hsOut' hm'
  apply wp_join_group (fun xs m' => xs = (if bEff < 0 then 1#64 else 0#64, ()) ∧ m' = m)
  · intro J xs m_j ⟨hxs, hm_eq⟩
    cases hxs
    subst m_j
    sym =>
      fsteps_nogrp
      · tactic =>
          have hna0 : na = 0 := l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
          have hsA0 : sA' = [] := List.eq_nil_of_length_eq_zero (by rw [hsA'_len, hna0])
          have ha0 : aVal = 0 := by
            have : aVal.natAbs = 0 := by rw [← hsA'_val, hsA0]; simp [limbsVal]
            omega
          have hmZ : (rtC0Inv rt st ⋆ array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
              lcnfHeap objs ⋆
              (array64 scr sA' ⋆ array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆ F)) m := by
            framecalc
          apply addsub_zero_side_call_ret hIntFromLimbs hnb_lt hsB'_len hbeff_val
            (by rw [hnb_eq, hbeff_nat]) (by omega) hz_meta.1 hz_meta.2 hwf_b hmZ
          intro res st' objs' m1 hpm hrem hb' hrep' hpres' hm1
          exact hk_eff res st' objs' sOut m1 hpm hrem hb' hrep' hpres' rfl (by framecalc)
      · tactic =>
          have hnb0 : nb = 0 := l2e_ofNat64_eq_zero (by omega) (by simpa using hc)
          have hsB0 : sB' = [] := List.eq_nil_of_length_eq_zero (by rw [hsB'_len, hnb0])
          have hbz : bVal = 0 := by
            have : bVal.natAbs = 0 := by rw [← hsB'_val, hsB0]; simp [limbsVal]
            omega
          have hbe0 : bEff = 0 := by simp only [bEff, hbz]; split <;> omega
          have hmZ : (rtC0Inv rt st ⋆ array64 scr sA' ⋆ lcnfHeap objs ⋆
              (array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
               array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆ F)) m := by
            framecalc
          apply addsub_zero_side_call_ret hIntFromLimbs hna_lt hsA'_len hsA'_val
            hna_eq.symm (by omega) hz_meta.1 hz_meta.2 hwf_b hmZ
          intro res st' objs' m1 hpm hrem hb' hrep' hpres' hm1
          exact hk_eff res st' objs' sOut m1 hpm hrem hb' hrep' hpres' rfl (by framecalc)
      · tactic =>
          have hna_ne : ¬BitVec.ofNat 64 na = 0#64 := by
            simpa using ‹¬BitVec.ofNat 64 na = 0#64›
          have hnb_ne : ¬BitVec.ofNat 64 nb = 0#64 := by
            simpa using ‹¬BitVec.ofNat 64 nb = 0#64›
          have ha_nz : aVal ≠ 0 := fun h0 => hna_ne (by rw [hna_eq, h0]; simp [limbLenNat])
          have hb_nz : bEff ≠ 0 := fun h0 => hnb_ne (by
            have hbz : bVal = 0 := by simp only [bEff] at h0; split at h0 <;> omega
            rw [hnb_eq, hbz]; simp [limbLenNat])
          have heq_sign : (if aVal < 0 then 1#64 else 0#64) =
              (if bEff < 0 then 1#64 else 0#64) := by simpa using hc
          have hs := l2e_int_add_same_sign ha_nz hb_nz rfl rfl heq_sign
          have hmax_lt : max na nb + 1 < 2 ^ 60 := by
            unfold mpzMaxLimbs at hna_max hnb_max; omega
          exact addsub_add_call_ret hAdd hIntFromLimbs ha_nz hsA'_len hsA'_val hsB'_len hbeff_val
            hsOut_le hmax_lt hs.1 hs.2.2 (by by_cases h : aVal < 0 <;> simp [h])
            hz_meta.1 hz_meta.2 hwf_b hm hk_eff
      · tactic =>
          have hna_ne : ¬BitVec.ofNat 64 na = 0#64 := by
            simpa using ‹¬BitVec.ofNat 64 na = 0#64›
          have hnb_ne : ¬BitVec.ofNat 64 nb = 0#64 := by
            simpa using ‹¬BitVec.ofNat 64 nb = 0#64›
          have ha_nz : aVal ≠ 0 := fun h0 => hna_ne (by rw [hna_eq, h0]; simp [limbLenNat])
          have hb_nz : bEff ≠ 0 := fun h0 => hnb_ne (by
            have hbz : bVal = 0 := by simp only [bEff] at h0; split at h0 <;> omega
            rw [hnb_eq, hbz]; simp [limbLenNat])
          have hne_sign : (if aVal < 0 then 1#64 else 0#64) ≠
              (if bEff < 0 then 1#64 else 0#64) := by simpa using hc
          exact addsub_opp_bn_cmp_branch_wp hCmp hSub hIntFromLimbs hna_lt hnb_lt ha_nz hb_nz
            hsA'_len hsA'_val hsB'_len hbeff_val hsOut_le hne_sign hz_meta.1 hz_meta.2 hwf_b hm
            hk_eff
  · intro J hJ
    sym =>
      fsteps_nogrp
      · tactic =>
          have hop5 : op.toNat = 5 := by rw [‹op = 5#64›]; decide
          have hnb_gt : (0#64 : BitVec 64) < BitVec.ofNat 64 nb := by simpa using hc
          have hnb_nz : nb ≠ 0 := by
            intro h0; rw [h0] at hnb_gt; simp at hnb_gt
          have hbnz : bVal ≠ 0 := fun h0 => hnb_nz (by rw [hnb_eq, h0]; simp [limbLenNat])
          have hneg5 : 1#64 - (if bVal < 0 then 1#64 else 0#64) =
              (if bEff < 0 then 1#64 else 0#64) := by
            simp only [bEff, hop5]; simp [l2e_negB_eff_op5_pos hbnz]
          exact ⟨Prod.ext (by simpa using hneg5) rfl, rfl⟩
      · tactic =>
          have hop5 : op.toNat = 5 := by rw [‹op = 5#64›]; decide
          have hnb_le0 : ¬((0#64 : BitVec 64) < BitVec.ofNat 64 nb) := by simpa using hc
          have hnb0 : nb = 0 := by
            rw [BitVec.lt_def] at hnb_le0
            simp only [BitVec.toNat_ofNat, Nat.zero_mod,
              Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hnb_max; omega : nb < 2 ^ 64)] at hnb_le0
            omega
          have hbz : bVal = 0 := by
            by_cases hb0 : bVal = 0
            · exact hb0
            · have := limbLenNat_pos_iff.mpr (Int.natAbs_pos.mpr hb0); omega
          have hneg5 : (if bVal < 0 then 1#64 else 0#64) =
              (if bEff < 0 then 1#64 else 0#64) := by
            simp only [bEff, hop5]; simp [l2e_negB_eff_op5_zero hbz]
          exact ⟨Prod.ext hneg5 rfl, rfl⟩
      · tactic =>
          have hne5 : op ≠ 5#64 := ‹_›
          have hop_ne5 : op.toNat ≠ 5 := fun h5 => hne5 (by
            rcases op with ⟨⟨opn, hlt⟩⟩; simp only [BitVec.toNat] at h5; subst h5; rfl)
          have hop4 : op.toNat = 4 := by
            have hmem : op.toNat = 4 ∨ op.toNat = 5 := by simpa using hop45
            rcases hmem with h4 | h5
            · exact h4
            · exact absurd h5 hop_ne5
          have hbpos : bEff = bVal := by simp [bEff, hop4]
          exact ⟨Prod.ext (by simp [hbpos]) rfl, rfl⟩

public theorem lcnf_int_addsub_cmp_wp (Γ : Env)
    (hIntLen : Γ.Has "bn_int_len" bnIntLenSpec)
    (hReqScr : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoadInt : Γ.Has "bn_load_int" bnLoadIntSpec)
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    (hAdd : Γ.Has "bn_add" bnAddSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) :
    ∀ xs m Q X, lcnfIntAddSubCmpSpec xs m Q X → Func.wp Γ lcnf_int_addsub_cmp.body xs m Q X := by
  unfold lcnfIntAddSubCmpSpec Func.wp
  rintro ⟨rt, op, a, b, ⟨⟩⟩ m Q X
    ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, haRep, hbRep, hscrLen, hop, hopAdd, hm, hk⟩
  have hna_max : limbLenNat aVal.natAbs ≤ mpzMaxLimbs := l2e_intRep_limbLen_le haRep
  have hnb_max : limbLenNat bVal.natAbs ≤ mpzMaxLimbs := l2e_intRep_limbLen_le hbRep
  have hna_lt : limbLenNat aVal.natAbs ≤ 33554429 := hna_max
  have hnb_lt : limbLenNat bVal.natAbs ≤ 33554429 := hnb_max
  have hscr_lt : scrLimbs.length < 2 ^ 64 := hwf.2.2.2.2.1
  have hm1 : (lcnfHeap objs ⋆ (bigNumRtInv rt st scr scrLimbs ⋆ R)) m := by framecalc
  dsimp only [lcnf_int_addsub_cmp]
  apply l2e_int_bn_int_len_call_wp hIntLen haRep hm1
  apply l2e_int_bn_int_len_call_wp hIntLen hbRep hm1
  let na := limbLenNat aVal.natAbs
  let nb := limbLenNat bVal.natAbs
  apply wp_join_group (fun _ _ => False)
  · intro _ _ _ hF; exact False.elim hF
  · intro _ _
    sym =>
      fsteps_nogrp
      · tactic =>
          apply wp_join_group (fun xs m' => xs = (BitVec.ofNat 64 (max na nb), ()) ∧ m' = m)
          · intro _ xs m_j ⟨hxs, hm_eq⟩
            cases hxs
            subst m_j
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hmReq : (cell64 (rt + 33672#64) scr ⋆
                      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                      (rtC0Inv rt st ⋆ array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R)) m := by
                    unfold bigNumRtInv at hm; framecalc
                  have hneed_eq : BitVec.ofNat 64 na + BitVec.ofNat 64 nb +
                      BitVec.ofNat 64 (max na nb) + 1#64 =
                      BitVec.ofNat 64 (na + nb + max na nb + 1) := by
                    apply BitVec.eq_of_toNat_eq
                    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                    omega
                  have hneed_le : (BitVec.ofNat 64 na + BitVec.ofNat 64 nb +
                      BitVec.ofNat 64 (max na nb) + 1#64).toNat ≤ scrLimbs.length := by
                    rw [hneed_eq, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : na + nb + max na nb + 1 < 2 ^ 64)]
                    exact hscrLen
                  apply l2e_int_bn_require_scratch_call_wp hReqScr hwf hneed_le hmReq
                  let sA := scrLimbs.take na
                  let sB := (scrLimbs.drop na).take nb
                  let sOut := scrLimbs.drop (na + nb)
                  have hsA_len : sA.length = na := by simp [sA]; omega
                  have hsB_len : sB.length = nb := by simp [sB]; omega
                  have hsOut_len : sOut.length = scrLimbs.length - (na + nb) := by simp [sOut]
                  have hsplit := array64_split3 scr scrLimbs na nb (by omega)
                  have hmLoad : (lcnfHeap objs ⋆ array64 scr sA ⋆
                      (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                       cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                       array64 (scr + BitVec.ofNat 64 (8 * na)) sB ⋆
                       array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆ R)) m := by
                    unfold bigNumRtInv at hm
                    rw [hsplit] at hm
                    framecalc
                  have hbufB : scr + (8 : BitVec 64) * BitVec.ofNat 64 na =
                      scr + BitVec.ofNat 64 (8 * na) :=
                    l2e_bv64_mul8_add (by omega : na < 2 ^ 60)
                  have hbufOut : scr + (8 : BitVec 64) *
                        (BitVec.ofNat 64 na + BitVec.ofNat 64 nb) =
                      scr + BitVec.ofNat 64 (8 * (na + nb)) := by
                    have hadd : BitVec.ofNat 64 na + BitVec.ofNat 64 nb =
                        BitVec.ofNat 64 (na + nb) := by
                      apply BitVec.eq_of_toNat_eq
                      simp [Nat.mod_eq_of_lt (by omega : na + nb < 2 ^ 64)]
                    rw [hadd]
                    exact l2e_bv64_mul8_add (by omega : na + nb < 2 ^ 60)
                  sym =>
                    fsteps_nogrp
                    · tactic =>
                        apply l2e_int_bn_load_int_call_wp hLoadInt haRep hsA_len hmLoad
                        intro sA' m2 hsA'_len hsA'_val hm2'
                        have hmLoadB : (lcnfHeap objs ⋆
                            array64 (scr + (8 : BitVec 64) * BitVec.ofNat 64 na) sB ⋆
                            (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                             cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
                             array64 scr sA' ⋆
                             array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆ R)) m2 := by
                          rw [hbufB]; framecalc
                        apply l2e_int_bn_load_int_call_wp hLoadInt hbRep hsB_len hmLoadB
                        intro sB' m3 hsB'_len hsB'_val hm3'
                        have ⟨hlenA, hnegA⟩ := l2e_info_lshr1_and1 (len := na)
                          (negBit := if aVal < 0 then 1#64 else 0#64) (by omega)
                          (by by_cases h : aVal < 0 <;> simp [h])
                        have ⟨hlenB, hnegB⟩ := l2e_info_lshr1_and1 (len := nb)
                          (negBit := if bVal < 0 then 1#64 else 0#64) (by omega)
                          (by by_cases h : bVal < 0 <;> simp [h])
                        sym =>
                          fsteps_nogrp
                          · tactic =>
                              have hbufB_u : scr + (8 : BitVec 64) *
                                    BitVec.ofNat 64 (limbLenNat aVal.natAbs) =
                                  scr + BitVec.ofNat 64 (8 * na) := hbufB
                              have hbufOut_u : scr + (8 : BitVec 64) *
                                    (BitVec.ofNat 64 (limbLenNat aVal.natAbs) +
                                     BitVec.ofNat 64 (limbLenNat bVal.natAbs)) =
                                  scr + BitVec.ofNat 64 (8 * (na + nb)) := hbufOut
                              rw [hlenA, hnegA, hlenB, hnegB, hbufB_u, hbufOut_u]
                              dsimp only []
                              let R_meta := cell64 (rt + 33672#64) scr ⋆
                                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R
                              have hm3_canon : (rtC0Inv rt st ⋆ array64 scr sA' ⋆
                                  array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
                                  array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
                                  lcnfHeap objs ⋆ R_meta) m3 := by
                                dsimp only [R_meta]; framecalc
                              apply wp_join_group (fun _ m' => op.toNat ∈ [4, 5] ∧ m' = m3)
                              · intro _ _ m4 ⟨hop45, hm4⟩
                                subst m4
                                refine addsub_arith_branch_wp hIntFromLimbs hAdd hSub hCmp hna_max
                                  hnb_max hsA'_len hsA'_val hsB'_len hsB'_val (by omega) rfl rfl
                                  hwf.1 hop45 (hopAdd hop45) hm3_canon ?_
                                intro res st' objs' sOut' m' hpm hrem hb' hrep' hpres' hsOut' hm'
                                have hsum_op : (if op.toNat = 4 then
                                      intRep res (aVal + bVal) objs' ∧ ∀ o ∈ objs, o ∈ objs'
                                    else if op.toNat = 5 then
                                      intRep res (aVal - bVal) objs' ∧ ∀ o ∈ objs, o ∈ objs'
                                    else if op.toNat = 10 then
                                      (res = if aVal = bVal then 1#64 else 0#64) ∧ objs' = objs
                                    else if op.toNat = 11 then
                                      (res = if aVal < bVal then 1#64 else 0#64) ∧ objs' = objs
                                    else (res = if aVal ≤ bVal then 1#64 else 0#64) ∧
                                      objs' = objs) := by
                                  have h45 : op.toNat = 4 ∨ op.toNat = 5 := by simpa using hop45
                                  rcases h45 with h4 | h5
                                  · simp only [h4, ↓reduceIte] at hrep' ⊢; exact ⟨hrep', hpres'⟩
                                  · simp only [h5, show (5 = 4) = false by decide,
                                      Bool.false_eq_true, ↓reduceIte] at hrep' ⊢
                                    exact ⟨hrep', hpres'⟩
                                exact addsub_finish_hk (sOut' := sOut') hwf hk hsA'_len hsB'_len
                                  (by simp [List.length_append, hsA'_len, hsB'_len,
                                      hsOut', hsOut_len]; omega)
                                  hpm hrem hb' hsum_op
                                  (by dsimp only [R_meta] at hm'; framecalc)
                              · intro _ _
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have h4 : op = 4#64 := by simpa using hc
                                      have : op.toNat = 4 := by rw [h4]; decide
                                      exact ⟨by simp [this], rfl⟩
                                  · tactic =>
                                      have h5 : op = 5#64 := by simpa using hc
                                      have : op.toNat = 5 := by rw [h5]; decide
                                      exact ⟨by simp [this], rfl⟩
                                  · tactic =>
                                      have hne4 : op ≠ 4#64 := ‹_›
                                      have hne5 : op ≠ 5#64 := ‹_›
                                      have hop4 : op.toNat ≠ 4 := fun h4 => hne4 (by
                                        rcases op with ⟨⟨opn, hlt⟩⟩
                                        simp only [BitVec.toNat] at h4; subst h4; rfl)
                                      have hop5 : op.toNat ≠ 5 := fun h5 => hne5 (by
                                        rcases op with ⟨⟨opn, hlt⟩⟩
                                        simp only [BitVec.toNat] at h5; subst h5; rfl)
                                      have hmCmp : (array64 scr sA' ⋆
                                          array64 (scr + BitVec.ofNat 64 (8 * na)) sB' ⋆
                                          (rtC0Inv rt st ⋆
                                           array64 (scr + BitVec.ofNat 64 (8 * (na + nb))) sOut ⋆
                                           lcnfHeap objs ⋆ R_meta)) m3 := by
                                        framecalc using hm3_canon
                                      apply addsub_cmp_eval_branch_wp hCmp (by omega) (by omega)
                                        hsA'_len hsA'_val hsB'_len hsB'_val hmCmp
                                      intro res hres
                                      refine addsub_finish_hk (sOut' := sOut) hwf hk hsA'_len
                                        hsB'_len (by simp [List.length_append, hsA'_len,
                                          hsB'_len, hsOut_len]; omega)
                                        (preservesMeta_refl st) (Nat.le_refl _) hwf.1 ?_
                                        (by dsimp only [R_meta] at hm3_canon
                                            framecalc using hm3_canon)
                                      simp only [hop4, hop5, ↓reduceIte]
                                      by_cases h10 : op.toNat = 10
                                      · simp only [h10, ↓reduceIte] at hres ⊢
                                        exact ⟨hres, trivial⟩
                                      · by_cases h11 : op.toNat = 11
                                        · simp only [h11, ↓reduceIte] at hres ⊢
                                          exact ⟨hres, trivial⟩
                                        · simp only [h10, h11, ↓reduceIte] at hres ⊢
                                          exact ⟨hres, trivial⟩
          · intro _ _
            sym =>
              fsteps_nogrp <;>
                tactic =>
                  refine ⟨Prod.ext (congrArg (BitVec.ofNat 64) ?_) rfl, rfl⟩
                  rw [Nat.mod_eq_of_lt (by omega : na < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64)] at hc
                  rw [Nat.max_def]; split <;> omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
