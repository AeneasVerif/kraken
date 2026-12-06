/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_gcd
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# FrameCalc WP Proof for `bn_nat_gcd` (`Runtime.Proofs.BigNum.bn_nat_gcd`)

Migrated `Γ`-parametric proof of `bn_nat_gcd` against `bnNatGcdSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem bn_nat_gcd_swap_step {Γ : Env} (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {Q : Post [i64]} {X : XPost} (J : Cont [i64, i64])
    (bufA bufB bufR curNaBV curNbBV : BitVec 64) (aCur bCur maxn rLen : Nat)
    (sA sB sR : List (BitVec 64)) (R_swap : Mem 64 → Prop) (mL : Mem 64)
    (hna_le : limbLenNat aCur ≤ maxn) (hnb_le : limbLenNat bCur ≤ maxn)
    (hcurNa_to : curNaBV.toNat = limbLenNat aCur)
    (hcurNb_to : curNbBV.toNat = limbLenNat bCur) (hrLen_ge : maxn ≤ rLen)
    (hsA : sA.length = maxn) (hsB : sB.length = maxn) (hsR : sR.length = rLen)
    (ha_val : limbsVal (sA.take (limbLenNat aCur)) = aCur)
    (hb_val : limbsVal (sB.take (limbLenNat bCur)) = bCur)
    (hmL : (array64 bufA sA ⋆ array64 bufB sB ⋆ array64 bufR sR ⋆ R_swap) mL)
    (hJ : ∀ (sA2 sB3 sR1 : List (BitVec 64)) (mL3 : Mem 64),
      sA2.length = maxn → sB3.length = maxn → sR1.length = rLen →
      limbsVal (sA2.take (limbLenNat bCur)) = bCur →
      limbsVal (sB3.take (limbLenNat aCur)) = aCur →
      (array64 bufA sA2 ⋆ array64 bufB sB3 ⋆ array64 bufR sR1 ⋆ R_swap) mL3 →
      J (curNbBV, curNaBV, ()) mL3) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var bufR, Arg.var bufA, Arg.var curNaBV, ()) fun _ =>
        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var bufA, Arg.var bufB, Arg.var curNbBV, ()) fun _ =>
          Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
            (Arg.var bufB, Arg.var bufR, Arg.var curNaBV, ()) fun _ =>
            Expr.jump J (Arg.var curNbBV, Arg.var curNaBV, ())) mL := by
  apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sR) (srcXs := sA)
    (by rw [hcurNa_to]; omega) (by rw [hcurNa_to]; omega) (by framecalc using hmL)
  intro mL1 hmL1
  let sR1 := sA.take curNaBV.toNat ++ sR.drop curNaBV.toNat
  have hsR1_len : sR1.length = rLen := by dsimp [sR1]; simp [hsA, hsR, hcurNa_to]; omega
  have hsR1_val : limbsVal (sR1.take (limbLenNat aCur)) = aCur :=
    limbsVal_take_append_prefix hcurNa_to (by omega) ha_val
  have hm_cp2 : (array64 bufA sA ⋆ array64 bufB sB ⋆ (array64 bufR sR1 ⋆ R_swap)) mL1 := by
    dsimp only [sR1]; framecalc using hmL1
  apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sA) (srcXs := sB)
    (by rw [hcurNb_to]; omega) (by rw [hcurNb_to]; omega) hm_cp2
  intro mL2 hmL2
  let sA2 := sB.take curNbBV.toNat ++ sA.drop curNbBV.toNat
  have hsA2_len : sA2.length = maxn := by dsimp [sA2]; simp [hsB, hsA, hcurNb_to]; omega
  have hsA2_val : limbsVal (sA2.take (limbLenNat bCur)) = bCur :=
    limbsVal_take_append_prefix hcurNb_to (by omega) hb_val
  have hm_cp3 : (array64 bufB sB ⋆ array64 bufR sR1 ⋆ (array64 bufA sA2 ⋆ R_swap)) mL2 := by
    dsimp only [sA2]; framecalc using hmL2
  apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sB) (srcXs := sR1)
    (by rw [hcurNa_to]; omega) (by rw [hcurNa_to]; omega) hm_cp3
  intro mL3 hmL3
  let sB3 := sR1.take curNaBV.toNat ++ sB.drop curNaBV.toNat
  have hsB3_len : sB3.length = maxn := by dsimp [sB3]; simp [hsR1_len, hsB, hcurNa_to]; omega
  have hsB3_val : limbsVal (sB3.take (limbLenNat aCur)) = aCur :=
    limbsVal_take_append_prefix hcurNa_to (by omega) hsR1_val
  rw [wp_jump]
  exact hJ sA2 sB3 sR1 mL3 hsA2_len hsB3_len hsR1_len hsA2_val hsB3_val
    (by dsimp only [sB3]; framecalc using hmL3)

private theorem bn_nat_gcd_div_step {Γ : Env}
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {Q : Post [i64]} {X : XPost} (J : Cont [i64, i64])
    (bufA bufB bufQ bufR curNaBV curNbBV : BitVec 64) (aCur bCur maxn rLen : Nat)
    (sA sB sQ sR : List (BitVec 64)) (R_loop : Mem 64 → Prop) (mL : Mem 64)
    (hbCur_pos : 0 < bCur) (hna_le : limbLenNat aCur ≤ maxn) (hnb_le : limbLenNat bCur ≤ maxn)
    (hnb_pos' : 0 < limbLenNat bCur) (hna_pos' : 0 < limbLenNat aCur)
    (hcurNa_to : curNaBV.toNat = limbLenNat aCur)
    (hcurNb_to : curNbBV.toNat = limbLenNat bCur)
    (hmax64 : maxn < 2 ^ 64) (hrLen_ge : maxn ≤ rLen)
    (hsA : sA.length = maxn) (hsB : sB.length = maxn)
    (hsQ : sQ.length = maxn) (hsR : sR.length = rLen)
    (ha_val : limbsVal (sA.take (limbLenNat aCur)) = aCur)
    (hb_val : limbsVal (sB.take (limbLenNat bCur)) = bCur)
    (hmL : (array64 bufA sA ⋆ array64 bufB sB ⋆ array64 bufQ sQ ⋆ array64 bufR sR ⋆ R_loop) mL)
    (hJ : ∀ (sA2 sB3 sQ1 sR1 : List (BitVec 64)) (mL3 : Mem 64),
      limbLenNat (aCur % bCur) ≤ maxn → sA2.length = maxn → sB3.length = maxn →
      sQ1.length = maxn → sR1.length = rLen → limbsVal (sA2.take (limbLenNat bCur)) = bCur →
      limbsVal (sB3.take (limbLenNat (aCur % bCur))) = aCur % bCur →
      (array64 bufA sA2 ⋆ array64 bufB sB3 ⋆ array64 bufQ sQ1 ⋆ array64 bufR sR1 ⋆ R_loop) mL3 →
      J (curNbBV, BitVec.ofNat 64 (limbLenNat (aCur % bCur)), ()) mL3) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
        (Arg.var bufA, Arg.var curNaBV, Arg.var bufB, Arg.var curNbBV, Arg.var bufQ, Arg.var bufR,
          ())
        fun _ =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (Arg.var bufR, Arg.var curNbBV, ())
          fun p =>
          Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
            (Arg.var bufA, Arg.var bufB, Arg.var curNbBV, ()) fun _ =>
            Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
              (Arg.var bufB, Arg.var bufR, Arg.var p.fst, ()) fun _ =>
              Expr.jump J (Arg.var curNbBV, Arg.var p.fst, ())) mL := by
  have hb_last_nz : sB[curNbBV.toNat - 1]! ≠ 0#64 := by
    rw [hcurNb_to]; exact limb_last_nonzero_of_limbLenNat (by omega) hnb_pos' (by rw [hb_val])
  apply bn_divmod_call_wp Γ hDivMod (aXs := sA) (bXs := sB) (qXs := sQ) (rXs := sR)
    (by rw [hcurNa_to]; exact hna_pos') (by rw [hcurNb_to]; exact hnb_pos')
    (by rw [hcurNa_to]; omega) (by rw [hcurNb_to]; omega) (by rw [hcurNa_to]; omega)
    (by rw [hcurNb_to]; omega) hb_last_nz hmL
  intro sQ1 sR1 mL1 hsQ1_len hsR1_len _ hrem_val hmL1
  rw [hcurNa_to, hcurNb_to, ha_val, hb_val] at hrem_val
  apply bn_trim_call_wp Γ hTrim (xs := sR1) (by rw [hcurNb_to]; omega) (by framecalc using hmL1)
  dsimp only
  have htl_rem : trimLenLoop sR1 curNbBV.toNat = limbLenNat (aCur % bCur) := by
    rw [← hrem_val, ← hcurNb_to]
    exact (limbLenNat_trimLenLoop (xs := sR1) (n := curNbBV.toNat) (by omega)).symm
  rw [htl_rem]
  have hrem_ll_le : limbLenNat (aCur % bCur) ≤ maxn :=
    Nat.le_trans (limbLenNat_mono (Nat.le_of_lt (Nat.mod_lt aCur hbCur_pos))) hnb_le
  have hrem_ll_to : (BitVec.ofNat 64 (limbLenNat (aCur % bCur))).toNat =
      limbLenNat (aCur % bCur) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : limbLenNat (aCur % bCur) < 2 ^ 64)]
  have hrem_take : limbsVal (sR1.take (limbLenNat (aCur % bCur))) = aCur % bCur := by
    rw [← htl_rem, ← hrem_val, ← hcurNb_to]; exact limbsVal_trimLenLoop sR1 curNbBV.toNat (by omega)
  apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sA) (srcXs := sB)
    (by rw [hcurNb_to]; omega) (by rw [hcurNb_to]; omega) (by framecalc using hmL1)
  intro mL2 hmL2
  let sA2 := sB.take curNbBV.toNat ++ sA.drop curNbBV.toNat
  have hsA2_len : sA2.length = maxn := by dsimp [sA2]; simp [hsB, hsA, hcurNb_to]; omega
  have hsA2_val : limbsVal (sA2.take (limbLenNat bCur)) = bCur :=
    limbsVal_take_append_prefix hcurNb_to (by omega) hb_val
  have hm_cp2 : (array64 bufB sB ⋆ array64 bufR sR1 ⋆ (array64 bufA sA2 ⋆ array64 bufQ sQ1 ⋆
      R_loop)) mL2 := by dsimp only [sA2]; framecalc using hmL2
  apply l2c_bn_copy_call_wp Γ hCopy (dstXs := sB) (srcXs := sR1)
    (by rw [hrem_ll_to]; omega) (by rw [hrem_ll_to]; omega) hm_cp2
  intro mL3 hmL3
  let sB3 := sR1.take (BitVec.ofNat 64 (limbLenNat (aCur % bCur))).toNat ++
    sB.drop (BitVec.ofNat 64 (limbLenNat (aCur % bCur))).toNat
  have hsB3_len : sB3.length = maxn := by
    dsimp [sB3]; simp [hsR1_len, hsR, hsB, hrem_ll_to]; omega
  have hsB3_val : limbsVal (sB3.take (limbLenNat (aCur % bCur))) = aCur % bCur :=
    limbsVal_take_append_prefix hrem_ll_to (by omega) hrem_take
  rw [wp_jump]
  exact hJ sA2 sB3 sQ1 sR1 mL3 hrem_ll_le hsA2_len hsB3_len (by omega) (by omega)
    hsA2_val hsB3_val (by dsimp only [sB3]; framecalc using hmL3)

private theorem bn_nat_gcd_single_wp {Γ : Env}
    (hReq : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    {rt x : BitVec 64} {aVal bVal xVal : Nat}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)} {objs : List LcnfObj}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : BigNumRtWf rt st scr scrLimbs) (hx : natRep x xVal objs)
    (hx_scr : limbLenNat xVal ≤ scrLimbs.length)
    (hx_alloc : 2 ^ 63 ≤ xVal → canAllocBytes st (16 + 8 * limbLenNat xVal))
    (hx_gcd : Nat.gcd aVal bVal = xVal)
    (hm : (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m)
    (hpost : ∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natRep res (Nat.gcd aVal bVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch"
        (Arg.var rt, Arg.var (BitVec.ofNat 64 (limbLenNat xVal)), ()) fun p =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "bn_load_nat"
          (Arg.var x, Arg.var p.fst, ()) fun p_8 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
            (Arg.var rt, Arg.var p.fst, Arg.var p_8.fst, ()) fun p => Expr.ret (Arg.var p.fst, ()))
      m := by
  let nx := limbLenNat xVal
  have hnx_max : nx ≤ mpzMaxLimbs := limbLenNat_le_max_of_natRep hx
  have hnx_lt : nx < 2 ^ 64 := by unfold mpzMaxLimbs at hnx_max; omega
  have hnx_mod : (BitVec.ofNat 64 nx).toNat = nx := Nat.mod_eq_of_lt hnx_lt
  rcases hwf with ⟨h48, hrtb, hscr0, hscrm, hlen64, hscr64⟩
  unfold bigNumRtInv at hm
  have hnx_req : (BitVec.ofNat 64 (limbLenNat xVal)).toNat ≤
      (BitVec.ofNat 64 scrLimbs.length).toNat := by
    rw [show limbLenNat xVal = nx from rfl, hnx_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
    exact hx_scr
  apply bn_require_scratch_call_wp Γ hReq hscr0 hnx_req (by framecalc using hm)
  dsimp only
  apply bn_load_nat_call_wp Γ hLoad (dstXs := scrLimbs) hx hx_scr (by framecalc using hm)
  intro scrLimbs' m' hlen' hval' _ hm'; dsimp only
  apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := scrLimbs') (objs := objs)
    (by rw [hnx_mod]; omega) (by rw [hnx_mod]; exact hnx_max) h48
    (fun hge => by
      have htl := limbLenNat_trimLenLoop (xs := scrLimbs') (n := nx) (by omega)
      rw [hnx_mod, hval'] at hge; rw [hval'] at htl; rw [hnx_mod]
      change _ ∨ _; rw [← htl]; exact hx_alloc hge)
    (by framecalc using hm')
  intro res st' objs'' m'' hmeta hrem hb' hrep' hsmall hbig hm''
  rw [wp_ret]; rw [hnx_mod, hval'] at hrep' hsmall hbig
  have hwf' := BigNumRtWf.with_state_len ⟨h48, hrtb, hscr0, hscrm, hlen64, hscr64⟩ hb' hlen'
  have hm''_fin : (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs'' ⋆ R) m'' := by
    unfold bigNumRtInv; rw [hlen']; framecalc using hm''
  exact hpost res st' scrLimbs' objs'' m'' hmeta hrem hwf'
    (by simpa [hx_gcd] using hrep') (objs_mem_of_from_limbs hsmall hbig) hm''_fin

public theorem bn_nat_gcd_wp (Γ : Env)
    (hLen : Γ.Has "bn_nat_len" bnNatLenSpec)
    (hReq : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    (hLoad : Γ.Has "bn_load_nat" bnLoadNatSpec)
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFrom : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec)
    (xs : Tup Val [i64, i64, i64]) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (hspec : bnNatGcdSpec xs m Q X) :
    Func.wp Γ bn_nat_gcd.body xs m Q X := by
  rcases xs with ⟨rt, a, b, ⟨⟩⟩
  rcases hspec with ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, hna, hnb, hgcd, hm, hpost⟩
  have h48 : st.Bounded48 := hwf.1
  have hscr0 : scr ≠ 0#64 := hwf.2.2.1
  have hlen64 : scrLimbs.length < 2 ^ 64 := hwf.2.2.2.2.1
  unfold Func.wp bn_nat_gcd bn_nat_gcd_body; dsimp only
  let na := limbLenNat aVal; let nb := limbLenNat bVal
  have hna_max : na ≤ 33554429 := show na ≤ mpzMaxLimbs from limbLenNat_le_max_of_natRep hna
  have hnb_max : nb ≤ 33554429 := show nb ≤ mpzMaxLimbs from limbLenNat_le_max_of_natRep hnb
  apply bn_nat_len_call_wp Γ hLen hna (by framecalc using hm)
  apply bn_nat_len_call_wp Γ hLen hnb (by framecalc using hm)
  apply wp_join_group (fun _ _ => False)
  · rintro _ _ _ hF; exact hF.elim
  · intro _ _; c0_hstraight
    refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false (by decide) (by omega) hna_max) ?_; c0_hstraight
    refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false (by decide) (by omega) hnb_max) ?_
    let NonBothZero : Tup Val [] → Mem 64 → Prop := fun _ mG =>
      ¬ (aVal = 0 ∧ bVal = 0) ∧ (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) mG
    apply wp_join_group NonBothZero
    · rintro _ ⟨⟩ mG ⟨hnot00, hmG⟩; c0_hstraight
      by_cases ha0 : aVal = 0
      · have hna0 : na = 0 := by dsimp [na]; rw [ha0, limbLenNat_zero]
        have hb0 : bVal ≠ 0 := fun hb => hnot00 ⟨ha0, hb⟩
        have hgcd_b : nb ≤ scrLimbs.length ∧ (2 ^ 63 ≤ bVal →
            canAllocBytes st (16 + 8 * nb)) := by
          rcases hgcd with ⟨_, hb_eq⟩ | ⟨_, _, h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd hb_eq hb0
          · exact ⟨h1, h2⟩
          · exact absurd ha0 h1
          · exact absurd ha0 h1
        refine l2c_wp_jnz_true Γ (by simp [na, hna0]) ?_
        exact bn_nat_gcd_single_wp hReq hLoad hFrom hwf hnb hgcd_b.1 hgcd_b.2
          (by rw [ha0, Nat.gcd_zero_left]) hmG hpost
      · have hna_pos : 0 < na := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero ha0)
        refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hna_pos) ?_; c0_hstraight
        by_cases hb0 : bVal = 0
        · have hnb0 : nb = 0 := by dsimp [nb]; rw [hb0, limbLenNat_zero]
          have hgcd_a : na ≤ scrLimbs.length ∧ (2 ^ 63 ≤ aVal →
              canAllocBytes st (16 + 8 * na)) := by
            rcases hgcd with ⟨ha_eq, _⟩ | ⟨h1, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, h2, _⟩
            · exact absurd ha_eq ha0
            · exact absurd h1 ha0
            · exact ⟨h1, h2⟩
            · exact absurd hb0 h2
          refine l2c_wp_jnz_true Γ (by simp [nb, hnb0]) ?_
          exact bn_nat_gcd_single_wp hReq hLoad hFrom hwf hna hgcd_a.1 hgcd_a.2
            (by rw [hb0, Nat.gcd_zero_right]) hmG hpost
        · have hnb_pos : 0 < nb := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hb0)
          have hgcd_ab : 4 * max na nb ≤ scrLimbs.length ∧
              (2 ^ 63 ≤ aVal.gcd bVal →
                canAllocBytes st (16 + 8 * limbLenNat (aVal.gcd bVal))) := by
            rcases hgcd with ⟨ha_eq, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h1, h2⟩
            · exact absurd ha_eq ha0
            · exact absurd h1 ha0
            · exact absurd h2 hb0
            · exact ⟨h1, h2⟩
          have h4max := hgcd_ab.1; have hg_alloc := hgcd_ab.2
          refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hnb_pos) ?_
          let maxn := max na nb
          have hmaxn_pos : 0 < maxn := Nat.lt_of_lt_of_le hna_pos (Nat.le_max_left na nb)
          have hmaxn_max : maxn ≤ mpzMaxLimbs := Nat.max_le.mpr ⟨hna_max, hnb_max⟩
          have hmaxn_lt : maxn < 2 ^ 64 := by omega
          let MaxJoin : Tup Val [i64] → Mem 64 → Prop := fun y mJ =>
            y.1 = BitVec.ofNat 64 maxn ∧ mJ = mG
          apply wp_join_group MaxJoin
          · rintro _ ⟨maxnBV, ⟨⟩⟩ mJ ⟨hmaxBV, rfl⟩
            dsimp only at hmaxBV ⊢; rw [hmaxBV]; c0_hstraight
            unfold bigNumRtInv at hmG
            apply bn_require_scratch_call_wp Γ hReq
              (cap := BitVec.ofNat 64 scrLimbs.length) hscr0
              (by rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 by decide,
                BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64,
                Nat.mod_eq_of_lt hmaxn_lt,
                Nat.mod_eq_of_lt (show 4 * maxn < 2 ^ 64 by omega)]; exact h4max)
              (by framecalc using hmG)
            c0_hstraight
            let bufA := scr; let bufB := scr + 8#64 * BitVec.ofNat 64 maxn
            let bufQ := scr + 16#64 * BitVec.ofNat 64 maxn
            let bufR := scr + 24#64 * BitVec.ofNat 64 maxn
            have hbufB : bufB = scr + BitVec.ofNat 64 (8 * maxn) := by
              simpa [bufB, Nat.one_mul] using bv64_mul_off_eq scr 8 maxn 1 hmaxn_lt rfl
            have hbufQ : bufQ = scr + BitVec.ofNat 64 (8 * (maxn + maxn)) := by
              simpa [bufQ, show 2 * maxn = maxn + maxn by omega] using
                bv64_mul_off_eq scr 16 maxn 2 hmaxn_lt rfl
            have hbufR : bufR = scr + BitVec.ofNat 64 (8 * (maxn + maxn + maxn)) := by
              simpa [bufR, show 3 * maxn = maxn + maxn + maxn by omega] using
                bv64_mul_off_eq scr 24 maxn 3 hmaxn_lt rfl
            have hsplit4 := array64_split4 scr scrLimbs maxn maxn maxn (by omega)
            let sA0 := scrLimbs.take maxn; let sB0 := (scrLimbs.drop maxn).take maxn
            let sQ0 := (scrLimbs.drop (maxn + maxn)).take maxn
            let sR0 := scrLimbs.drop (maxn + maxn + maxn)
            have hsA0 : sA0.length = maxn := by dsimp [sA0]; rw [List.length_take]; omega
            have hsB0 : sB0.length = maxn := by
              dsimp [sB0]; rw [List.length_take, List.length_drop]; omega
            have hsQ0 : sQ0.length = maxn := by
              dsimp [sQ0]; rw [List.length_take, List.length_drop]; omega
            have hsR0 : sR0.length = scrLimbs.length - 3 * maxn := by
              dsimp [sR0]; rw [List.length_drop]; omega
            let R_loop : Mem 64 → Prop :=
              rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ lcnfHeap objs ⋆ R
            have hm_lda : (lcnfHeap objs ⋆ array64 bufA sA0 ⋆
                (array64 bufB sB0 ⋆ array64 bufQ sQ0 ⋆ array64 bufR sR0 ⋆
                 (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R))) mJ := by
              rw [hsplit4, ← hbufB, ← hbufQ, ← hbufR] at hmG
              dsimp only [bufA, sA0, sB0, sQ0, sR0]; framecalc using hmG
            apply bn_load_nat_call_wp Γ hLoad (dstXs := sA0) hna (by omega) hm_lda
            intro sA1 mG1 hsA1_len hsA1_val _ hmG1
            have hm_ldb : (lcnfHeap objs ⋆ array64 bufB sB0 ⋆
                (array64 bufA sA1 ⋆ array64 bufQ sQ0 ⋆ array64 bufR sR0 ⋆
                 (rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
                  cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R))) mG1 := by
              framecalc using hmG1
            apply bn_load_nat_call_wp Γ hLoad (dstXs := sB0) hnb (by omega) hm_ldb
            intro sB1 mG2 hsB1_len hsB1_val _ hmG2
            let GcdInv : Tup Val [i64, i64] → Mem 64 → Prop := fun ys mL =>
              match ys with
              | (curNaBV, curNbBV, ()) =>
                ∃ aCur bCur sA sB sQ sR,
                  0 < aCur ∧ aCur.gcd bCur = aVal.gcd bVal ∧
                  curNaBV = BitVec.ofNat 64 (limbLenNat aCur) ∧
                  curNbBV = BitVec.ofNat 64 (limbLenNat bCur) ∧
                  limbLenNat aCur ≤ maxn ∧ limbLenNat bCur ≤ maxn ∧
                  sA.length = maxn ∧ sB.length = maxn ∧
                  sQ.length = maxn ∧ sR.length = scrLimbs.length - 3 * maxn ∧
                  limbsVal (sA.take (limbLenNat aCur)) = aCur ∧
                  limbsVal (sB.take (limbLenNat bCur)) = bCur ∧
                  (array64 bufA sA ⋆ array64 bufB sB ⋆
                   array64 bufQ sQ ⋆ array64 bufR sR ⋆ R_loop) mL
            let μ : Tup Val [i64, i64] → Mem 64 → Nat := fun ys mL =>
              readLimbsVal mL bufB ys.2.1.toNat
            apply wp_loop_inv GcdInv μ
            · intro J hJ; rw [wp_jump]; apply hJ
              refine ⟨aVal, bVal, sA1, sB1, sQ0, sR0, Nat.pos_of_ne_zero ha0, rfl, rfl, rfl,
                Nat.le_max_left na nb, Nat.le_max_right na nb, (by omega), (by omega), hsQ0,
                hsR0, hsA1_val, hsB1_val, ?_⟩
              dsimp [R_loop]; framecalc using hmG2
            · rintro J ⟨curNaBV, curNbBV, ⟨⟩⟩ mL hinv hrec; c0_hstraight; dsimp only
              rcases hinv with ⟨aCur, bCur, sA, sB, sQ, sR, haCur_pos, hgcd_eq,
                hna_eq, hnb_eq, hna_le, hnb_le, hsA, hsB, hsQ, hsR, ha_val, hb_val, hmL⟩
              have hcurNa_to : curNaBV.toNat = limbLenNat aCur := by
                rw [hna_eq, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : limbLenNat aCur < 2 ^ 64)]
              have hcurNb_to : curNbBV.toNat = limbLenNat bCur := by
                rw [hnb_eq, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : limbLenNat bCur < 2 ^ 64)]
              have hμ_eq : μ (curNaBV, curNbBV, ()) mL = bCur := by
                dsimp [μ]; rw [hcurNb_to]
                have hmL_b : (array64 bufB sB ⋆
                    (array64 bufA sA ⋆ array64 bufQ sQ ⋆ array64 bufR sR ⋆ R_loop)) mL := by
                  framecalc using hmL
                rw [readLimbsVal_eq_of_array64 hmL_b (by omega)]; exact hb_val
              by_cases hbCur0 : bCur = 0
              · have hnb0 : limbLenNat bCur = 0 := by rw [hbCur0, limbLenNat_zero]
                refine l2c_wp_jnz_false Γ (by rw [hnb_eq, hnb0]; decide) ?_
                have ha_gcd : aCur = aVal.gcd bVal := by
                  rw [← hgcd_eq, hbCur0, Nat.gcd_zero_right]
                have hm_from : (rtC0Inv rt st ⋆ array64 bufA sA ⋆ lcnfHeap objs ⋆
                    (array64 bufB sB ⋆ array64 bufQ sQ ⋆ array64 bufR sR ⋆
                     cell64 (rt + 33672#64) scr ⋆
                     cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ R)) mL := by
                  dsimp [R_loop] at hmL; framecalc using hmL
                have ha_take : limbsVal (sA.take curNaBV.toNat) = aVal.gcd bVal := by
                  rw [hcurNa_to, ha_val, ha_gcd]
                apply bn_nat_from_limbs_call_wp Γ hFrom (bufXs := sA) (objs := objs)
                  (by omega) (by omega) h48
                  (fun hge => by
                    have htl := limbLenNat_trimLenLoop (xs := sA) (n := curNaBV.toNat) (by omega)
                    rw [ha_take] at hge htl; change _ ∨ _; rw [← htl]; exact hg_alloc hge)
                  hm_from
                intro res st' objs' m' hmeta hrem hb' hrep_g hsmall hbig hm'
                rw [wp_ret]; rw [ha_take] at hrep_g hsmall hbig
                let scrLimbs' := sA ++ sB ++ sQ ++ sR
                have hlen_scr' : scrLimbs'.length = scrLimbs.length := by
                  dsimp [scrLimbs']; simp only [List.length_append, hsA, hsB, hsQ, hsR]; omega
                have hwf' := BigNumRtWf.with_state_len hwf hb' hlen_scr'
                have hjoin := array64_join4 scr sA sB sQ sR maxn maxn maxn hsA hsB hsQ
                have hm'_fin : (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' := by
                  unfold bigNumRtInv; rw [← hjoin, ← hbufB, ← hbufQ, ← hbufR, hlen_scr']
                  framecalc using hm'
                exact hpost res st' scrLimbs' objs' m' hmeta hrem hwf' hrep_g
                  (objs_mem_of_from_limbs hsmall hbig) hm'_fin
              · have hbCur_pos : 0 < bCur := Nat.pos_of_ne_zero hbCur0
                have hnb_pos' : 0 < limbLenNat bCur := limbLenNat_pos_iff.mpr hbCur_pos
                have hna_pos' : 0 < limbLenNat aCur := limbLenNat_pos_iff.mpr haCur_pos
                refine l2c_wp_jnz_true Γ (by
                  rw [hnb_eq]; exact bv64_ult_ofNat_true (by decide) (by omega) hnb_pos') ?_
                apply bn_cmp_call_wp Γ hCmp (aXs := sA) (bXs := sB)
                  (by omega) (by omega) (by framecalc using hmL)
                rw [hcurNa_to, hcurNb_to, ha_val, hb_val]; c0_hstraight; c0_hstep
                · have hlt_ab : aCur < bCur := Nat.lt_of_not_ge (fun hge => by
                    have hcmp_f : (cmpResult64 aCur bCur).slt 0#64 = false := by
                      unfold cmpResult64; simp [show ¬ aCur < bCur by omega]; split <;> decide
                    rw [hcmp_f] at hc; exact absurd hc (by decide))
                  exact bn_nat_gcd_swap_step hCopy J bufA bufB bufR curNaBV curNbBV aCur bCur maxn
                    (scrLimbs.length - 3 * maxn) sA sB sR (array64 bufQ sQ ⋆ R_loop) mL
                    hna_le hnb_le hcurNa_to hcurNb_to (by omega) hsA hsB hsR ha_val hb_val
                    (by framecalc using hmL)
                    (fun sA2 sB3 sR1 mL3 hsA2_len hsB3_len hsR1_len hsA2_val hsB3_val hmL3 => by
                      apply hrec
                      · rw [hμ_eq]; dsimp [μ]; rw [hcurNa_to]
                        have hm3_b : (array64 bufB sB3 ⋆ (array64 bufA sA2 ⋆ array64 bufR sR1 ⋆
                            array64 bufQ sQ ⋆ R_loop)) mL3 := by framecalc using hmL3
                        rw [readLimbsVal_eq_of_array64 hm3_b (by omega), hsB3_val]; exact hlt_ab
                      · refine ⟨bCur, aCur, sA2, sB3, sQ, sR1, hbCur_pos, ?_, hnb_eq, hna_eq,
                          hnb_le, hna_le, hsA2_len, hsB3_len, hsQ, hsR1_len, hsA2_val, hsB3_val,
                          ?_⟩
                        · rw [Nat.gcd_comm]; exact hgcd_eq
                        · framecalc using hmL3)
                · exact bn_nat_gcd_div_step hDivMod hTrim hCopy J bufA bufB bufQ bufR curNaBV
                    curNbBV aCur bCur maxn (scrLimbs.length - 3 * maxn) sA sB sQ sR R_loop mL
                    hbCur_pos hna_le hnb_le hnb_pos' hna_pos' hcurNa_to hcurNb_to (by omega)
                    (by omega) hsA hsB hsQ hsR ha_val hb_val hmL
                    (fun sA2 sB3 sQ1 sR1 mL3 hrem_ll_le hsA2_len hsB3_len hsQ1_len hsR1_len
                      hsA2_val hsB3_val hmL3 => by
                      have hrem_ll_to : (BitVec.ofNat 64 (limbLenNat (aCur % bCur))).toNat =
                          limbLenNat (aCur % bCur) := by
                        rw [BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : limbLenNat (aCur % bCur) < 2 ^ 64)]
                      apply hrec
                      · rw [hμ_eq]; dsimp [μ]; rw [hrem_ll_to]
                        have hm3_b : (array64 bufB sB3 ⋆ (array64 bufA sA2 ⋆ array64 bufQ sQ1 ⋆
                            array64 bufR sR1 ⋆ R_loop)) mL3 := by framecalc using hmL3
                        rw [readLimbsVal_eq_of_array64 hm3_b (by omega), hsB3_val]
                        exact Nat.mod_lt aCur hbCur_pos
                      · refine ⟨bCur, aCur % bCur, sA2, sB3, sQ1, sR1, hbCur_pos, ?_, hnb_eq,
                          rfl, hnb_le, hrem_ll_le, hsA2_len, hsB3_len, hsQ1_len, hsR1_len,
                          hsA2_val, hsB3_val, hmL3⟩
                        rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hgcd_eq)
          · intro Jmax hJmax; c0_hstraight
            by_cases hgt : na > nb
            · refine l2c_wp_jnz_true Γ (bv64_ult_ofNat_true (by omega) (by omega) hgt) ?_
              rw [wp_jump]; apply hJmax
              exact ⟨by dsimp only [vals, Arg.val, maxn, na, nb]
                        rw [Nat.max_eq_left (Nat.le_of_lt hgt)], rfl⟩
            · refine l2c_wp_jnz_false Γ (bv64_ult_ofNat_false (by omega) (by omega)
                (Nat.le_of_not_lt hgt)) ?_; rw [wp_jump]; apply hJmax
              exact ⟨by dsimp only [vals, Arg.val, maxn, na, nb]
                        rw [Nat.max_eq_right (Nat.le_of_not_lt hgt)], rfl⟩
    · intro J hJ; dsimp only; c0_hstraight
      by_cases ha0 : aVal = 0
      · have hna0 : na = 0 := by dsimp [na]; rw [ha0, limbLenNat_zero]
        refine l2c_wp_jnz_true Γ (by simp [na, hna0]) ?_; c0_hstraight
        by_cases hb0 : bVal = 0
        · have hnb0 : nb = 0 := by dsimp [nb]; rw [hb0, limbLenNat_zero]
          refine l2c_wp_jnz_true Γ (by simp [nb, hnb0]) ?_; rw [wp_ret]
          exact hpost 1#64 st scrLimbs objs m (preservesMeta_refl st) (Nat.le_refl _) hwf
            (by simp [ha0, hb0, natRep]) (fun o ho => ho) hm
        · have hnb_pos : 0 < nb := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero hb0)
          refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hnb_pos) ?_; rw [wp_jump]
          exact hJ () m ⟨fun ⟨_, hb⟩ => hb0 hb, hm⟩
      · have hna_pos : 0 < na := limbLenNat_pos_iff.mpr (Nat.pos_of_ne_zero ha0)
        refine l2c_wp_jnz_false Γ (bv64_beq0_ofNat_false (by omega) hna_pos) ?_; rw [wp_jump]
        exact hJ () m ⟨fun ⟨ha, _⟩ => ha0 ha, hm⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
