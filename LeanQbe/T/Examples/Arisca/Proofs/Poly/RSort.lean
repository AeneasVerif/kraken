/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_build_R
public import LeanQbe.T.Examples.Arisca.Spec.Poly.ar_mcmp
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Src.Poly
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RHelpers
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RPass2Loop
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RPass2
public import LeanQbe.T.Examples.Arisca.Proofs.Poly.RCombine
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# ARiSCA `ar_build_R` Pass 3 Sort & Pass 1 Pure Bounds (`Arisca.Proofs.Poly.RSort`)

Pass 3 merge-sort WP (`buildR_merge_phase`, `buildR_sort_wp`) chaining into Pass 4
`buildR_combine_wp`, `buildR_pass1_after` glue from Pass 1 into Pass 2, and Pass 1
`bt`/`bw`/`bv64` bound lemmas (`bw_pass1_bound`, `bt_pass1_bound`, `any_false_no_flips`,
`pass1_bv64_bt_step`, `pass1_bv64_bw_step`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Poly

open Std
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Src.Poly
open LeanQbe.T.Examples.Arisca.Proofs.Lib

/-! ## 1. Pass 3 Invariants & AST Extractor -/

private def MergeWInvR (s : ArCtxState) (ix ix2 : List (BitVec 32)) (n : Nat)
    (Rmerge : Mem 64 → Prop) (wrem : Nat) (xs : Tup Val [i64, i64, i64])
    (mW : Mem 64) : Prop :=
  let (aPtr, bPtr, w, _) := xs
  ∃ aArr bArr : List (BitVec 32),
    ((aPtr = s.ix ∧ bPtr = s.ix2 ∧ aArr.length = ix.length ∧ bArr.length = ix2.length) ∨
     (aPtr = s.ix2 ∧ bPtr = s.ix ∧ aArr.length = ix2.length ∧ bArr.length = ix.length)) ∧
    PermN aArr n ∧ 1 ≤ w.toNat ∧ w.toNat ≤ 2 * max 1 n ∧ wrem = 2 * max 1 n - w.toNat ∧
    (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bArr ⋆ Rmerge) mW

private def MergeLoInvR (aPtr bPtr : BitVec 64) (aArr bArr : List (BitVec 32)) (n : Nat)
    (w : BitVec 64) (Rmerge : Mem 64 → Prop) (lorem : Nat) (xs : Tup Val [i64])
    (mL : Mem 64) : Prop :=
  let (lo, _) := xs
  ∃ bCur : List (BitVec 32),
    bCur.length = bArr.length ∧ lo.toNat ≤ n + 2 * w.toNat ∧
    lorem = (n + 2 * w.toNat) - lo.toNat ∧
    ((List.range (min lo.toNat n)).map (fun t => (bCur.getD t 0#32).toNat)).Perm
      ((List.range (min lo.toNat n)).map (fun t => (aArr.getD t 0#32).toNat)) ∧
    (array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bCur ⋆ Rmerge) mL

private def MergeChunkLoopInvR (aPtr bPtr : BitVec 64) (aArr bArr bCur : List (BitVec 32))
    (lo mid hi : Nat) (Rmerge : Mem 64 → Prop) (pqrem : Nat) (xs : Tup Val [i32, i32, i32])
    (mM : Mem 64) : Prop :=
  let (p, q, o, _) := xs
  pqrem = (hi - lo) - (o.toNat - lo) ∧
  MergeChunkInv aPtr bPtr aArr bArr bCur lo mid hi p.toNat q.toNat o.toNat Rmerge mM

private def MergePInvR (aPtr bPtr : BitVec 64) (aArr bArr bCur : List (BitVec 32))
    (lo mid hi q : Nat) (Rmerge : Mem 64 → Prop) (prem : Nat) (xs : Tup Val [i32, i32])
    (mP : Mem 64) : Prop :=
  let (p1, o1, _) := xs
  prem = mid - p1.toNat ∧
  MergeChunkInv aPtr bPtr aArr bArr bCur lo mid hi p1.toNat q o1.toNat Rmerge mP

private def MergeQInvR (aPtr bPtr : BitVec 64) (aArr bArr bCur : List (BitVec 32))
    (lo mid hi : Nat) (Rmerge : Mem 64 → Prop) (qrem : Nat) (xs : Tup Val [i32, i32])
    (mQ : Mem 64) : Prop :=
  let (q1, o2, _) := xs
  qrem = hi - q1.toNat ∧
  MergeChunkInv aPtr bPtr aArr bArr bCur lo mid hi mid q1.toNat o2.toNat Rmerge mQ

/-- Extract the Pass 3 `while (w < (u64)n)` merge loop from `buildRPass2AfterExpr`. -/
@[expose] public def buildRMergeExpr (cx ixPtr ix2Ptr : Val i64) (v off cnt : Val i32)
    (fv_b any : Val .bool) (bt bw : Val i64) (nFinal : Val i32) : Expr Val Cont [.bool] :=
  match buildRPass2AfterExpr cx ixPtr ix2Ptr v off cnt fv_b any bt bw nFinal with
  | @Expr.group _ _ _ [[.bits 32]] bs1 _ =>
    match bs1 (fun _ _ => False, ()) with
    | .cons b1 _ => match b1 (0#32, ()) with
      | @Expr.let_ _ _ _ [.bool] _ c1 => match c1 (false, ()) with
        | .jnz _ _ eW => eW
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

/-! ## 2. Pass 3 Merge & Sort WP (`buildR_merge_phase`, `buildR_sort_wp`) -/

private theorem buildR_merge_phase (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X)
    {cx : BitVec 64} {v off cnt : BitVec 32} {fv_b any : Bool}
    {bt bw : BitVec 64} {n : BitVec 32}
    {s : ArCtxState} {ruleOff ruleN rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {rsPool : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {rm : List (BitVec 32)} {rl rh : List (BitVec 64)}
    {rm2 : List (BitVec 32)} {rl2 rh2 : List (BitVec 64)} {rpool a1 ix ix2 : List (BitVec 32)}
    {Valid : (Nat → Bool) → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hn_rcap : n.toNat ≤ s.rcap.toNat) (hn_qcap : n.toNat ≤ s.qcap.toNat)
    (hqcap_lo : 1 ≤ s.qcap.toNat) (hqcap_hi : s.qcap.toNat + 16 < 2 ^ 32)
    (hrpcap_32 : s.rpcap.toNat < 2 ^ 32)
    (hrm_len : s.rcap.toNat ≤ rm.length) (hrl_len : s.rcap.toNat ≤ rl.length)
    (hrh_len : s.rcap.toNat ≤ rh.length) (hrm2_len : s.rcap.toNat ≤ rm2.length)
    (hrl2_len : s.rcap.toNat ≤ rl2.length) (hrh2_len : s.rcap.toNat ≤ rh2.length)
    (hrpool_len : s.rpcap.toNat ≤ rpool.length) (hix_eq : ix.length = ix2.length)
    (hix_len : s.qcap.toNat ≤ ix.length) (ha1_len : a1.length = ix.length)
    (hMasks : MasksOk s.modW s.mlo s.mhi) (hPerm : PermN a1 n.toNat)
    (hSl : ∀ r < n.toNat, MonoSliceOk rpool (rm.getD r 0#32).toNat rpool.length ∧
      (rpool.getD (rm.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ r < n.toNat, MonoSorted rpool (rm.getD r 0#32).toNat)
    (hWords : monoTotalWords rpool rm n.toNat ≤ s.rpcap.toNat)
    (hSyms : SymsBound rpool rm n.toNat s.n_nets.toNat)
    (hEval : ∀ σ, Valid σ →
      polyEval s.modW σ rpool rm rl rh n.toNat =
        bv s.modW
          (σ (if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)))
    (hm : (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
      array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
      array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆ array64 s.rh2 rh2 ⋆
      array (t := i32) s.rpool rpool ⋆ array (t := i32) s.ix a1 ⋆ array (t := i32) s.ix2 ix2 ⋆
      u32PadTail s.rm rm.length ⋆ u32PadTail s.rm2 rm2.length ⋆
      u32PadTail s.rpool rpool.length ⋆ R) m)
    (hQ : ∀ (k2 : BitVec 32) (s' : ArCtxState)
        (rm2' : List (BitVec 32)) (rl2' rh2' : List (BitVec 64))
        (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
      s' = { s with
        cur_rm := s.rm2, cur_rl := s.rl2, cur_rh := s.rh2,
        cur_rp := s.rpool, cur_nr := k2 } →
      k2.toNat ≤ s.rcap.toNat → rm2'.length = rm2.length → rl2'.length = rl2.length →
      rh2'.length = rh2.length → ix'.length = ix.length → ix2'.length = ix2.length →
      (∀ σ, Valid σ → CurRRep s.modW σ k2.toNat
        (if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)
        rm2' rl2' rh2' rpool) →
      (∀ r < k2.toNat, MonoSliceOk rpool (rm2'.getD r 0#32).toNat rpool.length ∧
        (rpool.getD (rm2'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
      (∀ r < k2.toNat, MonoSorted rpool (rm2'.getD r 0#32).toNat) →
      monoTotalWords rpool rm2' k2.toNat ≤ s.rpcap.toNat →
      SymsBound rpool rm2' k2.toNat s.n_nets.toNat →
      (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
        array (t := i8) s'.flipped flippedArr ⋆ rsMem s' rsM rsL rsH rsPool ⋆
        rMem s' rm rl rh rm2' rl2' rh2' rpool ⋆ array (t := i32) s'.ix ix' ⋆
        array (t := i32) s'.ix2 ix2' ⋆ R) m' →
      Q (true, ⟨⟩) m') :
    wp Γ Q X (buildRMergeExpr cx s.ix s.ix2 v off cnt fv_b any bt bw n) m := by
  let Rmerge : Mem 64 → Prop :=
    arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
    array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
    array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
    array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆ array64 s.rh2 rh2 ⋆
    array (t := i32) s.rpool rpool ⋆ u32PadTail s.rm rm.length ⋆
    u32PadTail s.rm2 rm2.length ⋆ u32PadTail s.rpool rpool.length ⋆ R
  have hRmerge : Rmerge = arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆
      array (t := i32) s.rule_n ruleN ⋆ array (t := i8) s.flipped flippedArr ⋆
      rsMem s rsM rsL rsH rsPool ⋆ array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆
      array64 s.rh rh ⋆ array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆
      array64 s.rh2 rh2 ⋆ array (t := i32) s.rpool rpool ⋆ u32PadTail s.rm rm.length ⋆
      u32PadTail s.rm2 rm2.length ⋆ u32PadTail s.rpool rpool.length ⋆ R := rfl
  dsimp only [buildRMergeExpr]
  refine wp_loop_group (MergeWInvR s ix ix2 n.toNat Rmerge) ?_ ?_
  · intro JW wrem ⟨aPtr, bPtr, w, ⟨⟩⟩ mW hrecW
      ⟨aArr, bArr, hptrs, hpermA, hw_lo, hw_bd, hwrem, hmW⟩
    have ha_qcap : s.qcap.toNat ≤ aArr.length ∧ s.qcap.toNat ≤ bArr.length := by
      rcases hptrs with ⟨_, _, ha, hb⟩ | ⟨_, _, ha, hb⟩ <;> omega
    c0_hsplit
    · have hw_lt : w.toNat < n.toNat := hc
      clear hc
      have ⟨hw2_64, hw_w2, hw2_bd⟩ := merge_w_bounds_r hw_lo hw_lt (by omega)
      c0_hfast_nogrp
      refine wp_loop_group (MergeLoInvR aPtr bPtr aArr bArr n.toNat w Rmerge) ?_ ?_
      · intro JL lorem ⟨lo, ⟨⟩⟩ mL hrecL ⟨bCur, hb_len, hlo_bd, hlorem, hprevL, hmL⟩
        clear hmW; c0_hsplit
        · have hlo_lt : lo.toNat < n.toNat := hc
          clear hc
          have hw_bd16 : w.toNat ≤ 2 * max 16 n.toNat := by
            simp only [Nat.max_def] at hw_bd ⊢; split at hw_bd <;> split <;> omega
          have ⟨h64a, h64b, hmid_eq, hhi_eq⟩ := merge_slice_bounds hlo_lt hw_bd16 (by omega)
          have hlo32 : (lo.setWidth 32).toNat = lo.toNat := by
            have := n.isLt; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          c0_hfast_nogrp
          refine wp_join_group (fun (v : Tup Val [i32]) mM1 =>
              mM1 = mL ∧ v.1.toNat = min (lo.toNat + w.toNat) n.toNat) ?_ ?_
          · rintro J1 ⟨mid, ⟨⟩⟩ mM1 ⟨hmM1, hmid_v⟩; subst mM1
            have hmid_v' : mid.toNat = min (lo.toNat + w.toNat) n.toNat := by simpa using hmid_v
            c0_hfast_nogrp
            refine wp_join_group (fun (v : Tup Val [i32]) mM2 =>
                mM2 = mL ∧ v.1.toNat = min (lo.toNat + 2 * w.toNat) n.toNat) ?_ ?_
            · rintro J2 ⟨hi, ⟨⟩⟩ mM2 ⟨hmM2, hhi_v⟩; subst mM2
              have hhi_v' : hi.toNat = min (lo.toNat + 2 * w.toNat) n.toNat := by
                simpa using hhi_v
              have hlo_mid : lo.toNat ≤ mid.toNat := by omega
              have hmid_hi : mid.toNat ≤ hi.toNat := by omega
              have hhi_n : hi.toNat ≤ n.toNat := by omega
              c0_hfast_nogrp
              refine wp_loop_group (MergeChunkLoopInvR aPtr bPtr aArr bArr bCur
                  lo.toNat mid.toNat hi.toNat Rmerge) ?_ ?_
              · intro JM pqrem ⟨p, q, o, ⟨⟩⟩ mM hrecM ⟨hpqrem, bM, hbM_len, hlo_p, hp_mid,
                    hmid_q, hq_hi, ho_eq, hkeepM, hpermM, hmM⟩
                clear hmL
                refine wp_join_group (fun (_ : Tup Val []) mJ => mJ = mM) ?_ ?_
                · rintro JJ ⟨⟩ mJ hmJ; subst mJ; c0_hstraight
                  refine wp_loop_group (MergePInvR aPtr bPtr aArr bArr bCur lo.toNat
                      mid.toNat hi.toNat q.toNat Rmerge) ?_ ?_
                  · intro JP prem ⟨p1, o1, ⟨⟩⟩ mP hrecP ⟨hprem, bP, hbP_len, hlo_p1,
                        hp1_mid, _, _, ho1_eq, hkeepP, hpermP, hmP⟩
                    clear hmM; c0_hsplit
                    · have hp1_lt : p1.toNat < mid.toNat := hc
                      clear hc
                      have ho1_p1 : (o1 + 1#32).toNat = o1.toNat + 1 :=
                        bv32_succ_toNat (by have := n.isLt; omega)
                      have hp1_p1 : (p1 + 1#32).toNat = p1.toNat + 1 :=
                        bv32_succ_toNat (by have := n.isLt; omega)
                      c0_hfast
                      refine hrecP (mid.toNat - (p1 + 1#32).toNat) (p1 + 1#32, o1 + 1#32, ⟨⟩)
                        _ (by rw [hp1_p1]; omega) ⟨rfl, ?_⟩
                      rw [ho1_p1, hp1_p1]
                      exact MergeChunkInv.step_p hbP_len hlo_p1 hp1_lt hmid_q hq_hi ho1_eq
                        (by omega) (by omega) hkeepP hpermP
                        (by simp only [bv64_zext32] at hm
                            exact sep_cast hm (by simp [ExtHashMap.sep_emp]; ac_rfl))
                    · have hp1_eq : p1.toNat = mid.toNat := by
                        have := BitVec.not_lt.mp hc; omega
                      clear hc; c0_hstraight
                      refine wp_loop_group (MergeQInvR aPtr bPtr aArr bArr bCur
                          lo.toNat mid.toNat hi.toNat Rmerge) ?_ ?_
                      · intro JQ qrem ⟨q1, o2, ⟨⟩⟩ mQ hrecQ ⟨hqrem, bQ, hbQ_len, _, _,
                            hmid_q1, hq1_hi, ho2_eq, hkeepQ, hpermQ, hmQ⟩
                        clear hmP; c0_hsplit
                        · have hq1_lt : q1.toNat < hi.toNat := hc
                          clear hc
                          have ho2_p1 : (o2 + 1#32).toNat = o2.toNat + 1 :=
                            bv32_succ_toNat (by have := n.isLt; omega)
                          have hq1_p1 : (q1 + 1#32).toNat = q1.toNat + 1 :=
                            bv32_succ_toNat (by have := n.isLt; omega)
                          c0_hfast
                          refine hrecQ (hi.toNat - (q1 + 1#32).toNat)
                            (q1 + 1#32, o2 + 1#32, ⟨⟩) _ (by rw [hq1_p1]; omega) ⟨rfl, ?_⟩
                          rw [ho2_p1, hq1_p1]
                          exact MergeChunkInv.step_q hbQ_len hlo_mid (le_refl _) hmid_q1 hq1_lt
                            ho2_eq (by omega) (by omega) hkeepQ hpermQ
                            (by simp only [bv64_zext32] at hm
                                exact sep_cast hm (by simp [ExtHashMap.sep_emp]; ac_rfl))
                        · have hq1_eq : q1.toNat = hi.toNat := by
                            have := BitVec.not_lt.mp hc; omega
                          clear hc
                          have hlo2w := merge_lo2w_r h64b; c0_hfast
                          refine hrecL ((n.toNat + 2 * w.toNat) - (lo + 2#64 * w).toNat)
                            (lo + 2#64 * w, ⟨⟩) mQ (by rw [hlo2w]; omega)
                            ⟨bQ, hbQ_len, by rw [hlo2w]; omega, rfl, ?_, hmQ⟩
                          rw [hlo2w]
                          exact merge_lo_next_perm (mid := mid.toNat) (le_trans hlo_mid hmid_hi)
                            (by omega) hhi_v hprevL hkeepQ (by
                              rw [show o2.toNat = hi.toNat by omega, hq1_eq] at hpermQ
                              simpa [Nat.sub_self] using hpermQ)
                      · intro JQ hJQ; c0_hfast; exact hJQ (hi.toNat - q.toNat)
                          (q, o1, ⟨⟩) mP ⟨rfl, bP, hbP_len, hlo_mid, le_refl _, hmid_q,
                            hq_hi, by omega, hkeepP, (by rw [hp1_eq] at hpermP; exact hpermP), hmP⟩
                  · intro JP hJP; c0_hfast; exact hJP (mid.toNat - p.toNat) (p, o, ⟨⟩) mM
                      ⟨rfl, bM, hbM_len, hlo_p, hp_mid, hmid_q, hq_hi, ho_eq, hkeepM, hpermM, hmM⟩
                · intro JJ hJJ; c0_hfast
                  · rename_i hc2
                    have hp_lt : p.toNat < mid.toNat := hc2
                    have hq_lt : q.toNat < hi.toNat := hc
                    try clear hc hc2
                    have ho_lt : o.toNat < bM.length := by omega
                    have hp_a : p.toNat < aArr.length := by omega
                    have hq_a : q.toNat < aArr.length := by omega
                    have ho_p1 : (o + 1#32).toNat = o.toNat + 1 :=
                      bv32_succ_toNat (by have := n.isLt; omega)
                    have hp_p1 : (p + 1#32).toNat = p.toNat + 1 :=
                      bv32_succ_toNat (by have := n.isLt; omega)
                    have hq_p1 : (q + 1#32).toNat = q.toNat + 1 :=
                      bv32_succ_toNat (by have := n.isLt; omega)
                    have ha_p_lt : (aArr[p.toNat]'hp_a).toNat < n.toNat := by
                      rw [← getD_eq_getElem aArr 0#32 hp_a]; exact hpermA.mem_lt (by omega)
                    have ha_q_lt : (aArr[q.toNat]'hq_a).toNat < n.toNat := by
                      rw [← getD_eq_getElem aArr 0#32 hq_a]; exact hpermA.mem_lt (by omega)
                    have hp_rm : (aArr[p.toNat]'hp_a).toNat < rm.length := by omega
                    have hq_rm : (aArr[q.toNat]'hq_a).toNat < rm.length := by omega
                    have hSl_p := hSl _ ha_p_lt
                    have hSl_q := hSl _ ha_q_lt
                    rw [← getD_eq_getElem aArr 0#32 hp_a] at hSl_p
                    rw [← getD_eq_getElem aArr 0#32 hq_a] at hSl_q
                    rw [hRmerge] at hmM; c0_hstraight
                    let Rmc := arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆
                      array (t := i32) s.rule_n ruleN ⋆ array (t := i8) s.flipped flippedArr ⋆
                      rsMem s rsM rsL rsH rsPool ⋆ array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆
                      array64 s.rh rh ⋆ array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆
                      array64 s.rh2 rh2 ⋆ array (t := i32) aPtr aArr ⋆ array (t := i32) bPtr bM ⋆
                      u32PadTail s.rm rm.length ⋆ u32PadTail s.rm2 rm2.length ⋆
                      u32PadTail s.rpool rpool.length ⋆ R
                    have hp64 : (BitVec.setWidth 64 p).toNat = p.toNat := by
                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans p.isLt (by decide))]
                    have hq64 : (BitVec.setWidth 64 q).toNat = q.toNat := by
                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans q.isLt (by decide))]
                    have hap64 : (BitVec.setWidth 64 (aArr[p.toNat]'hp_a)).toNat =
                        (aArr[p.toNat]'hp_a).toNat := by
                      rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (lt_trans (aArr[p.toNat]'hp_a).isLt (by decide))]
                    have haq64 : (BitVec.setWidth 64 (aArr[q.toNat]'hq_a)).toNat =
                        (aArr[q.toNat]'hq_a).toNat := by
                      rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (lt_trans (aArr[q.toNat]'hq_a).isLt (by decide))]
                    refine head_wp_call rfl (hMcmp _ _ _ _
                      ⟨s.rpool, rpool,
                        (rm.getD (aArr.getD p.toNat 0#32).toNat 0#32).toNat,
                        (rm.getD (aArr.getD q.toNat 0#32).toNat 0#32).toNat, Rmc,
                        (by simp only [Arg.val, hp64, hap64]
                            rw [← getD_eq_getElem rm 0#32 hp_rm,
                              ← getD_eq_getElem aArr 0#32 hp_a]
                            apply congrArg (s.rpool + ·)
                            apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]),
                        (by simp only [Arg.val, hq64, haq64]
                            rw [← getD_eq_getElem rm 0#32 hq_rm,
                              ← getD_eq_getElem aArr 0#32 hq_a]
                            apply congrArg (s.rpool + ·)
                            apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]),
                        hSl_p.1, hSl_q.1, hSl_p.2,
                        sep_cast hmM (by dsimp only [Rmc]; ac_rfl), fun cmp _ => ?_⟩)
                    · dsimp only [Rmc]; rw [← hRmerge] at hmM
                      c0_hsplit
                      · clear hc; c0_hfast
                        refine hrecM ((hi.toNat - lo.toNat) - ((o + 1#32).toNat - lo.toNat))
                          (p + 1#32, q, o + 1#32, ⟨⟩) _ (by rw [ho_p1]; omega) ⟨rfl, ?_⟩
                        rw [ho_p1, hp_p1]
                        exact MergeChunkInv.step_p hbM_len hlo_p hp_lt hmid_q hq_hi ho_eq
                          ho_lt hp_a hkeepM hpermM
                          (by simp only [bv64_zext32] at hm
                              exact sep_cast hm (by simp [ExtHashMap.sep_emp]; ac_rfl))
                      · clear hc; c0_hfast
                        refine hrecM ((hi.toNat - lo.toNat) - ((o + 1#32).toNat - lo.toNat))
                          (p, q + 1#32, o + 1#32, ⟨⟩) _ (by rw [ho_p1]; omega) ⟨rfl, ?_⟩
                        rw [ho_p1, hq_p1]
                        exact MergeChunkInv.step_q hbM_len hlo_p hp_mid hmid_q hq_lt ho_eq
                          ho_lt hq_a hkeepM hpermM
                          (by simp only [bv64_zext32] at hm
                              exact sep_cast hm (by simp [ExtHashMap.sep_emp]; ac_rfl))
                  all_goals exact hJJ ⟨⟩ mM rfl
              · intro JM hJM; c0_hfast; exact hJM (hi.toNat - lo.toNat)
                  (lo.setWidth 32, mid, lo.setWidth 32, ⟨⟩) mL ⟨by rw [hlo32]; omega,
                    bCur, hb_len, by rw [hlo32]; exact le_refl _, by rw [hlo32]; exact hlo_mid,
                    le_refl _, hmid_hi, by rw [hlo32]; omega, fun t _ => rfl,
                    by simp only [hlo32, Nat.sub_self, List.range_zero,
                         List.map_nil, List.nil_append]
                       rw [show hi.toNat - lo.toNat =
                         (mid.toNat - lo.toNat) + (hi.toNat - mid.toNat) by omega,
                         List.range_add, List.map_append, List.map_map]
                       rw [show ((fun t => (aArr.getD (lo.toNat + t) 0#32).toNat) ∘
                           (fun x => mid.toNat - lo.toNat + x)) =
                           (fun x => (aArr.getD (mid.toNat + x) 0#32).toNat) by
                         funext x; dsimp; congr 2; omega],
                    hmL⟩
            · intro J2 hJ2; c0_hfast
              · have hlt : lo + 2#64 * w < BitVec.setWidth 64 n := by
                  simpa [BitVec.lt_def, bv64_zext32] using hc
                exact hJ2 ((lo + 2#64 * w).setWidth 32, ⟨⟩) mL
                  ⟨rfl, by rw [← hhi_eq]; simp only [hlt, ↓reduceIte]⟩
              · have hlt : ¬ (lo + 2#64 * w < BitVec.setWidth 64 n) := by
                  simpa [BitVec.lt_def, bv64_zext32] using hc
                exact hJ2 (n, ⟨⟩) mL ⟨rfl, by rw [← hhi_eq]; simp only [hlt, ↓reduceIte]⟩
          · intro J1 hJ1; c0_hfast
            · have hlt : lo + w < BitVec.setWidth 64 n := by
                simpa [BitVec.lt_def, bv64_zext32] using hc
              exact hJ1 ((lo + w).setWidth 32, ⟨⟩) mL
                ⟨rfl, by rw [← hmid_eq]; simp only [hlt, ↓reduceIte]⟩
            · have hlt : ¬ (lo + w < BitVec.setWidth 64 n) := by
                simpa [BitVec.lt_def, bv64_zext32] using hc
              exact hJ1 (n, ⟨⟩) mL ⟨rfl, by rw [← hmid_eq]; simp only [hlt, ↓reduceIte]⟩
        · have hlo_n : n.toNat ≤ lo.toNat := by
            have hnot : ¬ lo.toNat < (BitVec.setWidth 64 n).toNat := by simpa using hc
            rw [bv64_zext32] at hnot; omega
          clear hc; c0_hfast
          have hpermB : PermN bCur n.toNat := by
            rw [Nat.min_eq_right hlo_n] at hprevL; exact hprevL.trans hpermA
          refine hrecW (2 * max 1 n.toNat - (w * 2#64).toNat) (bPtr, aPtr, w * 2#64, ⟨⟩) mL
            (by rw [hw_w2]; omega) ⟨bCur, aArr, ?_, hpermB, by rw [hw_w2]; omega, hw2_bd, rfl,
              sep_cast hmL (by ac_rfl)⟩
          rcases hptrs with ⟨ha, hb, hal, hbl⟩ | ⟨ha, hb, hal, hbl⟩ <;>
            simp [ha, hb, hal, hbl, hb_len]
      · intro JL hJL; c0_hfast; exact hJL (n.toNat + 2 * w.toNat) (0#64, ⟨⟩) mW
          ⟨bArr, rfl, by simp, rfl, by simp [Nat.min_eq_left (Nat.zero_le _)], hmW⟩
    · clear hc; rw [hRmerge] at hmW
      change wp Γ Q X (buildRPass4Expr cx aPtr bPtr v off cnt fv_b any bt bw n) mW
      refine buildR_combine_wp Γ hMcmp hCadd (R := R) hn_rcap hn_qcap hqcap_lo hqcap_hi hrpcap_32
        hrm_len hrl_len hrh_len hrm2_len hrl2_len hrh2_len hrpool_len hix_eq hptrs
        ha_qcap.1 hMasks hpermA hSl hSorted hWords hSyms hEval (sep_cast hmW (by ac_rfl)) ?_
      intro k2 s' rm2' rl2' rh2' m' hs' hk2 hrm2' hrl2' hrh2' hCur hSl' hSorted' hW' hSb' hm'
      have hlen1 : (if aPtr = s.ix then aArr else bArr).length = ix.length := by
        rcases hptrs with ⟨_, _, hal, hbl⟩ | ⟨_, _, hal, hbl⟩ <;> split <;> omega
      have hlen2 : (if aPtr = s.ix then bArr else aArr).length = ix2.length := by
        rcases hptrs with ⟨_, _, hal, hbl⟩ | ⟨_, _, hal, hbl⟩ <;> split <;> omega
      exact hQ k2 s' rm2' rl2' rh2' _ _ m' hs' hk2 hrm2' hrl2' hrh2' hlen1 hlen2
        hCur hSl' hSorted' hW' hSb' hm'
  · intro JW hJW; c0_hfast; exact hJW (2 * max 1 n.toNat - 1) (s.ix, s.ix2, 1#64, ⟨⟩) m
      ⟨a1, ix2, Or.inl ⟨rfl, rfl, ha1_len, rfl⟩, hPerm, by decide,
        by simp [Nat.max_def]; split <;> omega, rfl,
        (by rw [hRmerge]; exact sep_cast hm (by ac_rfl))⟩

public theorem buildR_sort_wp (Γ : T.Env)
    (hMcmp : ∀ xs m Q X,
      (fun ⟨aPtr, bPtr, ⟨⟩⟩ m Q _ => arMcmpSharedPre aPtr bPtr m Q) xs m Q X →
      Γ "ar_mcmp" [i64, i64] [i32] xs m Q X)
    (hCadd : ∀ xs m Q X, arCaddSpec xs m Q X →
      Γ "ar_cadd" [i64, i64, i64, i64, i64] [i64, i64] xs m Q X)
    {cx : BitVec 64} {v off cnt : BitVec 32} {fv_b any : Bool}
    {bt bw : BitVec 64} {n : BitVec 32}
    {s : ArCtxState} {ruleOff ruleN rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)}
    {rsPool : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {rm : List (BitVec 32)} {rl rh : List (BitVec 64)}
    {rm2 : List (BitVec 32)} {rl2 rh2 : List (BitVec 64)} {rpool ix ix2 : List (BitVec 32)}
    {Valid : (Nat → Bool) → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    (hn_rcap : n.toNat ≤ s.rcap.toNat) (hn_qcap : n.toNat ≤ s.qcap.toNat)
    (hqcap_lo : 1 ≤ s.qcap.toNat) (hqcap_hi : s.qcap.toNat + 16 < 2 ^ 32)
    (hrpcap_32 : s.rpcap.toNat < 2 ^ 32)
    (hrm_len : s.rcap.toNat ≤ rm.length) (hrl_len : s.rcap.toNat ≤ rl.length)
    (hrh_len : s.rcap.toNat ≤ rh.length) (hrm2_len : s.rcap.toNat ≤ rm2.length)
    (hrl2_len : s.rcap.toNat ≤ rl2.length) (hrh2_len : s.rcap.toNat ≤ rh2.length)
    (hrpool_len : s.rpcap.toNat ≤ rpool.length) (hix_eq : ix.length = ix2.length)
    (hix_len : s.qcap.toNat ≤ ix.length) (hMasks : MasksOk s.modW s.mlo s.mhi)
    (hSl : ∀ r < n.toNat, MonoSliceOk rpool (rm.getD r 0#32).toNat rpool.length ∧
      (rpool.getD (rm.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSorted : ∀ r < n.toNat, MonoSorted rpool (rm.getD r 0#32).toNat)
    (hWords : monoTotalWords rpool rm n.toNat ≤ s.rpcap.toNat)
    (hSyms : SymsBound rpool rm n.toNat s.n_nets.toNat)
    (hEval : ∀ σ, Valid σ →
      polyEval s.modW σ rpool rm rl rh n.toNat =
        bv s.modW
          (σ (if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)))
    (hm : (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
      rMem s rm rl rh rm2 rl2 rh2 rpool ⋆ array (t := i32) s.ix ix ⋆
      array (t := i32) s.ix2 ix2 ⋆ R) m)
    (hQ : ∀ (k2 : BitVec 32) (s' : ArCtxState)
        (rm2' : List (BitVec 32)) (rl2' rh2' : List (BitVec 64))
        (ix' ix2' : List (BitVec 32)) (m' : Mem 64),
      s' = { s with
        cur_rm := s.rm2, cur_rl := s.rl2, cur_rh := s.rh2,
        cur_rp := s.rpool, cur_nr := k2 } →
      k2.toNat ≤ s.rcap.toNat → rm2'.length = rm2.length → rl2'.length = rl2.length →
      rh2'.length = rh2.length → ix'.length = ix.length → ix2'.length = ix2.length →
      (∀ σ, Valid σ → CurRRep s.modW σ k2.toNat
        (if flippedArr.getD v.toNat 0#8 ≠ 0#8 then 2 * v.toNat + 1 else 2 * v.toNat)
        rm2' rl2' rh2' rpool) →
      (∀ r < k2.toNat, MonoSliceOk rpool (rm2'.getD r 0#32).toNat rpool.length ∧
        (rpool.getD (rm2'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
      (∀ r < k2.toNat, MonoSorted rpool (rm2'.getD r 0#32).toNat) →
      monoTotalWords rpool rm2' k2.toNat ≤ s.rpcap.toNat →
      SymsBound rpool rm2' k2.toNat s.n_nets.toNat →
      (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff ⋆ array (t := i32) s'.rule_n ruleN ⋆
        array (t := i8) s'.flipped flippedArr ⋆ rsMem s' rsM rsL rsH rsPool ⋆
        rMem s' rm rl rh rm2' rl2' rh2' rpool ⋆ array (t := i32) s'.ix ix' ⋆
        array (t := i32) s'.ix2 ix2' ⋆ R) m' →
      Q (true, ⟨⟩) m') :
    wp Γ Q X (buildRPass2AfterExpr cx s.ix s.ix2 v off cnt fv_b any bt bw n) m := by
  rw [rMem_unfold] at hm
  let Rsort : Mem 64 → Prop :=
    arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
    array (t := i8) s.flipped flippedArr ⋆ rsMem s rsM rsL rsH rsPool ⋆
    array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆ array64 s.rh rh ⋆
    array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆ array64 s.rh2 rh2 ⋆
    array (t := i32) s.rpool rpool ⋆ array (t := i32) s.ix2 ix2 ⋆
    u32PadTail s.rm rm.length ⋆ u32PadTail s.rm2 rm2.length ⋆ u32PadTail s.rpool rpool.length ⋆ R
  have hRsort : Rsort = arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆
      array (t := i32) s.rule_n ruleN ⋆ array (t := i8) s.flipped flippedArr ⋆
      rsMem s rsM rsL rsH rsPool ⋆ array (t := i32) s.rm rm ⋆ array64 s.rl rl ⋆
      array64 s.rh rh ⋆ array (t := i32) s.rm2 rm2 ⋆ array64 s.rl2 rl2 ⋆
      array64 s.rh2 rh2 ⋆ array (t := i32) s.rpool rpool ⋆ array (t := i32) s.ix2 ix2 ⋆
      u32PadTail s.rm rm.length ⋆ u32PadTail s.rm2 rm2.length ⋆
      u32PadTail s.rpool rpool.length ⋆ R := rfl
  dsimp only [buildRPass2AfterExpr]
  refine wp_loop_group (fun rem ⟨i, ⟨⟩⟩ m1 =>
      ∃ a1 : List (BitVec 32), a1.length = ix.length ∧ i.toNat ≤ n.toNat ∧
        rem = n.toNat - i.toNat ∧ (∀ t < i.toNat, (a1.getD t 0#32).toNat = t) ∧
        (array (t := i32) s.ix a1 ⋆ Rsort) m1) ?_ ?_
  · intro J1 rem ⟨i, ⟨⟩⟩ m1 hrec1 ⟨a1, ha1_len, hi_le, hrem1, ha1_id, hm1⟩
    clear hm; c0_hsplit
    · have hi_lt : i.toNat < n.toNat := hc
      clear hc
      have hip1 : (i + 1#32).toNat = i.toNat + 1 := bv32_succ_toNat (by have := n.isLt; omega)
      c0_hfast
      refine hrec1 (n.toNat - (i + 1#32).toNat) (i + 1#32, ⟨⟩) _ (by omega)
        ⟨a1.set i.toNat i, by simp [ha1_len], by omega, rfl, ?_, ‹_›⟩
      rw [hip1]; intro t ht
      rw [getD_set_eq a1 0#32 i (by omega)]
      by_cases hti : t = i.toNat
      · subst hti; simp
      · simp only [hti, ↓reduceIte]; exact ha1_id t (by omega)
    · have hi_eq : i.toNat = n.toNat := by have := BitVec.not_lt.mp hc; omega
      clear hc
      have hperm1 : PermN a1 n.toNat := permN_range_id (by simpa [hi_eq] using ha1_id)
      rw [hRsort] at hm1
      change wp Γ Q X (buildRMergeExpr cx s.ix s.ix2 v off cnt fv_b any bt bw n) m1
      exact buildR_merge_phase Γ hMcmp hCadd hn_rcap hn_qcap hqcap_lo hqcap_hi hrpcap_32
        hrm_len hrl_len hrh_len hrm2_len hrl2_len hrh2_len hrpool_len hix_eq hix_len ha1_len
        hMasks hperm1 hSl hSorted hWords hSyms hEval (by framecalc using hm1) hQ
  · intro J1 hJ1
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJ1 n.toNat (0#32, ⟨⟩) m
          ⟨ix, rfl, Nat.zero_le _, rfl, fun _ ht => by simp at ht,
            (by rw [hRsort]; framecalc using hm)⟩

/-! ## 3. Pass 1 Handoff Glue & Overflow Bounds -/

public theorem buildR_pass1_after (cx : BitVec 64) (v off cnt : BitVec 32)
    (fv_b any : Bool) (bt bw : BitVec 64) :
    (match ar_build_R_body Val Cont (cx, v, ()) with
      | @Expr.let_ _ _ _ [.bits 64] _ r0 => match r0 (0#64, ()) with
        | @Expr.load _ _ _ (.bits 64) _ r1 => match r1 0#64 with
          | @Expr.let_ _ _ _ [.bits 64] _ r2 => match r2 (0#64, ()) with
            | @Expr.let_ _ _ _ [.bits 64] _ r3 => match r3 (0#64, ()) with
              | @Expr.let_ _ _ _ [.bits 64] _ r4 => match r4 (0#64, ()) with
                | @Expr.load _ _ _ (.bits 32) _ r5 => match r5 off with
                  | @Expr.let_ _ _ _ [.bits 64] _ r6 => match r6 (0#64, ()) with
                    | @Expr.load _ _ _ (.bits 64) _ r7 => match r7 0#64 with
                      | @Expr.let_ _ _ _ [.bits 64] _ r8 => match r8 (0#64, ()) with
                        | @Expr.let_ _ _ _ [.bits 64] _ r9 => match r9 (0#64, ()) with
                          | @Expr.let_ _ _ _ [.bits 64] _ r10 => match r10 (0#64, ()) with
                            | @Expr.load _ _ _ (.bits 32) _ r11 => match r11 cnt with
                              | @Expr.let_ _ _ _ [.bits 64] _ r12 => match r12 (0#64, ()) with
                                | @Expr.load _ _ _ (.bits 64) _ r13 => match r13 0#64 with
                                  | @Expr.let_ _ _ _ [.bits 64] _ r14 => match r14 (0#64, ()) with
                                    | @Expr.let_ _ _ _ [.bits 64] _ r15 => match r15 (0#64, ()) with
                                      | @Expr.load _ _ _ (.bits 8) _ r16 => match r16 0#8 with
                                        | @Expr.let_ _ _ _ [.bits 8] _ r17 =>
                                          match r17 (0#8, ()) with
                                          | @Expr.let_ _ _ _ [.bits 32] _ r18 =>
                                            match r18 (0#32, ()) with
                                            | @Expr.let_ _ _ _ [.bits 32] _ r19 =>
                                              match r19 (0#32, ()) with
                                              | @Expr.let_ _ _ _ [.bool] _ r20 =>
                                                match r20 (fv_b, ()) with
                                                | @Expr.group _ _ _ [[.bits 64]] bs21 _ =>
                                                  match bs21 (fun _ _ => False, ()) with
                                                  | .cons b21 _ => match b21 (bw, ()) with
                                                    | @Expr.group _ _ _ [[.bits 64]] bs22 _ =>
                                                      match bs22 (fun _ _ => False, ()) with
                                                      | .cons b22 _ => match b22 (bt, ()) with
                                                        | @Expr.group _ _ _
                                                            [[.bool, .bits 64, .bits 64, .bits 32]]
                                                            bs23 _ =>
                                                          match bs23 (fun _ _ => False, ()) with
                                                          | .cons b23 _ =>
                                                            match b23 (any, bt, bw, cnt, ()) with
                                                            | @Expr.let_ _ _ _ [.bool] _ r24 =>
                                                              match r24 (false, ()) with
                                                              | .jnz _ _ eNF => match eNF with
                                                                | @Expr.group _ _ _ [[]] bsNF _ =>
                                                                  match bsNF
                                                                    (fun _ _ => False, ()) with
                                                                  | .cons bNF _ => bNF ()
                                                                  | _ => .ret (Arg.imm false, ())
                                                                | _ => .ret (Arg.imm false, ())
                                                              | _ => .ret (Arg.imm false, ())
                                                            | _ => .ret (Arg.imm false, ())
                                                          | _ => .ret (Arg.imm false, ())
                                                        | _ => .ret (Arg.imm false, ())
                                                      | _ => .ret (Arg.imm false, ())
                                                    | _ => .ret (Arg.imm false, ())
                                                  | _ => .ret (Arg.imm false, ())
                                                | _ => .ret (Arg.imm false, ())
                                              | _ => .ret (Arg.imm false, ())
                                            | _ => .ret (Arg.imm false, ())
                                          | _ => .ret (Arg.imm false, ())
                                        | _ => .ret (Arg.imm false, ())
                                      | _ => .ret (Arg.imm false, ())
                                    | _ => .ret (Arg.imm false, ())
                                  | _ => .ret (Arg.imm false, ())
                                | _ => .ret (Arg.imm false, ())
                              | _ => .ret (Arg.imm false, ())
                            | _ => .ret (Arg.imm false, ())
                          | _ => .ret (Arg.imm false, ())
                        | _ => .ret (Arg.imm false, ())
                      | _ => .ret (Arg.imm false, ())
                    | _ => .ret (Arg.imm false, ())
                  | _ => .ret (Arg.imm false, ())
                | _ => .ret (Arg.imm false, ())
              | _ => .ret (Arg.imm false, ())
            | _ => .ret (Arg.imm false, ())
          | _ => .ret (Arg.imm false, ())
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ()) : Expr Val Cont [.bool]) =
      buildRPass2EntryExpr cx v off cnt fv_b any bt bw := rfl

public theorem bw_pass1_bound {rsPool rsM : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {off i cnt rsN rpcap : Nat} (hcnt : off + cnt ≤ rsN)
    (_hwords : monoTotalWords rsPool rsM rsN ≤ rpcap)
    (hmax : ∀ t < i, flipCount flippedArr (symListAt rsPool (rsM.getD (off + t) 0#32).toNat) ≤
      arRMaxF) (hi : i ≤ cnt) :
    ruleBw8 flippedArr rsPool rsM off i ≤ 2 ^ arRMaxF * monoTotalWords rsPool rsM rsN := by
  have hle : ruleBw8 flippedArr rsPool rsM off i ≤
      2 ^ arRMaxF * (List.range i).foldl (fun acc t =>
        acc + ((rsPool.getD (rsM.getD (off + t) 0#32).toNat 0#32).toNat + 1)) 0 := by
    induction i with
    | zero => simp [ruleBw8]
    | succ i ih =>
      rw [ruleBw8_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Nat.mul_add]
      have h1 := ih (fun t ht => hmax t (Nat.lt_succ_of_lt ht)) (Nat.le_of_lt hi)
      have h2 : 2 ^ flipCount flippedArr (symListAt rsPool (rsM.getD (off + i) 0#32).toNat) ≤
          2 ^ arRMaxF := Nat.pow_le_pow_right (by decide) (hmax i (Nat.lt_succ_self i))
      have h3 := Nat.mul_le_mul_right
        ((rsPool.getD (rsM.getD (off + i) 0#32).toNat 0#32).toNat + 1) h2
      simp only [Nat.mul_add] at h1 h3 ⊢
      omega
  have hr : (List.range i).foldl (fun acc t =>
      acc + ((rsPool.getD (rsM.getD (off + t) 0#32).toNat 0#32).toNat + 1)) 0 ≤
      monoTotalWords rsPool rsM (off + cnt) := by
    clear hle
    have h1 : ∀ k, (List.range k).foldl (fun acc t =>
        acc + ((rsPool.getD (rsM.getD (off + t) 0#32).toNat 0#32).toNat + 1)) 0 =
        monoTotalWords rsPool rsM (off + k) - monoTotalWords rsPool rsM off := by
      intro k; induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          show off + (k + 1) = (off + k) + 1 by omega, monoTotalWords_succ, ihk]
        have hmo : monoTotalWords rsPool rsM off ≤ monoTotalWords rsPool rsM (off + k) := by
          clear ihk
          induction k with
          | zero => exact le_refl _
          | succ k ihk2 =>
            rw [show off + (k + 1) = (off + k) + 1 by omega, monoTotalWords_succ]
            exact Nat.le_trans ihk2 (Nat.le_add_right _ _)
        omega
    have hm_le : monoTotalWords rsPool rsM (off + i) ≤ monoTotalWords rsPool rsM (off + cnt) := by
      have hinc : ∀ a b, a ≤ b → monoTotalWords rsPool rsM a ≤ monoTotalWords rsPool rsM b := by
        intro a b hab; induction hab with
        | refl => exact le_refl _
        | step _ ihs => rw [monoTotalWords_succ]; exact Nat.le_trans ihs (Nat.le_add_right _ _)
      exact hinc _ _ (by omega)
    rw [h1]; omega
  have hmn : monoTotalWords rsPool rsM (off + cnt) ≤ monoTotalWords rsPool rsM rsN := by
    have hinc : ∀ a b, a ≤ b → monoTotalWords rsPool rsM a ≤ monoTotalWords rsPool rsM b := by
      intro a b hab; induction hab with
      | refl => exact le_refl _
      | step _ ihs => rw [monoTotalWords_succ]; exact Nat.le_trans ihs (Nat.le_add_right _ _)
    exact hinc _ _ hcnt
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_trans hr hmn))

public theorem bt_pass1_bound {rsPool rsM : List (BitVec 32)} {flippedArr : List (BitVec 8)}
    {off i : Nat}
    (hmax : ∀ t < i, flipCount flippedArr (symListAt rsPool (rsM.getD (off + t) 0#32).toNat) ≤
      arRMaxF) :
    ruleBt8 flippedArr rsPool rsM off i ≤ i * 2 ^ arRMaxF := by
  induction i with
  | zero => simp [ruleBt8]
  | succ i ih =>
    rw [ruleBt8_succ, Nat.succ_mul]
    have h1 := ih (fun t ht => hmax t (Nat.lt_succ_of_lt ht))
    have h2 : 2 ^ flipCount flippedArr (symListAt rsPool (rsM.getD (off + i) 0#32).toNat) ≤
        2 ^ arRMaxF := Nat.pow_le_pow_right (by decide) (hmax i (Nat.lt_succ_self i))
    omega

public theorem pass1_bv64_bt_step {bt : BitVec 64} {f : BitVec 32}
    (hf : f.toNat ≤ arRMaxF) (hbt : bt.toNat + 2 ^ f.toNat < 2 ^ 64) :
    (bt + (1#64 <<< (BitVec.setWidth 64 f))).toNat = bt.toNat + 2 ^ f.toNat := by
  have hf64 : (BitVec.setWidth 64 f).toNat = f.toNat := bv64_zext32 f
  have hshl : (1#64 <<< (BitVec.setWidth 64 f)).toNat = 2 ^ f.toNat := by
    rw [bv_c0_toNat_shiftLeft_bv, hf64, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hf) (by decide))]
  rw [BitVec.toNat_add, hshl, Nat.mod_eq_of_lt hbt]

public theorem pass1_bv64_bw_step {bw : BitVec 64} {f mlen : BitVec 32}
    (hf : f.toNat ≤ arRMaxF) (hbw : bw.toNat + 2 ^ f.toNat * (mlen.toNat + 1) < 2 ^ 64) :
    (bw + (1#64 <<< (BitVec.setWidth 64 f)) * (BitVec.setWidth 64 mlen + 1#64)).toNat =
      bw.toNat + 2 ^ f.toNat * (mlen.toNat + 1) := by
  have hf64 : (BitVec.setWidth 64 f).toNat = f.toNat := bv64_zext32 f
  have hm64 : (BitVec.setWidth 64 mlen).toNat = mlen.toNat := bv64_zext32 mlen
  have hshl : (1#64 <<< (BitVec.setWidth 64 f)).toNat = 2 ^ f.toNat := by
    rw [bv_c0_toNat_shiftLeft_bv, hf64, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hf) (by decide))]
  have hm1 : (BitVec.setWidth 64 mlen + 1#64).toNat = mlen.toNat + 1 := by
    rw [BitVec.toNat_add, hm64, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (lt_trans (Nat.add_lt_add_right mlen.isLt 1) (by decide))]
  have hmul : ((1#64 <<< (BitVec.setWidth 64 f)) * (BitVec.setWidth 64 mlen + 1#64)).toNat =
      2 ^ f.toNat * (mlen.toNat + 1) := by
    rw [BitVec.toNat_mul, hshl, hm1, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hmul, Nat.mod_eq_of_lt hbw]

end LeanQbe.T.Examples.Arisca.Proofs.Poly
