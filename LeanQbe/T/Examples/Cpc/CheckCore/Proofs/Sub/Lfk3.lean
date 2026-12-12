/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Lfk2
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
import LeanQbe.T.Native.Std3Guard
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int
import Init.Omega
meta import Lean
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Linear Arithmetic (`LFK1` / `ORD1`) Sub-Checker WP Proofs, Part 3 (`Sub.Lfk3`)

FrameCalc `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) WP proofs for:
1. `cpc_lin_mul_i64` (`cpc_lin_mul_i64_wp`)
2. `cpc_validate_vmap` (`cpc_validate_vmap_wp`)
3. `cpc_justify_lfk_hyp` (`cpc_justify_lfk_hyp_wp`)
4. Fast-mode scratch init (`lfk_fast_carve`, `lfk_fast_uncarve`, `wp_lfk_fast_init`)
5. `cpc_check_ord_edges` (`cpc_check_ord_edges_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 4b. `cpc_lin_mul_i64_wp` & `cpc_validate_vmap_wp` -/

private theorem int_mul_bound_2_28 {a b : Int}
    (ha1 : -0x10000000 < a) (ha2 : a < 0x10000000)
    (hb1 : -0x10000000 < b) (hb2 : b < 0x10000000) :
    -(2 ^ 56 : Int) ≤ a * b ∧ a * b < 2 ^ 56 := by
  have ha : a.natAbs < 2 ^ 28 := by omega
  have hb : b.natAbs < 2 ^ 28 := by omega
  have hab : (a * b).natAbs < 2 ^ 28 * 2 ^ 28 := by
    rw [Int.natAbs_mul]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  omega

private theorem lin_const_unpack {x : BitVec 64} (hx : x.toNat < 0x20000000000000) :
    ((1#64 ||| (x <<< 1#64)) >>> 1#64).toNat = x.toNat := by
  change ((1#64 ||| (x <<< (1 : Nat))) >>> (1 : Nat)).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have hor : 1 ||| x.toNat * 2 = x.toNat * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      have h1 : (1 : Nat).testBit (j + 1) = false := by
        rw [Nat.testBit_lt_two_pow]; exact Nat.one_lt_two_pow (by omega)
      rw [h1, Bool.false_or, show x.toNat * 2 + 1 = 2 * x.toNat + 1 by omega,
        show x.toNat * 2 = 2 * x.toNat by omega]
      simp [Nat.testBit_succ, show (2 * x.toNat + 1) / 2 = x.toNat by omega]
  change (1 ||| x.toNat * 2) / 2 = x.toNat; rw [hor]; omega

private theorem bv64_signed_shift_off {num : BitVec 64}
    (hlo : -0x10000000000000 < num.toInt) (hhi : num.toInt < 0x10000000000000) :
    (num + 0x10000000000000#64).toNat < 0x20000000000000 ∧
    ((num + 0x10000000000000#64).toNat : Int) - 0x10000000000000 = num.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢; rw [BitVec.toNat_add]
  change (num.toNat + 0x10000000000000) % 2 ^ 64 < 0x20000000000000 ∧
    (((num.toNat + 0x10000000000000) % 2 ^ 64 : Nat) : Int) - 0x10000000000000 = _
  split at hlo <;> split at hhi <;> simp_all <;> omega

private theorem bv64_mul_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 62 : Int) ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < 2 ^ 62) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem bv64_gt_neg28 {x : BitVec 64}
    (h : BitVec.sle x (-268435456#64) = false) : -0x10000000 < x.toInt := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ x.toInt ≤ -268435456 at h; omega

private theorem bv64_lt_pos28 {x : BitVec 64}
    (h : BitVec.sle 268435456#64 x = false) : x.toInt < 0x10000000 := by
  rw [BitVec.sle_eq_decide, decide_eq_false_iff_not] at h
  change ¬ 268435456 ≤ x.toInt at h; omega

private theorem bv64_shl2_one_add {v : Val i64} (hv : 4 * (1 + v.toNat) < 2 ^ 64) :
    ((1 + v) <<< OfNat.ofNat 2).toNat = 4 * (1 + v.toNat) := by
  change ((1#64 + v) <<< 2#64).toNat = _
  rw [BitVec.shiftLeft_eq', show (2#64).toNat = 2 from rfl, BitVec.toNat_shiftLeft,
    BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq]
  omega

private theorem wp_join_grp_l3 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hbody : ∀ xs m', P xs m' → wp Γ Q X (body xs) m')
    (hentry : ∀ J : Cont ts, (∀ xs m', P xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons body .nil) entry) m := by
  dsimp only [wp]; intro ⟨J, ⟨⟩⟩ hc
  exact hentry J fun xs m' hp => hc.1 xs m' (hbody xs m' hp)

public theorem cpc_lin_mul_i64_wp (Γ : Env) :
    ∀ xs m Q X, cpcLinMulI64Spec xs m Q X →
      Func.wp Γ cpc_lin_mul_i64_body xs m Q X := by
  rintro ⟨a, b, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp cpc_lin_mul_i64_body
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    all_goals ftactic => try exact hret0
    ftactic =>
      have haLo : -0x10000000000000 < a.toInt := bv64_gt_neg52 (by assumption)
      have haHi : a.toInt < 0x10000000000000 := bv64_lt_pos52 (by assumption)
      have hbLo : -0x10000000000000 < b.toInt := bv64_gt_neg52 (by assumption)
      have hbHi : b.toInt < 0x10000000000000 := bv64_lt_pos52 (by assumption)
      refine wp_join_grp_mem (fun (prod, ()) =>
        -0x10000000000000 < prod.toInt ∧ prod.toInt < 0x10000000000000 ∧
        prod.toInt = a.toInt * b.toInt) ?_ ?_
    · ftactic => rintro ⟨prod, ⟨⟩⟩ ⟨hpLo, hpHi, hpEq⟩
      fsteps
      tactic =>
        apply hQ; intro _
        obtain ⟨hshLt, hshEq⟩ := bv64_signed_shift_off hpLo hpHi
        have hu : ((1#64 ||| ((prod + 0x10000000000000#64) <<< 1#64)) >>> 1#64).toNat =
            (prod + 0x10000000000000#64).toNat :=
          lin_const_unpack hshLt
        change -0x10000000000000 <
            (((1#64 ||| ((prod + 0x10000000000000#64) <<< 1#64)) >>> 1#64).toNat : Int) -
              0x10000000000000 ∧
          (((1#64 ||| ((prod + 0x10000000000000#64) <<< 1#64)) >>> 1#64).toNat : Int) -
              0x10000000000000 < 0x10000000000000 ∧
          ((1#64 ||| ((prod + 0x10000000000000#64) <<< 1#64)) >>> 1#64).toNat <
              0x20000000000000 ∧
          (((1#64 ||| ((prod + 0x10000000000000#64) <<< 1#64)) >>> 1#64).toNat : Int) -
              0x10000000000000 = a.toInt * b.toInt
        rw [hu, hshEq, hpEq]; exact ⟨by omega, by omega, hshLt, rfl⟩
    · ftactic => rintro Jp hJp
      fsteps_nogrp
      · tactic =>
          have ha1 : a = 1#64 := by assumption
          have h1 : a.toInt = 1 := by rw [ha1]; decide
          exact ⟨hbLo, hbHi, by rw [h1, Int.one_mul]⟩
      · ftactic =>
          refine wp_join_grp_l3 (fun xs m' => Jp xs m') (fun _ _ h => h) fun Jp1 _ => ?_
          sym =>
            fsteps_nogrp
            · tactic =>
                have haN : a = (-1#64) := by assumption
                have hN : a.toInt = -1 := by rw [haN]; decide
                have hneg := bv64_neg_toInt_exact (a := b) (by omega) (by omega)
                exact ⟨by omega, by omega, by rw [hneg, hN]; omega⟩
            · ftactic =>
                refine wp_join_grp_l3 (fun xs m' => Jp1 xs m') (fun _ _ h => h) fun Jp2 _ => ?_
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      have hb1 : b = 1#64 := by assumption
                      have h1 : b.toInt = 1 := by rw [hb1]; decide
                      exact ⟨haLo, haHi, by rw [h1, Int.mul_one]⟩
                  · ftactic =>
                      refine wp_join_grp_l3 (fun xs m' => Jp2 xs m') (fun _ _ h => h)
                        fun _ _ => ?_
                      sym =>
                        fsteps_nogrp
                        · tactic =>
                            have hbN : b = (-1#64) := by assumption
                            have hN : b.toInt = -1 := by rw [hbN]; decide
                            have hneg := bv64_neg_toInt_exact (a := a) (by omega) (by omega)
                            exact ⟨by omega, by omega, by rw [hneg, hN]; omega⟩
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic =>
                            have ha28L := bv64_gt_neg28
                              (by assumption : BitVec.sle a (-268435456#64) = false)
                            have ha28H := bv64_lt_pos28
                              (by assumption : BitVec.sle 268435456#64 a = false)
                            have hb28L := bv64_gt_neg28
                              (by assumption : BitVec.sle b (-268435456#64) = false)
                            have hb28H := bv64_lt_pos28
                              (by assumption : BitVec.sle 268435456#64 b = false)
                            have ⟨hmLo, hmHi⟩ := int_mul_bound_2_28 ha28L ha28H hb28L hb28H
                            have hmul := bv64_mul_toInt_exact (a := a) (b := b)
                              (by omega) (by omega)
                            have hpLo := bv64_gt_neg52
                              (by assumption : BitVec.sle (a * b) (-4503599627370496#64) = false)
                            have hpHi := bv64_lt_pos52
                              (by assumption : BitVec.sle 4503599627370496#64 (a * b) = false)
                            exact ⟨hpLo, hpHi, hmul⟩

private theorem wp_call_aux_rd32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {aBase aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {base : BitVec 64} {bs : List UInt8} (baseByte : Nat) {R : Mem 64 → Prop}
    (hm : (bytes base bs ⋆ R) m)
    (hsub : aBase.val = base + BitVec.ofNat 64 baseByte)
    (hfit : base.toNat + bs.length < 2 ^ 64)
    (hbnd : baseByte + aOff.val.toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (auxRd32 bs (baseByte + aOff.val.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_aux_rd32" (aBase, aOff, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  exact hAux32 _ m _ X ⟨base, bs, baseByte, R, hsub, hfit, hbnd, hm, hk⟩

public theorem cpc_validate_vmap_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec) :
    ∀ xs m Q X, cpcValidateVmapSpec xs m Q X →
      Func.wp Γ cpc_validate_vmap_body xs m Q X := by
  rintro ⟨workPtr, vmapPtr, nVars, startIdx, arithSort, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, st, vmapOff, F,
     hctx, hstEq, hstLe, hnvLe, _hasLe, hvmPtr, hvmBnd, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := by
    have h1 := hdag.2.2; simp only [↓reduceIte] at h1; exact h1.2.1
  have htotN_lt : p.header.nNodes.toNat + c.header.nNodesX.toNat < noneId.toNat := by
    have h1 := hdag.2.2; simp only [↓reduceIte] at h1; rw [hpHdr, hcHdr]; exact h1.2.2.2.2
  have hstIn0 : st.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : st.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstTotN : st.total_nodes.toNat = (⟨p, c⟩ : DagView).nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState, DagView.nNodes]
    rw [hnP, hnC, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htotN_lt (by decide))]
  have hnbEq : rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes := by
    unfold rawNodeBound DagView.nNodes; simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have hmSt : (bytes workPtr st.toBytes ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  let d : DagView := ⟨p, c⟩
  let auxOff := c.header.layout.auxOff
  unfold Func.wp cpc_validate_vmap_body
  refine wp_load_state_0 hmSt rfl ?_; c0_hstraight
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (v, ()) ml =>
      m = ml ∧ startIdx.toNat ≤ v.toNat ∧ v.toNat ≤ nVars.toNat ∧
      ∀ k, k < v.toNat - startIdx.toNat →
        let vt := UInt32.ofNat (auxRd32 (cert.drop (auxOff + vmapOff))
          (4 * (1 + startIdx.toNat + k))).toNat
        vt.toNat < d.nNodes ∧
        (if arithSort = 0#64 then d.nodeSortExt vt.toNat = .int
         else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real))
    (fun (v, ()) _ => nVars.toNat - v.toNat)
    (fun J hJ => by
      c0_hstraight
      exact hJ (startIdx, ()) m ⟨rfl, Nat.le_refl _, hstLe, fun _ hk => by omega⟩)
    (fun _ ⟨v, ⟨⟩⟩ ml ⟨hml, hvGe, hvLe, hvInv⟩ ih => ?_)
  rcases hml with rfl
  try dsimp only [Blocks.get]
  c0_hstraight
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · have hvLt : v.toNat < nVars.toNat := by
      dsimp only [Arg.val] at hvLtB; simpa [BitVec.ult] using hvLtB
    c0_hstraight
    have hoffEq := bv64_shl2_one_add (v := v) (by omega)
    refine wp_call_aux_rd32 hAux32 (auxOff + vmapOff) hmCert hvmPtr hcertFit
      (by dsimp only [Arg.val]; rw [hoffEq]; omega) ?_
    c0_hstraight
    refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0) (fun htidLtB => ?_)
    let offBv : Val i64 := (Arg.var (((1 : Val i64) + v) <<< OfNat.ofNat 2, ()).fst).val
    have hoffBv : offBv.toNat = 4 * (1 + v.toNat) := hoffEq
    let tidBv := auxRd32 cert (auxOff + vmapOff + offBv.toNat)
    have htidLt : tidBv.toNat < d.nNodes := by
      dsimp only [Arg.val] at htidLtB
      rw [BitVec.ule, decide_eq_false_iff_not, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans st.total_nodes.isLt (by decide)), hstTotN] at htidLtB
      exact Nat.lt_of_not_le htidLtB
    have htid32 : (BitVec.setWidth 32 tidBv).toNat = tidBv.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (auxRd32_lt _ _)
    have hnp := hnodePack tidBv.toNat (by rw [haNodesSz]; exact htidLt)
    have hmIn0Cert : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        (bytes workPtr st.toBytes ⋆ F)) m := sep_cast hm (by ac_rfl)
    c0_hstraight
    refine wp_call_node_spack hSpack
      (by dsimp only [Arg.val]; rwa [hstIn0, hstCert])
      (by dsimp only [Arg.val]; rw [hstIn0, hstCert]; exact hmIn0Cert)
      (by dsimp only [Arg.val]; change (BitVec.setWidth 32 tidBv).toNat < _; rw [htid32, hnbEq]
          exact htidLt)
      (by dsimp only [Arg.val]; change (rawNodeRec in0 cert (BitVec.setWidth 32
            tidBv).toNat).sort_id.toNat < _; rw [htid32]; exact hnp.1) ?_
    c0_hstraight
    have hspMatch : SortPackMatches (d.nodeSortExt tidBv.toNat)
        (rawNodeSpack in0 cert (BitVec.setWidth 32 tidBv).toNat) := by
      rw [htid32]; exact hnp.2.2
    have hv1 : (v + (1 : Val i64)).toNat = v.toNat + 1 := by bv_omega
    refine wp_join_grp_mem (fun _ =>
        if arithSort = 0#64 then d.nodeSortExt tidBv.toNat = .int
        else d.nodeSortExt tidBv.toNat = .int ∨ d.nodeSortExt tidBv.toNat = .real)
      (fun _ hsortOk => ?_) (fun _ hJb => ?_)
    · c0_hstraight
      refine ih (v + (1 : Val i64), ()) m (by dsimp only; rw [hv1]; omega)
        ⟨rfl, by rw [hv1]; omega, by rw [hv1]; omega, fun k hk => ?_⟩
      rw [hv1] at hk
      by_cases hke : k < v.toNat - startIdx.toNat
      · exact hvInv k hke
      · have hkEq : k = v.toNat - startIdx.toNat := by omega
        subst hkEq
        have hidx : 4 * (1 + startIdx.toNat + (v.toNat - startIdx.toNat)) = offBv.toNat := by
          rw [hoffBv]; omega
        have hrdEq : auxRd32 (cert.drop (auxOff + vmapOff))
            (4 * (1 + startIdx.toNat + (v.toNat - startIdx.toNat))) = tidBv := by
          rw [auxRd32_drop, hidx]
        have hu32 : (UInt32.ofNat tidBv.toNat).toNat = tidBv.toNat := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)]
        dsimp only; rw [hrdEq, hu32]; exact ⟨htidLt, hsortOk⟩
    · refine wp_jnz_split' (fun has0B => ?_) (fun hasNeB => ?_)
      · have has0 : arithSort = 0#64 := of_decide_eq_true has0B
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0) (fun hspEqB => ?_)
        have hspI : rawNodeSpack in0 cert (BitVec.setWidth 32 tidBv).toNat =
            0x0000000100000000#64 := bne_eq_false_iff_eq.mp hspEqB
        c0_hstraight; exact hJb () (by simp [has0, hspMatch.2.1.mp hspI])
      · have hasNe : arithSort ≠ 0#64 := of_decide_eq_false hasNeB
        c0_hstraight
        refine wp_jnz_split' (fun _ => ?_) (fun hEqIB => ?_)
        · c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nobound; exact hret0) (fun hEqRB => ?_)
          have hspR : rawNodeSpack in0 cert (BitVec.setWidth 32 tidBv).toNat =
              0x0000000200000000#64 := bne_eq_false_iff_eq.mp hEqRB
          c0_hstraight; exact hJb () (by simp [hasNe, hspMatch.2.2.1.mp hspR])
        · have hspI : rawNodeSpack in0 cert (BitVec.setWidth 32 tidBv).toNat =
              0x0000000100000000#64 := bne_eq_false_iff_eq.mp hEqIB
          c0_hstraight; exact hJb () (by simp [hasNe, hspMatch.2.1.mp hspI])
  · have hvEq : v.toNat = nVars.toNat := by
      dsimp only [Arg.val] at hvGeB
      rw [BitVec.ult, decide_eq_false_iff_not] at hvGeB; omega
    c0_hfast_nobound
    refine hQ 1#64 (Or.inr rfl) fun _ vt hvt => ?_
    unfold auxVmapTids at hvt
    rcases List.mem_map.mp hvt with ⟨k, hkMem, rfl⟩
    rw [List.mem_range, ← hvEq] at hkMem
    exact hvInv k hkMem

/-! ## 5. `cpc_justify_lfk_hyp_wp` -/

private theorem wp_jnz_err {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {cond : Arg Val .bool} {rv : Arg Val i64} {eF : Expr Val Cont [i64]} (herr : Q (rv.val, ()) m)
    (hf : cond.val = false → wp Γ Q X eF m) : wp Γ Q X (.jnz cond (.ret (rv, ())) eF) m :=
  wp_jnz_split' (fun _ => by rw [wp_ret]; exact herr) hf

private theorem wp_load_u32_arr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (i32.bytes * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.load i32 a k) m :=
  FC.C0Stepper.wp_load_of Γ Q X i32 a k m (xs[i]'hi)
    (ha ▸ loadVal_array (t := i32) (by decide) hi hm) hk

private theorem bv64_sub1_toNat {x : Val i64} (hx : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = x.toNat - 1
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hx))]; rfl

private theorem u16_eq_of_bv32 {u v : UInt16}
    (h : BitVec.ofNat 32 u.toNat = BitVec.ofNat 32 v.toNat) : u = v := by
  have hu : u.toNat < 2 ^ 16 := u.toBitVec.isLt; have hv : v.toNat < 2 ^ 16 := v.toBitVec.isLt
  apply UInt16.toNat_inj.mp; have h2 := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hu (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans hv (by decide))] at h2

private theorem ar_eq_of_bv32 {ar want : ArityCode}
    (h : BitVec.ofNat 32 ar.toUInt16.toNat = BitVec.ofNat 32 want.toUInt16.toNat) : ar = want := by
  have h2 := congrArg BitVec.toNat h
  cases hca : ar <;> cases hcw : want <;> simp [hca, hcw, ArityCode.toUInt16] at h2 ⊢

private theorem rawResolvePrems?_mem_of_mem {stepIdx : Nat} {fw : List (BitVec 32)}
    (hstepLe : stepIdx ≤ fw.length) :
    ∀ {prems : List FactId} {premTerms : List TermId} {pf : FactId},
      rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) prems = some premTerms → pf ∈ prems →
      ∃ (hpfLt : pf.toNat < fw.length),
        pf.toNat < stepIdx ∧ UInt32.ofBitVec (fw[pf.toNat]'hpfLt) ∈ premTerms
  | [], _, _, _, hmem => nomatch hmem
  | q :: rest, premTerms, pf, hres, hmem => by
    unfold rawResolvePrems? at hres; by_cases hqLt : q.toNat < stepIdx
    · simp only [hqLt, ↓reduceIte] at hres
      have hqF : q.toNat < fw.length := Nat.lt_of_lt_of_le hqLt hstepLe
      rw [decodeRawFacts_getElem? fw stepIdx q.toNat hqLt] at hres
      have hgd : fw.getD q.toNat 0xFFFFFFFF#32 = fw[q.toNat]'hqF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hqF, Option.getD_some]
      rw [hgd] at hres; by_cases hnone : fw[q.toNat]'hqF = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases htail : rawResolvePrems? stepIdx (decodeRawFacts fw stepIdx) rest with
        | none => simp [htail] at hres
        | some tids =>
          simp only [htail, Option.some.injEq] at hres; subst hres
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact ⟨hqF, hqLt, List.mem_cons_self ..⟩
          · rcases rawResolvePrems?_mem_of_mem hstepLe htail hrest with ⟨h1, h2, h3⟩
            exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩
    · simp [hqLt] at hres

private theorem or_node_inline2_props {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur : BitVec 32} {P : Nat → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 2#32) :
    let d : DagView := ⟨p, c⟩; let nr := rawNodeRec in0 cert cur.toNat
    nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes ∧
    (P nr.a0.toNat → DagOrHasDisjunct d P cur.toNat) ∧
    (DagOrHasDisjunct d P nr.a1.toNat → DagOrHasDisjunct d P cur.toNat) := by
  dsimp only
  rcases dagView_nodeRec?_of_lt hcur with ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hIn2, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .inline2 := ar_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hIn2 hwnrAr with ⟨hbad, _⟩ | ⟨_, ha0Lt, ha1Lt⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec],
      show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]]
  exact ⟨Nat.lt_trans ha0Lt hcur, Nat.lt_trans ha1Lt hcur,
    fun hP => .inline2Left hcur hwnr hwnrOp hwnrAr (Nat.lt_trans ha0Lt hcur) hP,
    fun hT => .inline2Right hcur hwnr hwnrOp hwnrAr hT⟩

private theorem wp_pool_or_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {cur k : BitVec 32} {P : Nat → Prop}
    {aPbase aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hcur : cur.toNat < (⟨p, c⟩ : DagView).nNodes)
    (hop : ((rawNodeRec in0 cert cur.toNat).op_ar &&& 0xFFFF#32) = 10#32)
    (har : ((rawNodeRec in0 cert cur.toNat).op_ar >>> 16) = 3#32)
    (hk : k.toNat < (rawNodeRec in0 cert cur.toNat).a1.toNat)
    (hpbase : aPbase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤
      cur.toNat)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = (rawNodeRec in0 cert cur.toNat).a0.toNat + k.toNat)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hcont : ∀ lk : BitVec 32, lk.toNat < (⟨p, c⟩ : DagView).nNodes →
      (P lk.toNat → DagOrHasDisjunct ⟨p, c⟩ P cur.toNat) → wp Γ Q X (cont (lk, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "cpc_rd_u32" (aPbase, aIdx, ()) cont) m := by
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, _, _⟩
  rcases dagView_nodeRec?_of_lt hcur with ⟨wnr, hwnr⟩
  rcases nodeRec_bounds_of_rawDagCtx hctx hcur hwnr with
    ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hPool, _⟩
  have hwnrOp : wnr.op = NodeOp.or.toUInt16 := u16_eq_of_bv32 (by rw [← hopEq, hop]; rfl)
  have hwnrAr : wnr.ar = .pooled := ar_eq_of_bv32 (by rw [← harEq, har]; rfl)
  rcases hPool hwnrAr with ⟨_, ⟨hbad, _⟩ | ⟨_, _, hchildLt⟩⟩
  · rw [hwnrOp] at hbad; cases hbad
  rw [show (rawNodeRec in0 cert cur.toNat).a1.toNat = wnr.a1.toNat by
        rw [ha1Eq, UInt32.toNat_toBitVec]] at hk
  rw [show (rawNodeRec in0 cert cur.toNat).a0.toNat = wnr.a0.toNat by
        rw [ha0Eq, UInt32.toNat_toBitVec]] at haIdx
  have hidxLt : wnr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode cur.toNat).size := by
    omega
  have hchildCur : (((⟨p, c⟩ : DagView).poolForNode cur.toNat)[wnr.a0.toNat + k.toNat]'hidxLt).toNat
      < (⟨p, c⟩ : DagView).nNodes := Nat.lt_trans (hchildLt k.toNat hk hidxLt) hcur
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  by_cases hge : (probHdrAt in0).toWire.nNodes.toNat ≤ cur.toNat
  · have hnotLt : ¬ cur.toNat < p.nodes.size := by rw [hnP, hpHdr]; omega
    simp only [DagView.poolForNode, hnotLt, ↓reduceIte] at hidxLt hchildCur
    rcases cert_poolX_eq_u32AtBytes hctx.2.2.1 hidxLt with ⟨_hmod4, _hbnd, hword⟩
    have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
    refine ⟨certPtr, cert, c.header.layout.poolXOff / 4, bytes in0Ptr in0 ⋆ R,
      by simp only [hpbase, decide_eq_true hge, rawLocalPoolBase, ↓reduceIte, ← hcHdr]
         congr 2; omega,
      hdagC.2.1, by rw [haIdx]; omega, sep_cast hm (by ac_rfl), ?_⟩
    have hlkNat : (BitVec.ofNat 32
        (u32AtBytes cert (c.header.layout.poolXOff / 4 + aIdx.val.toNat))).toNat =
        (c.poolX[wnr.a0.toNat + k.toNat]'hidxLt).toNat := by
      rw [hword, ← haIdx, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    exact hcont _ (hlkNat ▸ hchildCur) fun hP =>
      .pooled (lk := c.poolX[wnr.a0.toNat + k.toNat]'hidxLt) hcur hwnr hwnrOp hwnrAr hk
        (by simp only [DagView.poolForNode, hnotLt, ↓reduceIte, Array.getElem?_eq_getElem hidxLt])
        hchildCur (hlkNat ▸ hP)
  · have hltP : cur.toNat < p.nodes.size := by rw [hnP, hpHdr]; omega
    simp only [DagView.poolForNode, hltP, ↓reduceIte] at hidxLt hchildCur
    rcases prob_pool_eq_u32AtBytes hctx.2.1 hidxLt with ⟨_hmod4, _hbnd, hword⟩
    refine ⟨in0Ptr, in0, p.header.layout.poolOff / 4, bytes certPtr cert ⋆ R,
      by rw [hpbase, decide_eq_false hge, rawLocalPoolBase, ite_eq_right Bool.false_ne_true,
           ← hpHdr]; congr 2; omega,
      hctx.1.2.1, by rw [haIdx]; omega, sep_cast hm (by ac_rfl), ?_⟩
    have hlkNat : (BitVec.ofNat 32
        (u32AtBytes in0 (p.header.layout.poolOff / 4 + aIdx.val.toNat))).toNat =
        (p.pool[wnr.a0.toNat + k.toNat]'hidxLt).toNat := by
      rw [hword, ← haIdx, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
    exact hcont _ (hlkNat ▸ hchildCur) fun hP =>
      .pooled (lk := p.pool[wnr.a0.toNat + k.toNat]'hidxLt) hcur hwnr hwnrOp hwnrAr hk
        (by simp only [DagView.poolForNode, hltP, ↓reduceIte, Array.getElem?_eq_getElem hidxLt])
        hchildCur (hlkNat ▸ hP)

private theorem lfk_tags_props {nvBv asBv fmBv : BitVec 64}
    (hnv : nvBv.toNat < 2 ^ 32) (has : asBv.toNat ≤ 1) (hfm : fmBv.toNat ≤ 1) :
    let tagPos := ((asBv <<< (1 : Nat)) ||| (fmBv <<< (2 : Nat))) ||| (nvBv <<< (32 : Nat))
    let tagNeg := (((1#64 ||| (asBv <<< (1 : Nat))) ||| (fmBv <<< (2 : Nat))) |||
      (nvBv <<< (32 : Nat)))
    ((tagPos &&& 1#64) != 0#64) = false ∧
    ((tagPos >>> 1) &&& 1#64).toNat = asBv.toNat ∧
    ((tagPos >>> 2) &&& 1#64) = fmBv ∧
    (tagPos >>> 32).toNat = nvBv.toNat ∧
    ((tagNeg &&& 1#64) != 0#64) = true ∧
    ((tagNeg >>> 1) &&& 1#64).toNat = asBv.toNat ∧
    ((tagNeg >>> 2) &&& 1#64) = fmBv ∧
    (tagNeg >>> 32).toNat = nvBv.toNat := by
  have hbit : ∀ {x : BitVec 64} {k i : Nat}, x.toNat < 2 ^ k → k ≤ i → x.getLsbD i = false :=
    fun hx hki => Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hki))
  have hb0 : ∀ (b : BitVec 64), b.toNat ≤ 1 → ∀ i, 1 ≤ i → b.getLsbD i = false :=
    fun b hb i hi => hbit (k := 1) (by omega) hi
  have hElem : ∀ {x : BitVec 64} {k i : Nat} (hi : i < 64), x.toNat < 2 ^ k → k ≤ i →
      x[i] = false := fun hi hx hki => by rw [← BitVec.getLsbD_eq_getElem]; exact hbit hx hki
  have hp0 : ((((asBv <<< (1 : Nat)) ||| (fmBv <<< (2 : Nat))) ||| (nvBv <<< (32 : Nat))) &&&
      1#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [hbit (x := 1#64) (k := 1) (by decide) (by omega), Bool.and_false]
  have hn1 : (((((1#64 ||| (asBv <<< (1 : Nat))) ||| (fmBv <<< (2 : Nat))) |||
      (nvBv <<< (32 : Nat)))) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · rw [hbit (x := 1#64) (k := 1) (by decide) (by omega), Bool.and_false]
  have h1 : ∀ (c0 : BitVec 64), c0.toNat ≤ 1 →
      (((((c0 ||| (asBv <<< (1 : Nat))) ||| (fmBv <<< (2 : Nat))) ||| (nvBv <<< (32 : Nat))) >>> 1)
        &&& 1#64) = asBv := by
    intro c0 hc0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0; simp [hElem (x := c0) (k := 1) (i := 1) (by decide) (by omega) (by decide)]
    · rw [hbit (x := 1#64) (k := 1) (by decide) (by omega), Bool.and_false,
        hb0 asBv has i (by omega)]
  have h2 : ∀ (c0 : BitVec 64), c0.toNat ≤ 1 →
      (((((c0 ||| (asBv <<< (1 : Nat))) ||| (fmBv <<< (2 : Nat))) ||| (nvBv <<< (32 : Nat))) >>> 2)
        &&& 1#64) = fmBv := by
    intro c0 hc0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0
      simp [hElem (x := c0) (k := 1) (i := 2) (by decide) (by omega) (by decide),
        hElem (x := asBv) (k := 1) (i := 1) (by decide) (by omega) (by decide)]
    · rw [hbit (x := 1#64) (k := 1) (by decide) (by omega), Bool.and_false,
        hb0 fmBv hfm i (by omega)]
  have h3 : ∀ (c0 : BitVec 64), c0.toNat ≤ 1 →
      ((((c0 ||| (asBv <<< (1 : Nat))) ||| (fmBv <<< (2 : Nat))) ||| (nvBv <<< (32 : Nat))) >>> 32)
        = nvBv := by
    intro c0 hc0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h32 : i < 32
    · have hlt : 32 + i < 64 := by omega
      have hsub : 32 + i - 32 = i := by omega
      have hge1 : ¬ (32 + i < 1) := by omega
      have hge2 : ¬ (32 + i < 2) := by omega
      have hge32 : ¬ (32 + i < 32) := by omega
      have hc : c0.getLsbD (32 + i) = false := hbit (x := c0) (k := 1) (by omega) (by omega)
      have ha : asBv.getLsbD (32 + i - 1) = false := hbit (x := asBv) (k := 1) (by omega) (by omega)
      have hf : fmBv.getLsbD (32 + i - 2) = false := hbit (x := fmBv) (k := 1) (by omega) (by omega)
      simp only [hlt, hge1, hge2, hge32, hsub, hc, ha, hf, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_or]
    · have hge : ¬ (32 + i < 64) := by omega
      have hc : c0.getLsbD (32 + i) = false := hbit (x := c0) (k := 1) (by omega) (by omega)
      have hnv0 : nvBv.getLsbD i = false := hbit (x := nvBv) (k := 32) hnv (by omega)
      simp only [hge, hc, decide_false, Bool.false_and, Bool.or_false, hnv0]
  have h0eq : (0#64 ||| (asBv <<< (1 : Nat))) = (asBv <<< (1 : Nat)) := by simp
  have hp1 := h1 0#64 (by decide); rw [h0eq] at hp1
  have hp2 := h2 0#64 (by decide); rw [h0eq] at hp2
  have hp3 := h3 0#64 (by decide); rw [h0eq] at hp3
  exact ⟨by rw [hp0]; rfl, congrArg BitVec.toNat hp1, hp2, congrArg BitVec.toNat hp3,
    by rw [hn1]; rfl, congrArg BitVec.toNat (h1 1#64 (by decide)), h2 1#64 (by decide),
    congrArg BitVec.toNat (h3 1#64 (by decide))⟩

private theorem cpc_justify_lfk_unify
    {workPtr stepPtr vmapPtr nvAndSort hypPtr scratchPtr : Val i64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hSpec : cpcJustifyLfkHypSpec (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ())
      m Q X) :
    let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
    let arithSort := ((nvAndSort >>> 32) &&& 1#64).toNat
    let fmBv := (nvAndSort >>> 33) &&& 1#64
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (R_hyp ScrPred F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let auxOff := c.header.layout.auxOff
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ arithSort ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
       (∃ hypOff : Nat, R_hyp = emp ∧ hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length)) ∧
      (fmBv = 0#64 → ∃ scrLen, ScrPred = region scratchPtr scrLen ∧
        8 * nVars + 64 ≤ scrLen ∧ scratchPtr.toNat ≥ workPtr.toNat + wl.scratchOff ∧
        scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat) ∧
      (fmBv ≠ 0#64 → ∃ htCap remB htWs, ScrPred = LfkFastReady scratchPtr nVars htCap remB htWs ∧
        LfkFastReadyWf workPtr workLen scratchPtr nVars htCap remB htWs) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        R_hyp ⋆ ScrPred ⋆ F) m ∧
      (∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ ScrPred ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagLinHypJustified d premTerms s.header.concl arithSort vmapTids h) →
        Q (r, ()) m') := by
  dsimp only; unfold cpcJustifyLfkHypSpec at hSpec
  by_cases hfm : ((nvAndSort >>> 33) &&& 1#64) = 0#64
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, vmapOff, hypBs, h, scrLen,
      R_hyp, F, hstepPtr, hact, hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd, hhDec, hscrMin, hscrGe,
      hscrEnd, hhypCase, hm, hQ⟩
    exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, vmapOff, hypBs, h,
      R_hyp, region scratchPtr scrLen, F, hstepPtr, hact, hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd,
      hhDec, hhypCase, fun _ => ⟨scrLen, rfl, hscrMin, hscrGe, hscrEnd⟩,
      fun hne => absurd hfm hne, hm, hQ⟩
  · simp only [hfm, ↓reduceIte] at hSpec
    rcases hSpec with ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, vmapOff, hypBs, h,
      htCap, remB, htWs, R_hyp, F, hstepPtr, hact, hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd, hhDec,
      hreadyWf, hhypCase, hm, hQ⟩
    exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, vmapOff, hypBs, h,
      R_hyp, LfkFastReady scratchPtr (nvAndSort &&& 0xFFFFFFFF#64).toNat htCap remB htWs, F,
      hstepPtr, hact, hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd, hhDec, hhypCase,
      fun h0 => absurd h0 hfm, fun _ => ⟨htCap, remB, htWs, rfl, hreadyWf⟩, hm, hQ⟩

private theorem justify_lfk_const_lt {hypBs : List UInt8} {h : Linarith.LinHyp}
    (hkDec : Linarith.decodeKind ((auxRd64 hypBs 0).toNat % 256) = some h.kind)
    (htermsEq : h.terms = (List.range ((auxRd64 hypBs 0).toNat / 256)).map fun j =>
      { var := (auxRd64 hypBs (8 * (1 + 2 * j))).toNat
        coeff := (auxRd64 hypBs (8 * (2 + 2 * j))).toInt })
    (hk1 : (auxRd64 hypBs 0 &&& 0xFF#64) = 1#64)
    (hnt1 : (auxRd64 hypBs 0 >>> (8 : Nat)) = 1#64)
    (htv0 : auxRd64 hypBs 8 = 0#64) :
    h = ⟨.lt, [⟨0, (auxRd64 hypBs 16).toInt⟩]⟩ := by
  have hkind1 : (auxRd64 hypBs 0).toNat % 256 = 1 := by
    have h1 := congrArg BitVec.toNat hk1
    rwa [BitVec.toNat_and, show (0xFF#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h1
  have hntN : (auxRd64 hypBs 0).toNat / 256 = 1 := by
    have h1 := congrArg BitVec.toNat hnt1
    rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
  have hkLt : h.kind = .lt := by rw [hkind1] at hkDec; exact (Option.some.inj hkDec).symm
  cases h with
  | mk kd ts =>
    dsimp only at hkLt htermsEq; subst hkLt; rw [hntN] at htermsEq
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.add_zero] at htermsEq
    change _ = (LinHyp.mk .lt [⟨0, (auxRd64 hypBs 16).toInt⟩])
    rw [htermsEq, congrArg BitVec.toNat htv0]; rfl

public theorem cpc_justify_lfk_hyp_wp (Γ : Env)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hMatch : Γ.Has "cpc_match_lfk_atom" cpcMatchLfkAtomSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec) :
    ∀ xs m Q X, cpcJustifyLfkHypSpec xs m Q X →
      Func.wp Γ cpc_justify_lfk_hyp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ⟨⟩⟩ m Q X hSpec
  rcases cpc_justify_lfk_unify hSpec with
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     vmapOff, hypBs, h, R_hyp, ScrPred, F,
     hstepPtr, hact, hnvPos, hnvLe, hasLe, hvmPtr, hvmBnd, hhDec, hhypCase,
     hfm0, hfm1, hm, hQ⟩
  rcases hact with ⟨hctx, hworkFit, _hwlLe, hstEq, hfactLen, _, _, _, hstepLt, hsAt,
    hposEnc, _, hconclLt, hresPrems⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = (⟨p, c⟩ : DagView).nNodes := by
    dsimp [DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hstepLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, _, _hstep4, _hstepBnd, hnextLe, hhdrMatch, hpremAt, _, _⟩
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
  let arithSort := ((nvAndSort >>> 32) &&& 1#64).toNat
  let fmBv : BitVec 64 := (nvAndSort >>> 33) &&& 1#64
  let auxOff := c.header.layout.auxOff
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, _, _, hconclW, hnPremW, _⟩
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by rw [hnPremW]; rfl
  let MemInv : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      R_hyp ⋆ ScrPred ⋆ F
  have hret0 : ∀ m', MemInv m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hstIn0 : ws.state.in0_ptr = in0Ptr := by rw [hstEq]; rfl
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstFact : ws.state.fact_off = BitVec.ofNat 64 wl.factOff := by rw [hstEq]; rfl
  have hstTotN : ws.state.total_nodes.toNat = d.nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32, htotEq]
  have hnv32 : nVars < 2 ^ 32 := Nat.lt_of_le_of_lt hnvLe (by decide)
  have hfmLe : fmBv.toNat ≤ 1 := by
    dsimp only [fmBv]; rw [BitVec.toNat_and,
      show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rcases lfk_tags_props (nvBv := nvAndSort &&& 0xFFFFFFFF#64)
    (asBv := (nvAndSort >>> 32) &&& 1#64) (fmBv := fmBv) hnv32 hasLe hfmLe with
    ⟨htagPosNeg, htagPosAs, htagPosFm, htagPosNv, htagNegNeg, htagNegAs, htagNegFm, htagNegNv⟩
  have hCallAtom : ∀ {tid : BitVec 32} {tag : BitVec 64} {neg : Bool} {ml : Mem 64}
      {aTid : Arg Val i32} {aTag : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]},
      aTid.val = tid → aTag.val = tag → tid.toNat < d.nNodes →
      ((tag &&& 1#64) != 0#64) = neg →
      ((tag >>> 1) &&& 1#64).toNat = arithSort →
      ((tag >>> 2) &&& 1#64) = fmBv →
      (tag >>> 32).toNat = nVars → MemInv ml →
      (∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → MemInv m' →
        (rc = 1#64 → DagAtomImpliesLinHyp d arithSort
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) neg tid.toNat h) →
        wp Γ Q X (k (rc, ())) m') →
      wp Γ Q X (.call (as := [i64, i32, i64, i64, i64, i64]) "cpc_match_lfk_atom"
        (Arg.var workPtr, aTid, aTag, Arg.var vmapPtr, Arg.var hypPtr,
         Arg.var scratchPtr, ()) k) ml := by
    intro tid tag neg ml aTid aTag k haT haG htidLt hnegEq hasEq hfmEq hnvEq hml hk
    apply wp_call_of_spec; dsimp only [vals]; rw [haT, haG]; dsimp only [Arg.val]; apply hMatch
    unfold cpcMatchLfkAtomSpec; dsimp only; rw [hfmEq]
    by_cases hfm : fmBv = 0#64
    · simp only [hfm, ↓reduceIte]
      rcases hfm0 hfm with ⟨scrLen, hScrEq, hscrMin, hscrGeWl, hscrEnd⟩
      have hhypScr :
          (hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs ∧
            scratchPtr.toNat ≥ workPtr.toNat ∧ 8 * nVars + 64 ≤ scrLen ∧
            scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat) ∨
          (∃ hypOff : Nat, R_hyp = emp ∧ hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
            auxOff + hypOff + hypBs.length ≤ cert.length ∧
            hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length ∧
            scratchPtr.toNat ≥ workPtr.toNat ∧ 8 * nVars + 64 ≤ scrLen ∧
            scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat) := by
        rcases hhypCase with ⟨h1, h2⟩ | ⟨ho, h1, h2, h3, h4⟩
        · exact Or.inl ⟨h1, h2, Nat.le_trans (Nat.le_add_right _ _) hscrGeWl, hscrMin, hscrEnd⟩
        · exact Or.inr ⟨ho, h1, h2, h3, h4,
            Nat.le_trans (Nat.le_add_right _ _) hscrGeWl, hscrMin, hscrEnd⟩
      have hmSplit : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆
          (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ F)) ml :=
        sep_cast hml (by dsimp only [MemInv]; rw [hScrEq]; ac_rfl)
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws.state, vmapOff, hypBs, h, scrLen, R_hyp, _,
        hctx, hworkFit, hstEq,
        by rw [hnvEq]; exact hnvPos, by rw [hnvEq]; exact hnvLe, htidLt, hvmPtr,
        by rw [hnvEq]; exact hvmBnd, hhDec, by rw [hnvEq]; exact hhypScr,
        hmSplit, fun rc m' hrc01 hm' hrcOk => ?_⟩
      have hmFold : MemInv m' := sep_cast hm' (by dsimp only [MemInv]; rw [hScrEq]; ac_rfl)
      exact hk rc m' hrc01 hmFold fun h1 => by simpa only [hnegEq, hasEq, hnvEq] using hrcOk h1
    · simp only [hfm, ↓reduceIte]
      rcases hfm1 hfm with ⟨htCap, remB, htWs, hScrEq, hreadyWf⟩
      have hmSplit : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          R_hyp ⋆ LfkFastReady scratchPtr (tag >>> 32).toNat htCap remB htWs ⋆
          (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ F)) ml :=
        sep_cast hml (by dsimp only [MemInv]; rw [hnvEq, hScrEq]; ac_rfl)
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, ws.state, vmapOff, hypBs, h, htCap, remB, htWs, R_hyp, _,
        hctx, hworkFit, hstEq,
        by rw [hnvEq]; exact hnvPos, by rw [hnvEq]; exact hnvLe, htidLt, hvmPtr,
        by rw [hnvEq]; exact hvmBnd, hhDec, by rw [hnvEq]; exact hreadyWf, hhypCase,
        hmSplit, fun rc m' hrc01 hm' hrcOk => ?_⟩
      have hmFold : MemInv m' := sep_cast hm' (by dsimp only [MemInv]; rw [hnvEq, hScrEq]; ac_rfl)
      exact hk rc m' hrc01 hmFold fun h1 => by simpa only [hnegEq, hasEq, hnvEq] using hrcOk h1
  rcases decodeOneLfkHyp_unpack hhDec with ⟨hhLen8, hhLenNt, hkDec, htermsLen, htermsEq⟩
  have hmHyp0 : (bytes certPtr cert ⋆ R_hyp ⋆
      (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        ScrPred ⋆ F)) m := sep_cast hm (by ac_rfl)
  unfold Func.wp cpc_justify_lfk_hyp_body
  refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmHyp0
    (by change 0 + 8 ≤ hypBs.length; exact hhLen8) ?_
  refine wp_join_grp_mem (fun _ => True) (fun _ _ => ?_) (fun _ hJhom => ?_)
  · have hmSt0 : (bytes workPtr ws.state.toBytes ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ ScrPred ⋆ F)) m := sep_cast hm (by ac_rfl)
    have hmCert0 : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ ScrPred ⋆ F)) m := sep_cast hm (by ac_rfl)
    have hmSh0 := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert0
    refine wp_load_state_0 hmSt0 rfl ?_; c0_hstraight
    refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
    c0_hstraight
    refine wp_load_bytes_off 4 rfl (by decide) hmSh0 (congrArg (· + 4#64) hstepPtr)
      (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
    c0_hstraight
    refine wp_load_bytes_off 8 rfl (by decide) hmSh0 (congrArg (· + 8#64) hstepPtr)
      (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
    c0_hstraight
    refine wp_load_state_u64 48 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
    c0_hstraight; rw [hstIn0, hstCert, hstFact]
    refine wp_loop_inv (ts := [i32])
      (fun (pIdx, ()) ml => pIdx.toNat ≤ sh.n_prem.toNat ∧ MemInv ml)
      (fun (pIdx, ()) _ => sh.n_prem.toNat - pIdx.toNat)
      (fun _ hJloop => by c0_hfast_nogrp_nobound; exact hJloop (0#32, ()) m ⟨Nat.zero_le _, hm⟩)
      (fun _ ⟨pIdx, ⟨⟩⟩ mAfterP ⟨hpLe, hmAfterP⟩ ihP => ?_)
    dsimp only [Blocks.get_here]; c0_hstraight
    refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => ?_)
    · have hpLt : pIdx.toNat < sh.n_prem.toNat := by
        dsimp only [Arg.val] at hpLtB; simpa [BitVec.ult] using hpLtB
      have hpLtSz : pIdx.toNat < s.prems.size := by omega
      c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
      have h4pNat : ((4 : Val i64) + BitVec.setWidth 64 pIdx).toNat = 4 + pIdx.toNat := by
        change (4#64 + BitVec.setWidth 64 pIdx).toNat = _; have := pIdx.isLt
        rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
          bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
      have hmCertL : (bytes certPtr cert ⋆
          (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
            R_hyp ⋆ ScrPred ⋆ F)) mAfterP :=
        sep_cast hmAfterP (by dsimp only [MemInv]; ac_rfl)
      refine ⟨certPtr, cert, stepOff / 4 + pos, _,
        by rw [hstepPtr]; congr 1; congr 1; omega, hcertFit,
        by rw [h4pNat]; omega, hmCertL, ?_⟩
      rw [h4pNat]
      let pid := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + pIdx.toNat)))
      have hpidEq : UInt32.ofBitVec pid = s.prems[pIdx.toNat]'hpLtSz := by
        rw [hpremAt pIdx.toNat hpLtSz, show stepOff / 4 + pos + 4 + pIdx.toNat =
          stepOff / 4 + pos + (4 + pIdx.toNat) by omega]
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat', BitVec.toNat_ofNat]
      have hpidMem : UInt32.ofBitVec pid ∈ s.prems.toList := by
        rw [hpidEq]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hpLtSz)
      rcases rawResolvePrems?_mem_of_mem hstepLeFact hresPrems hpidMem with
        ⟨hpidLtF, _, hftidMem⟩
      have hmFactL : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
            R_hyp ⋆ ScrPred ⋆ F)) mAfterP :=
        sep_cast hmAfterP (by dsimp only [MemInv]; ac_rfl)
      have hmStL : (bytes workPtr ws.state.toBytes ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
            R_hyp ⋆ ScrPred ⋆ F)) mAfterP :=
        sep_cast hmAfterP (by dsimp only [MemInv]; ac_rfl)
      c0_hstraight
      refine wp_load_u32_arr _ pid.toNat hpidLtF hmFactL
        (by dsimp only [Arg.val]; exact u32_idx_addr _ pid) ?_
      have hp1Nat : (pIdx + (1 : Val i32)).toNat = pIdx.toNat + 1 := by
        change (pIdx + 1#32).toNat = _; have := sh.n_prem.isLt
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine wp_join_group (fun _ mNext => MemInv mNext)
        (fun _ ⟨⟩ mNext hmNext => by
          dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
          exact ihP (pIdx + (1 : Val i32), ()) mNext (by dsimp only; omega) ⟨by omega, hmNext⟩)
        (fun _ hJcontP => ?_)
      c0_hstraight
      refine wp_load_state_u32 108 hmStL (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_total_nodes ?_
      c0_hstraight
      refine wp_jnz_split' (fun hftLtB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJcontP () mAfterP hmAfterP)
      have hftLt : (ws.fact[pid.toNat]'hpidLtF).toNat < d.nNodes := by
        rw [← hstTotN]; dsimp only [Arg.val] at hftLtB; simpa [BitVec.ult] using hftLtB
      refine hCallAtom rfl rfl hftLt htagPosNeg htagPosAs htagPosFm htagPosNv hmAfterP
        fun rc m1 _ hm1 hrcOk => ?_
      c0_hstraight
      refine wp_jnz_split'
        (fun hrc1B => by
          c0_hfast_nogrp_nobound
          have hrc1 : rc = 1#64 :=
            of_decide_eq_true (by dsimp only [Arg.val] at hrc1B; exact hrc1B)
          refine hQ 1#64 m1 (Or.inr rfl) hm1 fun _ => Or.inr (Or.inl ⟨_, hftidMem, hftLt, ?_⟩)
          simpa only [Arg.val, UInt32.toNat_ofBitVec] using hrcOk hrc1)
        (fun _ => by c0_hfast_nogrp_nobound; exact hJcontP () m1 hm1)
    · have hmStA : (bytes workPtr ws.state.toBytes ⋆
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
            R_hyp ⋆ ScrPred ⋆ F)) mAfterP :=
        sep_cast hmAfterP (by dsimp only [MemInv]; ac_rfl)
      refine wp_load_state_u32 108 hmStA (congrArg (_ + ·) rfl) (by decide)
        ws.state.slice_total_nodes ?_
      c0_hstraight
      let Pconcl : Nat → Prop := fun ct =>
        DagAtomImpliesLinHyp d arithSort
          (auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)) true ct h
      have hconclNat : sh.concl.toNat = s.header.concl.toNat := by rw [hconclW]; rfl
      refine wp_loop_inv (ts := [i32, i64])
        (fun (cur, _, ()) ml => cur.toNat < d.nNodes ∧
          (DagOrHasDisjunct d Pconcl cur.toNat →
            DagOrHasDisjunct d Pconcl s.header.concl.toNat) ∧ MemInv ml)
        (fun (_, budget, ()) _ => budget.toNat)
        (fun _ hJloop => by
          c0_hfast_nogrp_nobound
          refine hJloop (sh.concl, _, ()) mAfterP
            ⟨by rw [hconclNat]; dsimp only [d]; rw [← htotEq]; exact hconclLt,
             fun h0 => by rwa [← hconclNat], hmAfterP⟩)
        (fun _ ⟨cur, budget, ⟨⟩⟩ ml ⟨hcurLt, hK, hml⟩ ihOr => ?_)
      dsimp only [Blocks.get_here]; c0_hstraight
      refine wp_jnz_split' (fun hbudPosB => ?_)
        (fun _ => by c0_hfast_nogrp_nobound; exact hret0 ml hml)
      have hbudPos : 0 < budget.toNat := by
        dsimp only [Arg.val] at hbudPosB; simpa [BitVec.ult] using hbudPosB
      have hbud'Nat := bv64_sub1_toNat hbudPos
      c0_hstraight
      refine hCallAtom rfl rfl hcurLt htagNegNeg htagNegAs htagNegFm htagNegNv hml
        fun rc m1 _ hm1 hrcOk => ?_
      c0_hstraight
      refine wp_jnz_split'
        (fun hrc1B => by
          c0_hfast_nogrp_nobound
          have hrc1 : rc = 1#64 :=
            of_decide_eq_true (by dsimp only [Arg.val] at hrc1B; exact hrc1B)
          exact hQ 1#64 m1 (Or.inr rfl) hm1
            fun _ => Or.inr (Or.inr (hK (.here hcurLt (hrcOk hrc1)))))
        (fun _ => ?_)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      have hcurRaw : cur.toNat < rawNodeBound true in0 cert := by
        unfold rawNodeBound; simp only [↓reduceIte, ← hinv.2.2.1, ← hinv.2.2.2.1]
        rw [htotEq]; exact hcurLt
      let nr := rawNodeRec in0 cert cur.toNat
      have hFocusCur : ∀ {mx : Mem 64}, MemInv mx →
          ∃ Rx, (bytes (rawNodeAddr in0Ptr certPtr in0 cert cur.toNat) nr.toBytes ⋆ Rx) mx := by
        intro mx hmx
        have hmB : (cpcBufs true in0Ptr in0 certPtr cert ⋆
            (bytes workPtr ws.state.toBytes ⋆
              array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
              R_hyp ⋆ ScrPred ⋆ F)) mx := by
          unfold cpcBufs; simp only [↓reduceIte]
          exact sep_cast hmx (by dsimp only [MemInv]; ac_rfl)
        exact focus_rawNodeRec hdag hcurRaw hmB
      have hmBufs1 : (cpcBufs true in0Ptr in0 certPtr cert ⋆
          (bytes workPtr ws.state.toBytes ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
            R_hyp ⋆ ScrPred ⋆ F)) m1 := by
        unfold cpcBufs; simp only [↓reduceIte]; exact sep_cast hm1 (by dsimp only [MemInv]; ac_rfl)
      refine ⟨true, in0, cert, _, hdag, hcurRaw, hmBufs1, ?_⟩
      obtain ⟨Rnode1, hmNode1⟩ := hFocusCur hm1
      refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
      c0_hstraight
      refine wp_load_bytes_off 8 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
      c0_hstraight; refine wp_jnz_err (hret0 m1 hm1) fun hopOrB => ?_
      have hopOr : (nr.op_ar &&& 0xFFFF#32) = 10#32 :=
        bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopOrB; exact hopOrB)
      c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
      · have har2 : (nr.op_ar >>> 16) = 2#32 :=
          of_decide_eq_true (by dsimp only [Arg.val] at har2B; exact har2B)
        rcases or_node_inline2_props (P := Pconcl) hctx hcurLt hopOr har2 with
          ⟨ha0Lt, ha1Lt, hLeft, hRight⟩
        refine wp_load_bytes_zero rfl (by decide) hmNode1 rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
        refine hCallAtom rfl rfl ha0Lt htagNegNeg htagNegAs htagNegFm htagNegNv hm1
          fun rc2 m2 _ hm2 hrc2Ok => ?_
        c0_hstraight; refine wp_jnz_split'
          (fun hrc2B => by
            c0_hfast_nogrp_nobound
            have hrc2 : rc2 = 1#64 :=
              of_decide_eq_true (by dsimp only [Arg.val] at hrc2B; exact hrc2B)
            exact hQ 1#64 m2 (Or.inr rfl) hm2
              fun _ => Or.inr (Or.inr (hK (hLeft (hrc2Ok hrc2)))))
          (fun _ => ?_)
        obtain ⟨Rnode2, hmNode2⟩ := hFocusCur hm2
        refine wp_load_bytes_off 4 rfl (by decide) hmNode2 (congrArg (_ + ·) rfl)
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
        c0_hfast_nogrp_nobound
        exact ihOr (nr.a1, budget - (1 : Val i64), ()) m2 (by dsimp only; omega)
          ⟨ha1Lt, fun h0 => hK (hRight h0), hm2⟩
      · c0_hstraight; refine wp_jnz_split' (fun har3B => ?_)
          (fun _ => by c0_hfast_nogrp_nobound; exact hret0 m1 hm1)
        have har3 : (nr.op_ar >>> 16) = 3#32 :=
          of_decide_eq_true (by dsimp only [Arg.val] at har3B; exact har3B)
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
        refine ⟨in0, cert,
          bytes workPtr ws.state.toBytes ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
            R_hyp ⋆ ScrPred ⋆ F,
          hdag, sep_cast hm1 (by dsimp only [MemInv]; ac_rfl), ?_⟩
        refine wp_join_grp_l3 (ts := []) (fun _ mAfterH => MemInv mAfterH)
          (fun _ mAfterH hmAfterH => ?_) (fun _ hJhint => ?_)
        · refine wp_loop_inv (ts := [i32]) (fun (k, ()) mk => k.toNat ≤ nr.a1.toNat ∧ MemInv mk)
            (fun (k, ()) _ => nr.a1.toNat - k.toNat)
            (fun _ hJpool => by
              c0_hfast_nogrp_nobound; exact hJpool (0#32, ()) mAfterH ⟨Nat.zero_le _, hmAfterH⟩)
            (fun _ ⟨k, ⟨⟩⟩ mk ⟨hkLe, hmk⟩ ihK => ?_)
          dsimp only [Blocks.get_here]; obtain ⟨RnodeK, hmNodeK⟩ := hFocusCur hmk
          refine wp_load_bytes_off 4 rfl (by decide) hmNodeK (congrArg (_ + ·) rfl)
            (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
          c0_hstraight; refine wp_jnz_split' (fun hkLtB => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact hret0 mk hmk)
          have hkLt : k.toNat < nr.a1.toNat := by
            dsimp only [Arg.val] at hkLtB; simpa [BitVec.ult] using hkLtB
          refine wp_load_bytes_zero rfl (by decide) hmNodeK rfl
            (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
          c0_hstraight
          have ha0kNat : (BitVec.setWidth 64 nr.a0 + BitVec.setWidth 64 k).toNat =
              nr.a0.toNat + k.toNat := by
            have := nr.a0.isLt; have := k.isLt
            rw [BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
              Nat.mod_eq_of_lt (by omega)]
          refine wp_pool_or_rd_u32 (P := Pconcl)
            (R := bytes workPtr ws.state.toBytes ⋆
              array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
              R_hyp ⋆ ScrPred ⋆ F)
            hRd32 hctx hcurLt hopOr har3 hkLt rfl ha0kNat
            (sep_cast hmk (by dsimp only [MemInv]; ac_rfl)) fun lk hlkLt hPoolDisj => ?_
          refine hCallAtom rfl rfl hlkLt htagNegNeg htagNegAs htagNegFm htagNegNv hmk
            fun rc3 m3 _ hm3 hrc3Ok => ?_
          c0_hstraight; refine wp_jnz_split'
            (fun hrc3B => by
              c0_hfast_nogrp_nobound
              have hrc3 : rc3 = 1#64 :=
                of_decide_eq_true (by dsimp only [Arg.val] at hrc3B; exact hrc3B)
              exact hQ 1#64 m3 (Or.inr rfl) hm3
                fun _ => Or.inr (Or.inr (hK (hPoolDisj (hrc3Ok hrc3)))))
            (fun _ => ?_)
          c0_hfast_nogrp_nobound
          have hk1Nat : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
            change (k + 1#32).toNat = _; have := nr.a1.isLt
            rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact ihK (k + (1 : Val i32), ()) m3 (by dsimp only; omega) ⟨by omega, hm3⟩
        · c0_hstraight
          refine wp_load_bytes_off 4 rfl (by decide) hmNode1 (congrArg (_ + ·) rfl)
            (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
          c0_hstraight; refine wp_jnz_split' (fun hhkLtB => ?_)
            (fun _ => by c0_hfast_nogrp_nobound; exact hJhint () m1 hm1)
          have hhkLt : (nvAndSort >>> (34 : Nat)).toNat < nr.a1.toNat := by
            dsimp only [Arg.val] at hhkLtB
            rw [BitVec.ult, decide_eq_true_eq, bv32_setWidth64_toNat] at hhkLtB; exact hhkLtB
          have hhk32 : (BitVec.setWidth 32 (nvAndSort >>> (34 : Nat))).toNat =
              (nvAndSort >>> (34 : Nat)).toNat := by
            have := nr.a1.isLt
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
          refine wp_load_bytes_zero rfl (by decide) hmNode1 rfl
            (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
          c0_hstraight
          have ha0hNat : (BitVec.setWidth 64 nr.a0 + (nvAndSort >>> (34 : Nat))).toNat =
              nr.a0.toNat + (BitVec.setWidth 32 (nvAndSort >>> (34 : Nat))).toNat := by
            have := nr.a0.isLt; have := nr.a1.isLt
            rw [hhk32, BitVec.toNat_add, bv32_setWidth64_toNat, Nat.mod_eq_of_lt (by omega)]
          refine wp_pool_or_rd_u32 (P := Pconcl)
            (k := BitVec.setWidth 32 (nvAndSort >>> (34 : Nat)))
            (R := bytes workPtr ws.state.toBytes ⋆
              array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
              R_hyp ⋆ ScrPred ⋆ F)
            hRd32 hctx hcurLt hopOr har3 (by rw [hhk32]; exact hhkLt) rfl ha0hNat
            (sep_cast hm1 (by dsimp only [MemInv]; ac_rfl)) fun hlk hhlkLt hPoolDisjH => ?_
          refine hCallAtom rfl rfl hhlkLt htagNegNeg htagNegAs htagNegFm htagNegNv hm1
            fun rcH mH _ hmH hrcHOk => ?_
          c0_hstraight; refine wp_jnz_split'
            (fun hrcHB => by
              c0_hfast_nogrp_nobound
              have hrcH : rcH = 1#64 :=
                of_decide_eq_true (by dsimp only [Arg.val] at hrcHB; exact hrcHB)
              exact hQ 1#64 mH (Or.inr rfl) hmH
                fun _ => Or.inr (Or.inr (hK (hPoolDisjH (hrcHOk hrcH)))))
            (fun _ => by c0_hfast_nogrp_nobound; exact hJhint () mH hmH)
  · c0_hstraight
    refine wp_jnz_split' (fun hk1B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJhom () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun hnt1B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJhom () trivial)
    have hnt1 : (auxRd64 hypBs 0).toNat / 256 = 1 := by
      have h1 := congrArg BitVec.toNat (of_decide_eq_true hnt1B)
      change (auxRd64 hypBs 0 >>> (8 : Nat)).toNat = 1 at h1
      rwa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h1
    have hhLen24 : 24 ≤ hypBs.length := by rw [hnt1] at hhLenNt; exact hhLenNt
    refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmHyp0
      (by change 8 + 8 ≤ hypBs.length; omega) ?_
    refine wp_hyp_rd64 hAux64 hcertFit rfl hhypCase hmHyp0
      (by change 16 + 8 ≤ hypBs.length; omega) ?_
    c0_hstraight
    refine wp_jnz_split' (fun htv0B => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJhom () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun htcNegB => ?_)
      (fun _ => by c0_hfast_nogrp_nobound; exact hJhom () trivial)
    c0_hfast_nobound
    have htcNeg : (auxRd64 hypBs 16).toInt < 0 := by
      dsimp only [Arg.val] at htcNegB; rw [BitVec.slt_eq_decide, decide_eq_true_eq] at htcNegB
      exact htcNegB
    have hEq := justify_lfk_const_lt hkDec htermsEq (of_decide_eq_true hk1B)
      (of_decide_eq_true hnt1B) (of_decide_eq_true htv0B)
    exact hQ 1#64 m (Or.inr rfl) hm fun _ => Or.inl ⟨(auxRd64 hypBs 16).toInt, htcNeg, hEq⟩


/-! ## 5b. Fast-Mode Scratch Carve/Uncarve & `wp_lfk_fast_init` -/

public theorem bv64_pack_nv_as_fm_hint {nv asBv fmBv hintBv : BitVec 64}
    (hnv : nv.toNat < 2 ^ 32) (has : asBv.toNat ≤ 1) (hfm : fmBv.toNat ≤ 1) :
    let p := ((nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))) ||| (hintBv <<< (34 : Nat))
    (p &&& 0xFFFFFFFF#64).toNat = nv.toNat ∧
    ((p >>> 32) &&& 1#64).toNat = asBv.toNat ∧
    ((p >>> 33) &&& 1#64) = fmBv := by
  have hbit : ∀ {x : BitVec 64} {k i : Nat}, x.toNat < 2 ^ k → k ≤ i → x.getLsbD i = false :=
    fun hx hki => Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hki))
  have hElem : ∀ {x : BitVec 64} {k i : Nat} (hi : i < 64), x.toNat < 2 ^ k → k ≤ i →
      x[i] = false := fun hi hx hki => by rw [← BitVec.getLsbD_eq_getElem]; exact hbit hx hki
  have h1 : ((((nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))) |||
      (hintBv <<< (34 : Nat))) &&& 0xFFFFFFFF#64) = nv := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h32 : i < 32
    · have hm : (0xFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
        show (2 ^ 32 - 1 : Nat).testBit i = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h32
      have h33 : i < 33 := by omega
      have h34 : i < 34 := by omega
      simp [hm, h32, h33, h34]
    · rw [hbit (x := 0xFFFFFFFF#64) (k := 32) (by decide) (by omega), Bool.and_false,
        hbit (x := nv) (k := 32) hnv (by omega)]
  have h2 : (((((nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))) |||
      (hintBv <<< (34 : Nat))) >>> 32) &&& 1#64) = asBv := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0; simp [hElem (x := nv) (k := 32) (i := 32) (by decide) hnv (by decide)]
    · rw [hbit (x := 1#64) (k := 1) (by decide) (by omega), Bool.and_false,
        hbit (x := asBv) (k := 1) (by omega) (by omega)]
  have h3 : (((((nv ||| (asBv <<< (32 : Nat))) ||| (fmBv <<< (33 : Nat))) |||
      (hintBv <<< (34 : Nat))) >>> 33) &&& 1#64) = fmBv := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    by_cases hi0 : i = 0
    · subst hi0
      simp [hElem (x := nv) (k := 32) (i := 33) (by decide) hnv (by decide),
        hElem (x := asBv) (k := 1) (i := 1) (by decide) (by omega) (by decide)]
    · rw [hbit (x := 1#64) (k := 1) (by decide) (by omega), Bool.and_false,
        hbit (x := fmBv) (k := 1) (by omega) (by omega)]
  exact ⟨congrArg BitVec.toNat h1, congrArg BitVec.toNat h2, h3⟩

private theorem lfk_fast_carve {fscr : BitVec 64} {nVars htCap scrLen : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hhtLo : 16 ≤ htCap) (hhtHi : htCap ≤ 0x1000000)
    (hlen : 1056 + 4 * htCap + 8 * nVars + 64 ≤ scrLen)
    (hfit : fscr.toNat + scrLen < 2 ^ 64)
    (hm : (region fscr scrLen ⋆ R) m) :
    let accOff := 1056 + 4 * htCap
    let remB := scrLen - (accOff + 8 * nVars)
    ∃ (hdr0 : List (BitVec 64)) (dirty0 ht0 : List (BitVec 32)) (acc0 : List (BitVec 64)),
      hdr0.length = 4 ∧ dirty0.length = 256 ∧ ht0.length = htCap ∧ acc0.length = nVars ∧
      (array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 32#64) dirty0 ⋆
        array (t := i32) (fscr + 1056#64) ht0 ⋆
        array (t := i64) (fscr + BitVec.ofNat 64 accOff) acc0 ⋆
        region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) remB ⋆ R) m := by
  dsimp only
  obtain ⟨hdr0, hhdrL, hm1⟩ := region_carve_array64_frame (cnt := 4) (by omega) (by omega) hm
  have h32 : BitVec.ofNat 64 (8 * 4) = 32#64 := rfl
  rw [h32, array64_eq_array] at hm1
  have hm1' : (region (fscr + 32#64) (scrLen - 32) ⋆ (array (t := i64) fscr hdr0 ⋆ R)) m :=
    sep_cast hm1 (by ac_rfl)
  obtain ⟨dirty0, hdirL, hm2⟩ := region_carve_array32_frame (cnt := 256) (by omega) (by omega) hm1'
  have h1056 : fscr + 32#64 + BitVec.ofNat 64 (4 * 256) = fscr + 1056#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h1056] at hm2
  have hm2' : (region (fscr + 1056#64) (scrLen - 32 - 4 * 256) ⋆
      (array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 32#64) dirty0 ⋆ R)) m :=
    sep_cast hm2 (by ac_rfl)
  obtain ⟨ht0, hhtL, hm3⟩ := region_carve_array32_frame (cnt := htCap) (by omega) (by omega) hm2'
  have haccP : fscr + 1056#64 + BitVec.ofNat 64 (4 * htCap) =
      fscr + BitVec.ofNat 64 (1056 + 4 * htCap) := ptr_add_ofNat_assoc ..
  rw [haccP] at hm3
  have hm3' : (region (fscr + BitVec.ofNat 64 (1056 + 4 * htCap))
      (scrLen - 32 - 4 * 256 - 4 * htCap) ⋆
      (array (t := i64) fscr hdr0 ⋆ array (t := i32) (fscr + 32#64) dirty0 ⋆
        array (t := i32) (fscr + 1056#64) ht0 ⋆ R)) m := sep_cast hm3 (by ac_rfl)
  obtain ⟨acc0, haccL, hm4⟩ := region_carve_array64_frame (cnt := nVars) (by omega) (by omega) hm3'
  have hremP : fscr + BitVec.ofNat 64 (1056 + 4 * htCap) + BitVec.ofNat 64 (8 * nVars) =
      fscr + BitVec.ofNat 64 (1056 + 4 * htCap + 8 * nVars) := ptr_add_ofNat_assoc ..
  have hremN : scrLen - 32 - 4 * 256 - 4 * htCap - 8 * nVars =
      scrLen - (1056 + 4 * htCap + 8 * nVars) := by omega
  rw [hremP, hremN, array64_eq_array] at hm4
  exact ⟨hdr0, dirty0, ht0, acc0, hhdrL, hdirL, hhtL, haccL, sep_cast hm4 (by ac_rfl)⟩

private theorem lfk_fast_uncarve {fscr : BitVec 64} {nVars htCap scrLen : Nat}
    {htWs : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hhtHi : htCap ≤ 0x1000000) (hhtL : htWs.length = htCap)
    (hlen : 1056 + 4 * htCap + 8 * nVars + 64 ≤ scrLen)
    (hfit : fscr.toNat + scrLen < 2 ^ 64)
    (hm : (LfkFastReady fscr nVars htCap (scrLen - (1056 + 4 * htCap + 8 * nVars)) htWs ⋆ R) m) :
    (region fscr scrLen ⋆ R) m := by
  obtain ⟨m1, m2, hdisj, hunion, ⟨dirty, acc, hdL, haL, _, hm1⟩, hm2⟩ := (sep_iff ..).mp hm
  have hm0 : (LfkFastScrAt fscr nVars htCap 0 0 (scrLen - (1056 + 4 * htCap + 8 * nVars))
      dirty htWs acc ⋆ R) m := (sep_iff ..).mpr ⟨m1, m2, hdisj, hunion, hm1, hm2⟩
  unfold LfkFastScrAt at hm0; dsimp only at hm0
  let accOff := 1056 + 4 * htCap
  have h1 : (array64 fscr [BitVec.ofNat 64 0, BitVec.ofNat 64 0,
        BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 accOff] ⋆
      (array (t := i32) (fscr + 32#64) dirty ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
        array (t := i64) (fscr + BitVec.ofNat 64 accOff) acc ⋆
        region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars)) ⋆ R))
      m := by rw [array64_eq_array]; exact sep_cast hm0 (by dsimp only [accOff]; ac_rfl)
  have hr1 := sep_mono (P' := region fscr 32)
    (fun _ h => array64_to_region_len (n := 4) rfl (by omega) h) h1
  have h2 : (array (t := i32) (fscr + 32#64) dirty ⋆
      (region fscr 32 ⋆ array (t := i32) (fscr + 1056#64) htWs ⋆
        array (t := i64) (fscr + BitVec.ofNat 64 accOff) acc ⋆
        region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars)) ⋆ R))
      m := sep_cast hr1 (by ac_rfl)
  have hr2 := sep_mono (P' := region (fscr + 32#64) 1024)
    (fun _ h => array_i32_to_region_len (n := 256) hdL (by omega) h) h2
  have h3 : (array (t := i32) (fscr + 1056#64) htWs ⋆
      (region fscr 32 ⋆ region (fscr + 32#64) 1024 ⋆
        array (t := i64) (fscr + BitVec.ofNat 64 accOff) acc ⋆
        region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars)) ⋆ R))
      m := sep_cast hr2 (by ac_rfl)
  have hr3 := sep_mono (P' := region (fscr + 1056#64) (4 * htCap))
    (fun _ h => array_i32_to_region_len (n := htCap) hhtL (by omega) h) h3
  have h4 : (array64 (fscr + BitVec.ofNat 64 accOff) acc ⋆
      (region fscr 32 ⋆ region (fscr + 32#64) 1024 ⋆
        region (fscr + 1056#64) (4 * htCap) ⋆
        region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars)) ⋆ R))
      m := by rw [array64_eq_array]; exact sep_cast hr3 (by ac_rfl)
  have hr4 := sep_mono (P' := region (fscr + BitVec.ofNat 64 accOff) (8 * nVars))
    (fun _ h => array64_to_region_len (n := nVars) haL (by omega) h) h4
  have hm12 : ((region fscr 32 ⋆ region (fscr + 32#64) 1024) ⋆
      (region (fscr + 1056#64) (4 * htCap) ⋆
        region (fscr + BitVec.ofNat 64 accOff) (8 * nVars) ⋆
        region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars)) ⋆ R))
      m := sep_cast hr4 (by ac_rfl)
  rw [region_merge_of_sum (n := 1056) rfl rfl (by decide : 32 + 1024 ≤ 2 ^ 64)] at hm12
  have hm123 : ((region fscr 1056 ⋆ region (fscr + 1056#64) (4 * htCap)) ⋆
      (region (fscr + BitVec.ofNat 64 accOff) (8 * nVars) ⋆
        region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars)) ⋆ R))
      m := sep_cast hm12 (by ac_rfl)
  rw [region_merge_of_sum (n := accOff) rfl rfl (by omega)] at hm123
  have hm1234 : ((region fscr accOff ⋆ region (fscr + BitVec.ofNat 64 accOff) (8 * nVars)) ⋆
      (region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars)) ⋆ R))
      m := sep_cast hm123 (by ac_rfl)
  rw [region_merge_of_sum (n := accOff + 8 * nVars) rfl rfl (by omega)] at hm1234
  have hmAll : ((region fscr (accOff + 8 * nVars) ⋆
      region (fscr + BitVec.ofNat 64 (accOff + 8 * nVars)) (scrLen - (accOff + 8 * nVars))) ⋆ R)
      m := sep_cast hm1234 (by ac_rfl)
  rwa [region_merge_of_sum (n := scrLen) rfl (by omega) (by omega)] at hmAll

private theorem wp_store_u32_l3 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop}
    {v : Arg Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hi : i < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 (4 * i))
    (hcont : ∀ m', (array (t := i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  rw [wp_store]; exact store_array_step base i v.val (by decide) hi hm ha hcont

private theorem bv64_mul4_idx_l3 {v : BitVec 64} (hv : 4 * v.toNat < 2 ^ 64) :
    v * (4 : Val i64) = BitVec.ofNat 64 (4 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change (v * 4#64).toNat = (BitVec.ofNat 64 (4 * v.toNat)).toNat
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv]; omega

private theorem bv64_mul8_idx_l3 {v : BitVec 64} (hv : 8 * v.toNat < 2 ^ 64) :
    v * (8 : Val i64) = BitVec.ofNat 64 (8 * v.toNat) := by
  apply BitVec.eq_of_toNat_eq
  change (v * 8#64).toNat = (BitVec.ofNat 64 (8 * v.toNat)).toNat
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv]; omega

public theorem wp_lfk_fast_init {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    {pW workLen pC vmapPtr nvBv availBv fscr : Val i64}
    {cert : List UInt8} {vmapBase scrLen : Nat} {R : Mem 64 → Prop}
    {body : Tup Val [i64] → Expr Val Cont [i64]}
    {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 : _}
    (hcertFit : pC.toNat + cert.length < 2 ^ 64)
    (hvmPtr : vmapPtr = pC + BitVec.ofNat 64 vmapBase)
    (hvmBnd : vmapBase + 4 * (1 + nvBv.toNat) ≤ cert.length)
    (hnvPos : 0 < nvBv.toNat) (hnvLe : nvBv.toNat ≤ 0x04000001)
    (havLe : availBv.toNat ≤ scrLen)
    (hfscrGe : fscr.toNat ≥ pW.toNat)
    (hfscrEnd : fscr.toNat + scrLen = pW.toNat + workLen.toNat)
    (hworkFit : pW.toNat + workLen.toNat < 2 ^ 64)
    (hm : (bytes pC cert ⋆ region fscr scrLen ⋆ R) m)
    (hBody : ∀ (fmBv : BitVec 64) (ScrPred : Mem 64 → Prop) (m1 : Mem 64),
      (fmBv = 0#64 ∨ fmBv = 1#64) →
      (fmBv = 0#64 → ScrPred = region fscr scrLen) →
      (fmBv ≠ 0#64 → ∃ htCap remB htWs, ScrPred = LfkFastReady fscr nvBv.toNat htCap remB htWs ∧
        LfkFastReadyWf pW workLen fscr nvBv.toNat htCap remB htWs) →
      (∀ (m2 : Mem 64) (R2 : Mem 64 → Prop), (ScrPred ⋆ R2) m2 → (region fscr scrLen ⋆ R2) m2) →
      (bytes pC cert ⋆ ScrPred ⋆ R) m1 →
      wp Γ Q X (body (fmBv, ())) m1) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun Jh => .cons (fun (qh : Tup Val [i64]) =>
          .group (sig := [[]])
            (fun _ => .cons (fun _ =>
              .let_ (Op.mk (.shl i64) (Arg.var qh.1, Arg.imm 2, ())) fun hc4 =>
              .let_ (Op.mk (.add i64) (Arg.imm 1056, Arg.var hc4.1, ())) fun accO =>
              .group (sig := [[i64]]) (fun _ => .cons body .nil) fun Jfm =>
                .let_ (Op.mk (.shl i64) (Arg.var nvBv, Arg.imm 1, ())) fun nv2b =>
          .let_ (Op.mk (.cmp .uge i64 .bool h3) (Arg.var qh.1, Arg.var nv2b.1, ())) fun c3 =>
                .jnz (Arg.var c3.1)
                  (.let_ (Op.mk (.shl i64) (Arg.var nvBv, Arg.imm 3, ())) fun nv8 =>
                   .let_ (Op.mk (.add i64) (Arg.var accO.1, Arg.var nv8.1, ())) fun s1 =>
                   .let_ (Op.mk (.add i64) (Arg.var s1.1, Arg.imm 64, ())) fun s2 =>
          .let_ (Op.mk (.cmp .ule i64 .bool h4) (Arg.var s2.1, Arg.var availBv, ())) fun c4 =>
                   .jnz (Arg.var c4.1)
                     (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun z0 =>
                      .let_ (Op.mk (.mul i64) (Arg.var z0.1, Arg.imm 8, ())) fun o0 =>
                      .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o0.1, ())) fun p0 =>
                      .store (Arg.imm (t := i64) 0) (Arg.var p0.1)
                        (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun z1 =>
                         .let_ (Op.mk (.mul i64) (Arg.var z1.1, Arg.imm 8, ())) fun o1 =>
                         .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o1.1, ())) fun p1 =>
                         .store (Arg.imm (t := i64) 0) (Arg.var p1.1)
                           (.let_ (Op.mk (.sext 32 64) (Arg.imm 2, ())) fun z2 =>
                            .let_ (Op.mk (.mul i64) (Arg.var z2.1, Arg.imm 8, ())) fun o2 =>
                            .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o2.1, ())) fun p2 =>
                            .let_ (Op.mk (.sub i64) (Arg.var qh.1, Arg.imm 1, ())) fun htm =>
                            .store (Arg.var htm.1) (Arg.var p2.1)
                              (.let_ (Op.mk (.sext 32 64) (Arg.imm 3, ())) fun z3 =>
                               .let_ (Op.mk (.mul i64) (Arg.var z3.1, Arg.imm 8, ())) fun o3 =>
                               .let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var o3.1, ())) fun p3 =>
                               .store (Arg.var accO.1) (Arg.var p3.1)
          (.let_ (Op.mk (.add i64) (Arg.var fscr, Arg.imm 1056, ())) fun htP =>
                                  .group (sig := [[i64]])
                                    (fun Jz => .cons (fun qz =>
                                      .let_ (Op.mk (.cmp .ult i64 .bool h5)
                                        (Arg.var qz.1, Arg.var qh.1, ())) fun cz =>
                                      .jnz (Arg.var cz.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qz.1, Arg.imm 4, ())) fun ho =>
          .let_ (Op.mk (.add i64) (Arg.var htP.1, Arg.var ho.1, ())) fun hp =>
                                         .store (Arg.imm (t := i32) 0) (Arg.var hp.1)
          (.let_ (Op.mk (.add i64) (Arg.var qz.1, Arg.imm 1, ())) fun qz1 =>
                                            .jump Jz.1 (Arg.var qz1.1, ())))
          (.let_ (Op.mk (.sub i64) (Arg.var qh.1, Arg.imm 1, ())) fun htm2 =>
                                         .group (sig := [[i64]])
                                           (fun Jv => .cons (fun qv =>
                                             .let_ (Op.mk (.cmp .ult i64 .bool h6)
                                               (Arg.var qv.1, Arg.var nvBv, ())) fun cv =>
                                             .jnz (Arg.var cv.1)
          (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var qv.1, ())) fun v1 =>
          .let_ (Op.mk (.shl i64) (Arg.var v1.1, Arg.imm 2, ())) fun vo =>
          .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
                                                  (Arg.var vmapPtr, Arg.var vo.1, ()) fun vtid =>
                                                .let_ (Op.mk (.mul i64)
          (Arg.var vtid.1, Arg.imm 2654435761, ())) fun hsh =>
          .let_ (Op.mk (.lshr i64) (Arg.var hsh.1, Arg.imm 16, ())) fun hsh2 =>
          .let_ (Op.mk (.and i64) (Arg.var hsh2.1, Arg.var htm2.1, ())) fun sl0 =>
                                                .group (sig := [[i64, i64]])
                                                  (fun Jp => .cons (fun qp =>
                                                    .group (sig := [[]])
                                                      (fun _ => .cons (fun _ =>
                                                        .group (sig := [[]])
                                                          (fun _ => .cons (fun _ =>
          .let_ (Op.mk (.add i64) (Arg.var qv.1, Arg.imm 1, ())) fun qv1 =>
                                                            .jump Jv.1 (Arg.var qv1.1, ())) .nil)
                                                          fun Ji =>
                                                            .let_ (Op.mk (.cmp .ult i64 .bool h9)
          (Arg.var qp.2.1, Arg.var qh.1, ())) fun ci =>
                                                            .jnz (Arg.var ci.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qp.1, Arg.imm 4, ())) fun io =>
          .let_ (Op.mk (.add i64) (Arg.var htP.1, Arg.var io.1, ())) fun ip =>
          .let_ (Op.mk (.trunc 64 32) (Arg.var qv.1, ())) fun vi32 =>
          .store (Arg.var vi32.1) (Arg.var ip.1) (.jump Ji.1 ()))
                                                              (.jump Ji.1 ())) .nil)
                                                      fun Jpe =>
                                                        .let_ (Op.mk (.cmp .ult i64 .bool h7)
          (Arg.var qp.2.1, Arg.var qh.1, ())) fun cp1 =>
                                                        .jnz (Arg.var cp1.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qp.1, Arg.imm 4, ())) fun so =>
          .let_ (Op.mk (.add i64) (Arg.var htP.1, Arg.var so.1, ())) fun sp =>
                                                           .load i32 (Arg.var sp.1) fun hv =>
          .let_ (Op.mk (.cmp .ne i32 .bool h8) (Arg.var hv, Arg.imm 0, ())) fun cp2 =>
                                                           .jnz (Arg.var cp2.1)
          (.let_ (Op.mk (.add i64) (Arg.var qp.1, Arg.imm 1, ())) fun s1 =>
          .let_ (Op.mk (.and i64) (Arg.var s1.1, Arg.var htm2.1, ())) fun s2 =>
          .let_ (Op.mk (.add i64) (Arg.var qp.2.1, Arg.imm 1, ())) fun pr1 =>
          .jump Jp.1 (Arg.var s2.1, Arg.var pr1.1, ()))
                                                             (.jump Jpe.1 ()))
                                                          (.jump Jpe.1 ())) .nil)
          (fun Jp => .jump Jp.1 (Arg.var sl0.1, Arg.imm 0, ())))
          (.let_ (Op.mk (.add i64) (Arg.var fscr, Arg.var accO.1, ())) fun accP =>
                                                .group (sig := [[i64]])
                                                  (fun Ja => .cons (fun qa =>
                                                    .let_ (Op.mk (.cmp .ult i64 .bool h10)
                                                      (Arg.var qa.1, Arg.var nvBv, ())) fun ca =>
                                                    .jnz (Arg.var ca.1)
          (.let_ (Op.mk (.mul i64) (Arg.var qa.1, Arg.imm 8, ())) fun ao =>
          .let_ (Op.mk (.add i64) (Arg.var accP.1, Arg.var ao.1, ())) fun ap =>
          .store (Arg.imm (t := i64) 0) (Arg.var ap.1)
          (.let_ (Op.mk (.add i64) (Arg.var qa.1, Arg.imm 1, ())) fun qa1 =>
                                                          .jump Ja.1 (Arg.var qa1.1, ())))
                                                      (.jump Jfm.1 (Arg.imm 1, ()))) .nil)
                                                  (fun Ja => .jump Ja.1 (Arg.imm 0, ())))) .nil)
                                           (fun Jv => .jump Jv.1 (Arg.imm 1, ())))) .nil)
                                    (fun Jz => .jump Jz.1 (Arg.imm 0, ())))))))
                     (.jump Jfm.1 (Arg.imm 0, ())))
                  (.jump Jfm.1 (Arg.imm 0, ()))) .nil)
            fun Jex =>
              .let_ (Op.mk (.shl i64) (Arg.var nvBv, Arg.imm 1, ())) fun nv2 =>
              .let_ (Op.mk (.cmp .ult i64 .bool h1) (Arg.var qh.1, Arg.var nv2.1, ())) fun c1 =>
              .jnz (Arg.var c1.1)
          (.let_ (Op.mk (.cmp .ult i64 .bool h2) (Arg.var qh.1, Arg.imm 16777216, ())) fun c2 =>
                 .jnz (Arg.var c2.1)
                   (.let_ (Op.mk (.shl i64) (Arg.var qh.1, Arg.imm 1, ())) fun qh2 =>
                    .jump Jh.1 (Arg.var qh2.1, ()))
                   (.jump Jex.1 ()))
                (.jump Jex.1 ())) .nil)
        (fun Jh => .jump Jh.1 (Arg.imm 16, ()))) m := by
  have hScrFit : fscr.toNat + scrLen < 2 ^ 64 := by omega
  refine wp_loop_inv (ts := [i64])
    (fun (hcBv, ()) ml => ml = m ∧ ∃ k : Nat, 4 ≤ k ∧ k ≤ 24 ∧ hcBv.toNat = 2 ^ k)
    (fun (hcBv, ()) _ => 0x1000000 - hcBv.toNat)
    (fun _ hJh0 => by
      c0_hfast_nogrp_nobound
      exact hJh0 (16#64, ()) m ⟨rfl, 4, by decide, by decide, rfl⟩)
    (fun _ ⟨hcBv, ⟨⟩⟩ ml ⟨hml, k, hk4, hk24, hpow⟩ ihH => ?_)
  subst ml; (try dsimp only [Blocks.get])
  have hhcLo : 16 ≤ hcBv.toNat := by
    rw [hpow]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk4
  have hhcHi : hcBv.toNat ≤ 0x1000000 := by
    rw [hpow]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk24
  refine wp_join_grp_mem (ts := []) (fun _ => True) (fun _ _ => ?_) (fun _ hJex => ?_)
  · let htCap := hcBv.toNat
    let accOff := 1056 + 4 * htCap
    let remB := scrLen - (accOff + 8 * nvBv.toNat)
    have haccOBv : (1056 : Val i64) + (hcBv <<< OfNat.ofNat 2) = BitVec.ofNat 64 accOff := by
      apply BitVec.eq_of_toNat_eq
      change (1056#64 + (hcBv <<< (2 : Nat))).toNat = (BitVec.ofNat 64 accOff).toNat
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      dsimp only [accOff, htCap]; omega
    have htmBv : hcBv - (1 : Val i64) = BitVec.ofNat 64 (htCap - 1) := by
      apply BitVec.eq_of_toNat_eq
      change (hcBv - 1#64).toNat = (BitVec.ofNat 64 (htCap - 1)).toNat
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ htCap; omega)),
        show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    c0_hstraight
    refine wp_join_grp_l3 (ts := [i64])
      (fun (fmBv, ()) m1 => (fmBv = 0#64 ∨ fmBv = 1#64) ∧ ∃ ScrPred : Mem 64 → Prop,
        (fmBv = 0#64 → ScrPred = region fscr scrLen) ∧
        (fmBv ≠ 0#64 → ∃ htCap' remB' htWs,
          ScrPred = LfkFastReady fscr nvBv.toNat htCap' remB' htWs ∧
          LfkFastReadyWf pW workLen fscr nvBv.toNat htCap' remB' htWs) ∧
        (∀ (m2 : Mem 64) (R2 : Mem 64 → Prop), (ScrPred ⋆ R2) m2 → (region fscr scrLen ⋆ R2) m2) ∧
        (bytes pC cert ⋆ ScrPred ⋆ R) m1)
      (fun ⟨fmBv, ⟨⟩⟩ m1 ⟨hfm01, ScrPred, h0, h1, hU, hm1⟩ =>
        hBody fmBv ScrPred m1 hfm01 h0 h1 hU hm1)
      (fun _ hJfm => ?_)
    c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by
      c0_hfast_nogrp_nobound
      exact hJfm (0#64, ()) m ⟨Or.inl rfl, region fscr scrLen, fun _ => rfl,
        fun h => absurd rfl h, fun _ _ h => h, hm⟩)
    c0_hstraight
    refine wp_jnz_split' (fun hfitB => ?_) (fun _ => by
      c0_hfast_nogrp_nobound
      exact hJfm (0#64, ()) m ⟨Or.inl rfl, region fscr scrLen, fun _ => rfl,
        fun h => absurd rfl h, fun _ _ h => h, hm⟩)
    have hneedLe : accOff + 8 * nvBv.toNat + 64 ≤ scrLen := by
      dsimp only [Arg.val] at hfitB
      rw [haccOBv, BitVec.ule, decide_eq_true_eq] at hfitB
      have hs2N : ((BitVec.ofNat 64 accOff + (nvBv <<< OfNat.ofNat 3)) + (64 : Val i64)).toNat =
          accOff + 8 * nvBv.toNat + 64 := by
        change ((BitVec.ofNat 64 accOff + (nvBv <<< (3 : Nat))) + 64#64).toNat = _
        simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
          show (64#64 : BitVec 64).toNat = 64 from rfl]
        omega
      rw [hs2N] at hfitB; omega
    obtain ⟨hdr0, dirty0, ht0, acc0, hhdrL, hdirL, hhtL, haccL, hmC⟩ :=
      lfk_fast_carve (fscr := fscr) (nVars := nvBv.toNat) (htCap := htCap) (scrLen := scrLen)
        (R := bytes pC cert ⋆ R) hhcLo hhcHi hneedLe hScrFit (sep_cast hm (by ac_rfl))
    have hmH0 : (array (t := i64) fscr hdr0 ⋆
        (array (t := i32) (fscr + 32#64) dirty0 ⋆ array (t := i32) (fscr + 1056#64) ht0 ⋆
          array (t := i64) (fscr + BitVec.ofNat 64 accOff) acc0 ⋆
          region (fscr + BitVec.ofNat 64 (accOff + 8 * nvBv.toNat)) remB ⋆
          bytes pC cert ⋆ R)) m := sep_cast hmC (by dsimp only [accOff, remB]; ac_rfl)
    c0_hstraight
    refine wp_store_acc64 fscr 0 (by omega) hmH0 (by dsimp only [Arg.val]; simp) fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1; c0_hstraight
    refine wp_store_acc64 fscr 1 (by simp only [List.length_set, hhdrL]; decide) hm1 rfl
      fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2; c0_hstraight
    refine wp_store_acc64 fscr 2 (by simp only [List.length_set, hhdrL]; decide) hm2 rfl
      fun m3 hm3 => ?_
    dsimp only [Arg.val] at hm3; c0_hstraight
    refine wp_store_acc64 fscr 3 (by simp only [List.length_set, hhdrL]; decide) hm3 rfl
      fun m4 hm4 => ?_
    dsimp only [Arg.val] at hm4
    let hdr1 : List (BitVec 64) :=
      [BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 (htCap - 1), BitVec.ofNat 64 accOff]
    have hhdrEq : (((hdr0.set 0 (0 : Val i64)).set 1 (0 : Val i64)).set 2
        (hcBv - (1 : Val i64))).set 3 ((1056 : Val i64) + (hcBv <<< OfNat.ofNat 2)) = hdr1 := by
      rcases hdr0 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
      all_goals try cases hhdrL
      simp only [List.set, htmBv, haccOBv, hdr1]; rfl
    rw [hhdrEq] at hm4
    let Fht : Mem 64 → Prop :=
      array (t := i64) fscr hdr1 ⋆ array (t := i32) (fscr + 32#64) dirty0 ⋆
      array (t := i64) (fscr + BitVec.ofNat 64 accOff) acc0 ⋆
      region (fscr + BitVec.ofNat 64 (accOff + 8 * nvBv.toNat)) remB ⋆ bytes pC cert ⋆ R
    c0_hstraight
    refine wp_loop_inv (ts := [i64])
      (fun (hi0, ()) ml => hi0.toNat ≤ htCap ∧ ∃ htW : List (BitVec 32), htW.length = htCap ∧
        (array (t := i32) (fscr + 1056#64) htW ⋆ Fht) ml)
      (fun (hi0, ()) _ => htCap - hi0.toNat)
      (fun _ hJz0 => by
        c0_hfast_nogrp_nobound
        exact hJz0 (0#64, ()) m4 ⟨Nat.zero_le _, ht0, hhtL,
          sep_cast hm4 (by dsimp only [Fht]; ac_rfl)⟩)
      (fun _ ⟨hi0, ⟨⟩⟩ ml ⟨hhiLe, htW, hhtWL, hmZ⟩ ihZ => ?_)
    (try dsimp only [Blocks.get]); c0_hstraight
    refine wp_jnz_split' (fun hltB => ?_) (fun _ => ?_)
    · have hhiLt : hi0.toNat < htCap := by
        dsimp only [Arg.val] at hltB; simpa [BitVec.ult] using hltB
      c0_hstraight
      refine wp_store_u32_l3 (fscr + 1056#64) hi0.toNat (by omega) hmZ
        (by dsimp only [Arg.val]; rw [bv64_mul4_idx_l3 (by omega)]; rfl) fun mZ1 hmZ1 => ?_
      dsimp only [Arg.val] at hmZ1; c0_hfast_nogrp_nobound
      have hi1 : (hi0 + (1 : Val i64)).toNat = hi0.toNat + 1 := by
        change (hi0 + 1#64).toNat = _; rw [BitVec.toNat_add,
          show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact ihZ (hi0 + (1 : Val i64), ()) mZ1 (by dsimp only; rw [hi1]; omega)
        ⟨by rw [hi1]; omega, htW.set hi0.toNat 0#32, by simp [hhtWL], hmZ1⟩
    · c0_hstraight
      refine wp_loop_inv (ts := [i64])
        (fun (vi, ()) mlV => 1 ≤ vi.toNat ∧ vi.toNat ≤ nvBv.toNat ∧
          ∃ htV : List (BitVec 32), htV.length = htCap ∧
            (array (t := i32) (fscr + 1056#64) htV ⋆ Fht) mlV)
        (fun (vi, ()) _ => nvBv.toNat - vi.toNat)
        (fun _ hJv0 => by
          c0_hfast_nogrp_nobound
          exact hJv0 (1#64, ()) ml ⟨by decide, hnvPos, htW, hhtWL, hmZ⟩)
        (fun _ ⟨vi, ⟨⟩⟩ mlV ⟨hvi1, hviLe, htV, hhtVL, hmV⟩ ihV => ?_)
      (try dsimp only [Blocks.get]); c0_hstraight
      refine wp_jnz_split' (fun hviLtB => ?_) (fun _ => ?_)
      · have hviLt : vi.toNat < nvBv.toNat := by
          dsimp only [Arg.val] at hviLtB; simpa [BitVec.ult] using hviLtB
        have hoffEq := bv64_shl2_one_add (v := vi) (by omega)
        have hmCertV : (bytes pC cert ⋆
            (array (t := i32) (fscr + 1056#64) htV ⋆ array (t := i64) fscr hdr1 ⋆
              array (t := i32) (fscr + 32#64) dirty0 ⋆
              array (t := i64) (fscr + BitVec.ofNat 64 accOff) acc0 ⋆
              region (fscr + BitVec.ofNat 64 (accOff + 8 * nvBv.toNat)) remB ⋆ R)) mlV :=
          sep_cast hmV (by dsimp only [Fht]; ac_rfl)
        c0_hstraight
        refine wp_call_aux_rd32 hAux32 vmapBase hmCertV hvmPtr hcertFit
          (by dsimp only [Arg.val]; rw [hoffEq]; omega) ?_
        have handLt : ∀ (x : BitVec 64), (x &&& (hcBv - (1 : Val i64))).toNat < htCap := by
          intro x; rw [htmBv, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by omega)
        have hvi1N : (vi + (1 : Val i64)).toNat = vi.toNat + 1 := by
          change (vi + 1#64).toNat = _; rw [BitVec.toNat_add,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        c0_hstraight
        refine wp_loop_inv (ts := [i64, i64])
          (fun (slot, pr, ()) mlP => mlP = mlV ∧ slot.toNat < htCap ∧ pr.toNat ≤ htCap)
          (fun (_, pr, ()) _ => htCap - pr.toNat)
          (fun _ hJp0 => by
            c0_hfast_nogrp_nobound
            exact hJp0 (_, 0#64, ()) mlV ⟨rfl, handLt _, Nat.zero_le _⟩)
          (fun _ ⟨slot, pr, ⟨⟩⟩ mlP ⟨hmlP, hslLt, hprLe⟩ ihP => ?_)
        subst mlP; (try dsimp only [Blocks.get])
        refine wp_join_grp_mem (ts := []) (fun _ => True) (fun _ _ => ?_) (fun _ hJpe => ?_)
        · refine wp_join_grp_l3 (ts := [])
            (fun _ mI => ∃ htI : List (BitVec 32), htI.length = htCap ∧
              (array (t := i32) (fscr + 1056#64) htI ⋆ Fht) mI)
            (fun _ mI ⟨htI, hhtIL, hmI⟩ => by
              c0_hfast_nogrp_nobound
              exact ihV (vi + (1 : Val i64), ()) mI (by dsimp only; rw [hvi1N]; omega)
                ⟨by rw [hvi1N]; omega, by rw [hvi1N]; omega, htI, hhtIL, hmI⟩)
            (fun _ hJi => ?_)
          c0_hstraight
          refine wp_jnz_split' (fun _ => ?_) (fun _ => by
            c0_hfast_nogrp_nobound; exact hJi () mlV ⟨htV, hhtVL, hmV⟩)
          c0_hstraight
          refine wp_store_u32_l3 (fscr + 1056#64) slot.toNat (by omega) hmV
            (by dsimp only [Arg.val]; rw [bv64_mul4_idx_l3 (by omega)]; rfl) fun mI hmI => ?_
          dsimp only [Arg.val] at hmI; c0_hfast_nogrp_nobound
          exact hJi () mI ⟨htV.set slot.toNat (BitVec.setWidth 32 vi), by simp [hhtVL], hmI⟩
        · c0_hstraight
          refine wp_jnz_split' (fun hprLtB => ?_) (fun _ => by
            c0_hfast_nogrp_nobound; exact hJpe () trivial)
          have hprLt : pr.toNat < htCap := by
            dsimp only [Arg.val] at hprLtB; simpa [BitVec.ult] using hprLtB
          c0_hstraight
          refine wp_load_u32_arr (fscr + 1056#64) slot.toNat (by omega) hmV
            (by dsimp only [Arg.val]; rw [bv64_mul4_idx_l3 (by omega)]; rfl) ?_
          c0_hstraight
          refine wp_jnz_split' (fun _ => ?_) (fun _ => by
            c0_hfast_nogrp_nobound; exact hJpe () trivial)
          c0_hfast_nogrp_nobound
          have hpr1 : (pr + (1 : Val i64)).toNat = pr.toNat + 1 := by
            change (pr + 1#64).toNat = _; rw [BitVec.toNat_add,
              show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          exact ihP (_, pr + (1 : Val i64), ()) mlV (by dsimp only; rw [hpr1]; omega)
            ⟨rfl, handLt _, by rw [hpr1]; omega⟩
      · c0_hstraight
        let Facc : Mem 64 → Prop :=
          array (t := i64) fscr hdr1 ⋆ array (t := i32) (fscr + 32#64) dirty0 ⋆
          array (t := i32) (fscr + 1056#64) htV ⋆
          region (fscr + BitVec.ofNat 64 (accOff + 8 * nvBv.toNat)) remB ⋆ bytes pC cert ⋆ R
        refine wp_loop_inv (ts := [i64])
          (fun (ai, ()) mlA => ai.toNat ≤ nvBv.toNat ∧ ∃ accW : List (BitVec 64),
            accW.length = nvBv.toNat ∧
            (array (t := i64) (fscr + BitVec.ofNat 64 accOff) accW ⋆ Facc) mlA ∧
            ∀ i < ai.toNat, accW.getD i 0#64 = 0#64)
          (fun (ai, ()) _ => nvBv.toNat - ai.toNat)
          (fun _ hJa0 => by
            c0_hfast_nogrp_nobound
            exact hJa0 (0#64, ()) mlV ⟨Nat.zero_le _, acc0, haccL,
              sep_cast hmV (by dsimp only [Fht, Facc]; ac_rfl),
              fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
          (fun _ ⟨ai, ⟨⟩⟩ mlA ⟨haiLe, accW, haccWL, hmA, hzA⟩ ihA => ?_)
        (try dsimp only [Blocks.get]); c0_hstraight
        refine wp_jnz_split' (fun haiLtB => ?_) (fun haiGeB => ?_)
        · have haiLt : ai.toNat < nvBv.toNat := by
            dsimp only [Arg.val] at haiLtB; simpa [BitVec.ult] using haiLtB
          c0_hstraight
          refine wp_store_acc64 (fscr + BitVec.ofNat 64 accOff) ai.toNat (by omega) hmA
            (by dsimp only [Arg.val]; rw [haccOBv, bv64_mul8_idx_l3 (by omega)])
            fun mA1 hmA1 => ?_
          dsimp only [Arg.val] at hmA1; c0_hfast_nogrp_nobound
          have hai1 : (ai + (1 : Val i64)).toNat = ai.toNat + 1 := by
            change (ai + 1#64).toNat = _; rw [BitVec.toNat_add,
              show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          refine ihA (ai + (1 : Val i64), ()) mA1 (by dsimp only; rw [hai1]; omega)
            ⟨by rw [hai1]; omega, accW.set ai.toNat 0#64, by simp [haccWL], hmA1, fun i hi => ?_⟩
          rw [hai1] at hi
          by_cases hie : i = ai.toNat
          · subst hie
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_set_self (by omega : ai.toNat < accW.length)]
            rfl
          · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hie)]
            rw [← List.getD_eq_getElem?_getD]; exact hzA i (by omega)
        · have haiEq : ai.toNat = nvBv.toNat := by
            dsimp only [Arg.val] at haiGeB
            rw [BitVec.ult, decide_eq_false_iff_not] at haiGeB; omega
          rw [haiEq] at hzA
          have hmScr : (LfkFastScrAt fscr nvBv.toNat htCap 0 0 remB dirty0 htV accW ⋆
              (bytes pC cert ⋆ R)) mlA := by
            unfold LfkFastScrAt; dsimp only [Facc, hdr1, accOff, remB] at hmA ⊢
            exact sep_cast hmA (by ac_rfl)
          have hmRdy : (LfkFastReady fscr nvBv.toNat htCap remB htV ⋆ (bytes pC cert ⋆ R)) mlA :=
            sep_mono (fun _ h => ⟨dirty0, accW, hdirL, haccWL, hzA, h⟩) hmScr
          c0_hfast_nogrp_nobound
          exact hJfm (1#64, ()) mlA ⟨Or.inr rfl, LfkFastReady fscr nvBv.toNat htCap remB htV,
            fun h => absurd h (by decide),
            fun _ => ⟨htCap, remB, htV, rfl,
              ⟨hhcLo, hhcHi, hhtVL, by omega, hfscrGe, by omega⟩⟩,
            fun m2 R2 hm2 => lfk_fast_uncarve hhcHi hhtVL hneedLe hScrFit hm2,
            sep_cast hmRdy (by ac_rfl)⟩
  · c0_hstraight
    refine wp_jnz_split' (fun _ => ?_) (fun _ => by
      c0_hfast_nogrp_nobound; exact hJex () trivial)
    c0_hstraight
    refine wp_jnz_split' (fun hlt24B => ?_) (fun _ => by
      c0_hfast_nogrp_nobound; exact hJex () trivial)
    have hlt24 : hcBv.toNat < 2 ^ 24 := by
      dsimp only [Arg.val] at hlt24B; simpa [BitVec.ult] using hlt24B
    have hkLt24 : k < 24 := Nat.lt_of_not_ge fun hge => by
      have : 2 ^ 24 ≤ hcBv.toNat := by
        rw [hpow]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
    have hsh1 : (hcBv <<< OfNat.ofNat 1).toNat = 2 ^ (k + 1) := by
      change (hcBv <<< (1 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hpow, Nat.pow_succ]
      exact Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k + 1 ≤ 24))
          (by decide))
    c0_hfast_nogrp_nobound
    have hposK : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    exact ihH (hcBv <<< OfNat.ofNat 1, ()) m
      (by dsimp only; rw [hsh1, hpow, Nat.pow_succ]; omega)
      ⟨rfl, k + 1, by omega, by omega, hsh1⟩


/-! ## 6. `cpc_check_ord_edges_fixed_wp` -/

private theorem bv64_or_shl32_toNat {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| (b <<< 32)).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  have hand : (a &&& (b <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]; by_cases h32 : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [h32]
    · have hb0 : a.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt h32)))
      rw [hb0, Bool.false_and]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem auxRd64_len8_eq_littleEndian (bs : List UInt8) (h8 : bs.length = 8) :
    (auxRd64 bs 0).toNat = littleEndian bs := by
  rcases bs with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases h8
  unfold auxRd64 auxRd32
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  simp only [littleEndian, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
  rw [bv64_or_shl32_toNat
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

public theorem bytes64_getD_auxRd64 :
    ∀ (ws : List (BitVec 64)) (k : Nat), k < ws.length →
      auxRd64 (bytes64 ws) (8 * k) = ws.getD k 0#64
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: rest, 0, _ => by
    have hwLen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytes64 rest) 0 = w
    rw [← auxRd64_take (n := 8) (by decide), List.take_left' hwLen]; apply BitVec.eq_of_toNat_eq
    rw [auxRd64_len8_eq_littleEndian _ hwLen]; have hle := Common.littleEndian_bytes64_eq [w]
    have hb1 : bytes64 [w] = Int.toBytes 8 w.toInt := List.append_nil _
    rw [hb1] at hle; simpa [Common.streamOf] using hle
  | w :: rest, k + 1, hk => by
    have hwLen : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    change auxRd64 (Int.toBytes 8 w.toInt ++ bytes64 rest) (8 * (k + 1)) = rest.getD k 0#64
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← auxRd64_drop, List.drop_left' hwLen]
    exact bytes64_getD_auxRd64 rest k (Nat.lt_of_succ_lt_succ hk)

public theorem cpcWorkAt_eq_loc (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat)
    (ws : CpcWork) :
    CpcWork.At workPtr wl remScr ws =
      (bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem ord_tmp_hyp_decode {eu ev ek : BitVec 64}
    (heu : eu.toNat < 2 ^ 32) (hev : ev.toNat < 2 ^ 32)
    (hekLo : -0x10000000000000 < ek.toInt) (hekHi : ek.toInt < 0x10000000000000) :
    let ws : List (BitVec 64) := [768#64, eu + 1#64, 1#64, ev + 1#64, -1#64, 0#64, -ek]
    let bs := bytes64 ws
    bs.length = 56 ∧
    decodeOneLfkHyp? bs =
      some ⟨.le, [⟨eu.toNat + 1, 1⟩, ⟨ev.toNat + 1, -1⟩, ⟨0, -ek.toInt⟩]⟩ := by
  intro ws bs
  have hlen : bs.length = 56 := by
    dsimp only [bs]; rw [Common.bytes64_length_eq]; rfl
  have hr : ∀ k < 7, auxRd64 bs (8 * k) = ws.getD k 0#64 :=
    fun k hk => bytes64_getD_auxRd64 ws k hk
  have hr0 : (auxRd64 bs 0).toNat = 768 := by
    have := congrArg BitVec.toNat (hr 0 (by decide)); simpa [ws] using this
  have hneg : (-ek).toInt = -ek.toInt := bv64_neg_toInt_exact (by omega) (by omega)
  have heu1 : (eu + 1#64).toNat = eu.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hev1 : (ev + 1#64).toNat = ev.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hlen, ?_⟩
  unfold decodeOneLfkHyp?
  simp only [hlen, show ¬ 56 < 8 by decide, ↓reduceIte, hr0, show 768 % 256 = 0 from rfl,
    Linarith.decodeKind, show 768 / 256 = 3 from rfl, show 8 * (1 + 2 * 3) ≤ 56 by decide,
    List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append]
  have hr1 : (auxRd64 bs 8).toNat = eu.toNat + 1 := by
    have := congrArg BitVec.toNat (hr 1 (by decide)); simpa [ws, heu1] using this
  have hr2 : (auxRd64 bs 16).toInt = 1 := by
    rw [show (16 : Nat) = 8 * 2 from rfl, hr 2 (by decide)]; rfl
  have hr3 : (auxRd64 bs 24).toNat = ev.toNat + 1 := by
    have := congrArg BitVec.toNat (hr 3 (by decide)); simpa [ws, hev1] using this
  have hr4 : (auxRd64 bs 32).toInt = -1 := by
    rw [show (32 : Nat) = 8 * 4 from rfl, hr 4 (by decide)]; rfl
  have hr5 : (auxRd64 bs 40).toNat = 0 := by
    have := congrArg BitVec.toNat (hr 5 (by decide)); simpa [ws] using this
  have hr6 : (auxRd64 bs 48).toInt = -ek.toInt := by
    rw [show (48 : Nat) = 8 * 6 from rfl, hr 6 (by decide)]; simpa [ws] using hneg
  simp only [hr1, hr2, hr3, hr4, hr5, hr6]

private theorem ord_carve_scratch {p : BitVec 64} {scrLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hscr : 64 ≤ scrLen) (hfit : p.toNat + scrLen < 2 ^ 64)
    (hm : (region p scrLen ⋆ R) m) :
    ∃ tmpWs : List (BitVec 64), tmpWs.length = 7 ∧
      (array (t := i64) p tmpWs ⋆ region (p + 56#64) 8 ⋆
        region (p + 64#64) (scrLen - 64) ⋆ R) m := by
  obtain ⟨tmpWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := 7) (by omega) (by omega) hm
  have h56 : BitVec.ofNat 64 (8 * 7) = 56#64 := rfl
  rw [h56, array64_eq_array] at hm1
  have hsp := region_split_eq (a := p + 56#64) (n1 := 8) (n2 := scrLen - 64)
    (n := scrLen - 56) (by omega) (by omega)
  have h64 : p + 56#64 + BitVec.ofNat 64 8 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  rw [h64] at hsp; rw [hsp] at hm1
  exact ⟨tmpWs, hlen, sep_cast hm1 (by ac_rfl)⟩

private theorem ord_uncarve_scratch {p : BitVec 64} {scrLen : Nat}
    {tmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hscr : 64 ≤ scrLen) (hfit : p.toNat + scrLen < 2 ^ 64) (hlen : tmpWs.length = 7)
    (hm : (array (t := i64) p tmpWs ⋆ region (p + 56#64) 8 ⋆
      region (p + 64#64) (scrLen - 64) ⋆ R) m) :
    (region p scrLen ⋆ R) m := by
  have hmA : (array64 p tmpWs ⋆
      (region (p + 56#64) 8 ⋆ region (p + 64#64) (scrLen - 64) ⋆ R)) m := by
    rw [array64_eq_array]; exact sep_cast hm (by ac_rfl)
  have hr1 : (region p 56 ⋆
      (region (p + 56#64) 8 ⋆ region (p + 64#64) (scrLen - 64) ⋆ R)) m :=
    sep_mono (P := array64 p tmpWs) (P' := region p 56)
      (fun _ h => array64_to_region_len hlen (by omega) h) hmA
  have hr2 : ((region p 56 ⋆ region (p + 56#64) 8) ⋆
      (region (p + 64#64) (scrLen - 64) ⋆ R)) m := sep_cast hr1 (by ac_rfl)
  rw [region_merge_of_sum (n := 64) rfl rfl (by decide : 56 + 8 ≤ 2 ^ 64)] at hr2
  have hr3 : ((region p 64 ⋆ region (p + 64#64) (scrLen - 64)) ⋆ R) m := sep_cast hr2 (by ac_rfl)
  rwa [region_merge_of_sum (n := scrLen) rfl (by omega) (by omega)] at hr3

private theorem decodeEdges_forall_of_idx {ws : List (BitVec 64)} {P : Linarith.OrdEdge → Prop} :
    ∀ (n off : Nat),
      (∀ i < n,
        let uv := ws.getD (off + 2 * i) 0#64
        let ek := ws.getD (off + 2 * i + 1) 0#64
        P ⟨(uv &&& 0xFFFFFFFF#64).toNat, (uv >>> 32).toNat, ek.toInt⟩) →
      ∀ e ∈ Linarith.decodeEdges ws off n, P e
  | 0, _, _, _, hm => nomatch hm
  | n + 1, off, hall, e, hm => by
    unfold Linarith.decodeEdges at hm
    rcases List.mem_cons.mp hm with rfl | htail
    · have h0 := hall 0 (Nat.zero_lt_succ n)
      simp only [Nat.mul_zero, Nat.add_zero] at h0
      have hlo : ((ws.getD off 0#64) &&& 0xFFFFFFFF#64).toNat =
          (ws.getD off 0#64).toNat % 2 ^ 32 := by
        rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      have hhi : ((ws.getD off 0#64) >>> 32).toNat =
          (ws.getD off 0#64).toNat / 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rwa [hlo, hhi] at h0
    · refine decodeEdges_forall_of_idx n (off + 2) (fun i hi => ?_) e htail
      have hi' := hall (i + 1) (by omega)
      rwa [show off + 2 * (i + 1) = off + 2 + 2 * i by omega] at hi'

private abbrev OrdEdgeMem (p0 pC pW pS : BitVec 64) (in0 cert : List UInt8)
    (wl : WorkLayout) (ws : CpcWork) (tmpWs : List (BitVec 64))
    (ScrPred F : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes p0 in0 ⋆ bytes pC cert ⋆ bytes pW ws.state.toBytes ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
    array (t := i32) (pW + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
    array (t := i64) pS tmpWs ⋆ region (pS + 56#64) 8 ⋆
    ScrPred ⋆ F

private theorem bv64_ord_edge_offs {e : Val i64} (he : 8 * (3 + 2 * e.toNat) < 2 ^ 64) :
    (((2 : Val i64) + (e <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat = 8 * (2 + 2 * e.toNat) ∧
    (((3 : Val i64) + (e <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat = 8 * (3 + 2 * e.toNat) := by
  change ((2#64 + (e <<< (1 : Nat))) <<< (3 : Nat)).toNat = _ ∧
    ((3#64 + (e <<< (1 : Nat))) <<< (3 : Nat)).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq,
    show (2#64 : BitVec 64).toNat = 2 from rfl, show (3#64 : BitVec 64).toNat = 3 from rfl]
  omega

private theorem ord_tmp_set7 {tmpWs : List (BitVec 64)} (htmpL : tmpWs.length = 7)
    (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) :
    ((((((tmpWs.set 0 a0).set 1 a1).set 2 a2).set 3 a3).set 4 a4).set 5 a5).set 6 a6 =
      [a0, a1, a2, a3, a4, a5, a6] := by
  rcases tmpWs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try cases htmpL
  rfl

public theorem cpc_check_ord_edges_wp (Γ : Env)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_justify_lfk_hyp" cpcJustifyLfkHypSpec) :
    ∀ xs m Q X, cpcCheckOrdEdgesSpec xs m Q X →
      Func.wp Γ cpc_check_ord_edges_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ordPtr, vmapPtr, nvAndSort, scratchPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     ordOff, vmapOff, ordWs, scrLen, F,
     hstepPtr, hact, hnvPos, hnvLe, hasLe, hneLe,
     hordPtr, hordLen, hordBnd, hordBytes, hvmPtr, hvmBnd,
     hscrPtr, hscrLen, hscrMin, hm, hQ⟩
  let d : DagView := ⟨p, c⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
  let arithSort := (nvAndSort >>> 32).toNat
  let auxOff := c.header.layout.auxOff
  let nEdges := (ordWs.getD 1 0#64).toNat
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _⟩
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  have hinv := rawDagCtx_inv hctx
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    have ht := hdagC.2.2.2.2; rw [← hinv.2.2.1, ← hinv.2.2.2.1] at ht
    exact Nat.lt_trans ht (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hscrPtrNat : scratchPtr.toNat = workPtr.toNat + wl.scratchOff := by
    rw [hscrPtr, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hscrFit : scratchPtr.toNat + scrLen < 2 ^ 64 := by
    rw [hscrPtrNat, hscrLen, Nat.add_assoc, Nat.add_sub_of_le hscrOffLe]; exact hworkFit
  have hsubScrNat : (scratchPtr + 64#64).toNat = scratchPtr.toNat + 64 := by
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hstWorkLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have havailNat : ((workPtr + workLen) - (scratchPtr + 64#64)).toNat = scrLen - 64 := by
    have hwe : (workPtr + workLen).toNat = workPtr.toNat + workLen.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt hworkFit]
    have hle : (scratchPtr + 64#64).toNat ≤ (workPtr + workLen).toNat := by
      rw [hwe, hsubScrNat, hscrPtrNat]; dsimp only [wl] at hscrOffLe hscrLen ⊢; omega
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), hwe, hsubScrNat, hscrPtrNat]
    dsimp only [wl] at hscrOffLe hscrLen ⊢; omega
  have hwEq : ∀ w < ordWs.length, ordWs.getD w 0#64 = auxRd64 cert (auxOff + ordOff + 8 * w) := by
    intro w hw
    have hb : bytes64 ordWs = (cert.drop (auxOff + ordOff)).take (8 * ordWs.length) := hordBytes
    rw [← bytes64_getD_auxRd64 ordWs w hw, hb, auxRd64_take (by omega), auxRd64_drop]
  have hneRd : auxRd64 cert (auxOff + ordOff + 8) = ordWs.getD 1 0#64 := by
    rw [hwEq 1 (by omega)]
  have hmUnp : (region scratchPtr scrLen ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m := by
    rw [cpcWorkAt_eq_loc, ← hscrPtr] at hm; exact sep_cast hm (by ac_rfl)
  obtain ⟨tmpWs0, htmp0L, hmCarve0⟩ := ord_carve_scratch (by omega) hscrFit hmUnp
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmSt0 : (bytes workPtr ws.state.toBytes ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        region scratchPtr scrLen ⋆ F)) m := by
    rw [cpcWorkAt_eq_loc, ← hscrPtr] at hm; exact sep_cast hm (by ac_rfl)
  have hnv1Nat : ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat = nVars + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp cpc_check_ord_edges_body
  c0_hstraight
  refine wp_call_aux_rd64 hAux64 (auxOff + ordOff) hmCert0 hordPtr hcertFit
    (by change auxOff + ordOff + 8 + 8 ≤ cert.length; omega) ?_
  c0_hstraight
  refine wp_load_state_u64 40 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  c0_hstraight; rw [hstWorkLen]
  refine wp_lfk_fast_init hAux32 (pW := workPtr) (workLen := workLen) (pC := certPtr)
    (vmapBase := auxOff + vmapOff) (scrLen := scrLen - 64)
    (R := bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
      array (t := i64) scratchPtr tmpWs0 ⋆ region (scratchPtr + 56#64) 8 ⋆ F)
    hcertFit hvmPtr
    (by change auxOff + vmapOff + 4 * (1 + ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat) ≤ _
        rw [hnv1Nat]; omega)
    (by change 0 < ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat; rw [hnv1Nat]; omega)
    (by change ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat ≤ _; rw [hnv1Nat]; omega)
    (by change ((workPtr + workLen) - (scratchPtr + 64#64)).toNat ≤ _
        rw [havailNat]; exact Nat.le_refl _)
    (by change (scratchPtr + 64#64).toNat ≥ _; rw [hsubScrNat, hscrPtrNat]; omega)
    (by change (scratchPtr + 64#64).toNat + _ = _
        rw [hsubScrNat, hscrPtrNat]; dsimp only [wl] at hscrOffLe hscrLen ⊢; omega)
    hworkFit
    (by have h64 : (scratchPtr + (64 : Val i64), ()).1 = scratchPtr + 64#64 := rfl
        rw [h64]; exact sep_cast hmCarve0 (by ac_rfl))
    fun fmBv ScrPred mInit hfm01 hfm0 hfm1 hUncarve hmInit => ?_
  have hUnpackExit : ∀ {tmpWs : List (BitVec 64)} {m' : Mem 64},
      tmpWs.length = 7 →
      OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws tmpWs ScrPred F m' →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl scrLen ws ⋆ F) m' := by
    intro tmpWs m' hL hm'
    have hUnc := hUncarve m'
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
        array (t := i64) scratchPtr tmpWs ⋆ region (scratchPtr + 56#64) 8 ⋆ F)
      (sep_cast hm' (by dsimp only [OrdEdgeMem]; ac_rfl))
    have h1 : (array (t := i64) scratchPtr tmpWs ⋆ region (scratchPtr + 56#64) 8 ⋆
        region (scratchPtr + 64#64) (scrLen - 64) ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ F)) m' := by
      have h64 : (scratchPtr + (64 : Val i64), ()).1 = scratchPtr + 64#64 := rfl
      rw [h64] at hUnc; exact sep_cast hUnc (by ac_rfl)
    have hr := ord_uncarve_scratch (by omega) hscrFit hL h1
    rw [cpcWorkAt_eq_loc, ← hscrPtr]; exact sep_cast hr (by ac_rfl)
  have hret0_ord : ∀ {tmpWs : List (BitVec 64)} {m' : Mem 64},
      tmpWs.length = 7 →
      OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws tmpWs ScrPred F m' →
      Q (0#64, ()) m' :=
    fun hL hm' => hQ 0#64 _ (Or.inl rfl) (hUnpackExit hL hm') (fun hc => absurd hc (by decide))
  have hfmLe : fmBv.toNat ≤ 1 := by rcases hfm01 with rfl | rfl <;> decide
  let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 nVars
  refine wp_loop_inv (ts := [i64])
    (fun (eBv, ()) ml =>
      eBv.toNat ≤ nEdges ∧
      (∀ i < eBv.toNat,
        let uv := ordWs.getD (2 + 2 * i) 0#64
        let ek := ordWs.getD (3 + 2 * i) 0#64
        let eu := (uv &&& 0xFFFFFFFF#64).toNat
        let ev := (uv >>> 32).toNat
        eu < nVars ∧ ev < nVars ∧
        DagLinHypJustified d premTerms s.header.concl arithSort vmapTids
          ⟨.le, [⟨eu + 1, 1⟩, ⟨ev + 1, -1⟩, ⟨0, -ek.toInt⟩]⟩) ∧
      ∃ tmpWs : List (BitVec 64), tmpWs.length = 7 ∧
        OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws tmpWs ScrPred F ml)
    (fun (eBv, ()) _ => nEdges - eBv.toNat)
    (fun _ hJe => by
      c0_hfast_nogrp_nobound
      exact hJe (0#64, ()) mInit
        ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), tmpWs0, htmp0L,
         sep_cast hmInit (by dsimp only [OrdEdgeMem]; ac_rfl)⟩)
    (fun Je ⟨eBv, ⟨⟩⟩ ml ⟨heLe, hEdgesOk, tmpWs, htmpL, hmL⟩ ihE => ?_)
  try dsimp only [Blocks.get]
  c0_hstraight
  refine wp_jnz_split' (fun heLtB => ?_) (fun heGeB => ?_)
  · have heLt : eBv.toNat < nEdges := by
      dsimp only [Arg.val] at heLtB
      change (eBv.ult (auxRd64 cert (auxOff + ordOff + 8))) = true at heLtB
      rw [hneRd, BitVec.ult, decide_eq_true_eq] at heLtB; exact heLtB
    rcases bv64_ord_edge_offs (e := eBv) (by omega) with ⟨hoffUv, hoffEk⟩
    have hmCertL : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          array (t := i64) scratchPtr tmpWs ⋆ region (scratchPtr + 56#64) 8 ⋆
          ScrPred ⋆ F)) ml :=
      sep_cast hmL (by dsimp only [OrdEdgeMem]; ac_rfl)
    c0_hstraight
    refine wp_call_aux_rd64 hAux64 (auxOff + ordOff) hmCertL hordPtr hcertFit
      (by dsimp only [Arg.val]; rw [hoffUv]; omega) ?_
    c0_hstraight
    refine wp_call_aux_rd64 hAux64 (auxOff + ordOff) hmCertL hordPtr hcertFit
      (by dsimp only [Arg.val]; rw [hoffEk]; omega) ?_
    c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0_hfast_nobound; exact hret0_ord htmpL hmL) (fun heuLtB => ?_)
    c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0_hfast_nobound; exact hret0_ord htmpL hmL) (fun hevLtB => ?_)
    c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0_hfast_nobound; exact hret0_ord htmpL hmL) (fun hekLoB => ?_)
    c0_hstraight
    refine wp_jnz_split'
      (fun _ => by c0_hfast_nobound; exact hret0_ord htmpL hmL) (fun hekHiB => ?_)
    let uvBv := auxRd64 cert
      (auxOff + ordOff + (((2 : Val i64) + (eBv <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat)
    let ekBv := auxRd64 cert
      (auxOff + ordOff + (((3 : Val i64) + (eBv <<< OfNat.ofNat 1)) <<< OfNat.ofNat 3).toNat)
    let euBv : BitVec 64 := uvBv &&& 0xFFFFFFFF#64
    let evBv : BitVec 64 := uvBv >>> 32
    have huvOrd : uvBv = ordWs.getD (2 + 2 * eBv.toNat) 0#64 := by
      dsimp only [uvBv]; rw [hoffUv, ← hwEq (2 + 2 * eBv.toNat) (by omega)]
    have hekOrd : ekBv = ordWs.getD (3 + 2 * eBv.toNat) 0#64 := by
      dsimp only [ekBv]; rw [hoffEk, ← hwEq (3 + 2 * eBv.toNat) (by omega)]
    have heuLt : euBv.toNat < nVars := by
      dsimp only [Arg.val] at heuLtB
      rw [BitVec.ule, decide_eq_false_iff_not] at heuLtB
      change ¬ nVars ≤ euBv.toNat at heuLtB; omega
    have hevLt : evBv.toNat < nVars := by
      dsimp only [Arg.val] at hevLtB
      rw [BitVec.ule, decide_eq_false_iff_not] at hevLtB
      change ¬ nVars ≤ evBv.toNat at hevLtB; omega
    have hekLo : -0x10000000000000 < ekBv.toInt := bv64_gt_neg52 hekLoB
    have hekHi : ekBv.toInt < 0x10000000000000 := bv64_lt_pos52 hekHiB
    have hmTmp0 : (array (t := i64) scratchPtr tmpWs ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          region (scratchPtr + 56#64) 8 ⋆ ScrPred ⋆ F)) ml :=
      sep_cast hmL (by dsimp only [OrdEdgeMem]; ac_rfl)
    c0_hstraight
    refine wp_store_acc64 scratchPtr 0 (by omega) hmTmp0 (by dsimp only [Arg.val]; simp)
      fun m1 hm1 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 1 (by simp only [List.length_set, htmpL]; decide) hm1 rfl
      fun m2 hm2 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 2 (by simp only [List.length_set, htmpL]; decide) hm2 rfl
      fun m3 hm3 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 3 (by simp only [List.length_set, htmpL]; decide) hm3 rfl
      fun m4 hm4 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 4 (by simp only [List.length_set, htmpL]; decide) hm4 rfl
      fun m5 hm5 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 5 (by simp only [List.length_set, htmpL]; decide) hm5 rfl
      fun m6 hm6 => ?_
    c0_hstraight
    refine wp_store_acc64 scratchPtr 6 (by simp only [List.length_set, htmpL]; decide) hm6 rfl
      fun m7 hm7 => ?_
    dsimp only [Arg.val] at hm7
    let tmpNew : List (BitVec 64) := [768#64, euBv + 1#64, 1#64, evBv + 1#64, -1#64, 0#64, -ekBv]
    have htmpEq : ((((((tmpWs.set 0 ((3 : Val i64) <<< OfNat.ofNat 8)).set 1
        (euBv + (1 : Val i64))).set 2 (1 : Val i64)).set 3
        (evBv + (1 : Val i64))).set 4 (-(1 : Val i64))).set 5
        (0 : Val i64)).set 6 (-ekBv) = tmpNew :=
      ord_tmp_set7 htmpL _ _ _ _ _ _ _
    have hm7' : (array (t := i64) scratchPtr tmpNew ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
          region (scratchPtr + 56#64) 8 ⋆ ScrPred ⋆ F)) m7 :=
      htmpEq ▸ hm7
    clear hm7; rename_i _ _; let hm7 := hm7'
    have hnv32 : nVars + 1 < 2 ^ 32 := by omega
    rcases ord_tmp_hyp_decode (eu := euBv) (ev := evBv) (ek := ekBv)
      (by omega) (by omega) hekLo hekHi with ⟨hhyBsLen, hhyBsDec⟩
    have harrBytes : (array (t := i64) scratchPtr tmpNew : Mem 64 → Prop) =
        bytes scratchPtr (bytes64 tmpNew) := by
      rw [← array64_eq_array, Common.array64_eq_bytes scratchPtr tmpNew
        (by show 8 * 7 ≤ 2 ^ 64; decide)]
    rcases bv64_pack_nv_as_fm_hint (nv := (nvAndSort &&& 0xFFFFFFFF#64) + 1#64)
      (asBv := nvAndSort >>> 32) (fmBv := fmBv) (hintBv := eBv)
      (by rw [hnv1Nat]; exact hnv32) hasLe hfmLe with ⟨hnv1Lo, hnv1Hi, hnv1Fm⟩
    rw [hnv1Nat] at hnv1Lo
    let nvsBv : BitVec 64 :=
      ((((nvAndSort &&& 0xFFFFFFFF#64) + 1#64) ||| ((nvAndSort >>> 32) <<< (32 : Nat))) |||
        (fmBv <<< (33 : Nat))) ||| (eBv <<< (34 : Nat))
    have hscr64Val : scratchPtr + (64 : Val i64) = scratchPtr + 64#64 := rfl
    have hAfterJust : ∀ {hc : _} (rJ : BitVec 64) (m8 : Mem 64), (rJ = 0#64 ∨ rJ = 1#64) →
        OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws tmpNew ScrPred F m8 →
        (rJ = 1#64 → DagLinHypJustified d premTerms s.header.concl arithSort vmapTids
          ⟨.le, [⟨euBv.toNat + 1, 1⟩, ⟨evBv.toNat + 1, -1⟩, ⟨0, -ekBv.toInt⟩]⟩) →
        wp Γ Q X
          (.let_ (Op.mk (.cmp .eq i64 .bool hc) (Arg.var rJ, Arg.imm 0, ())) fun p =>
           .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
             (.let_ (Op.mk (.add i64) (Arg.var eBv, Arg.imm 1, ())) fun e1 =>
              .jump Je (Arg.var e1.1, ()))) m8 := by
      intro _ rJ m8 hrJ01 hm8Ord hrJOk
      c0_hstraight
      refine wp_jnz_split'
        (fun _ => by c0_hfast_nobound; exact hret0_ord (by rfl) hm8Ord)
        (fun hrJNe0 => ?_)
      c0_hfast_nogrp_nobound
      have he1 : (eBv + (1 : Val i64)).toNat = eBv.toNat + 1 := by
        change (eBv + 1#64).toNat = _; rw [BitVec.toNat_add,
          show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hjust1 := hrJOk (hrJ01.resolve_left (of_decide_eq_false hrJNe0))
      refine ihE (eBv + (1 : Val i64), ()) m8 (by dsimp only; rw [he1]; omega)
        ⟨by rw [he1]; omega, fun i hi => ?_, tmpNew, rfl, hm8Ord⟩
      rw [he1] at hi
      by_cases hie : i < eBv.toNat
      · exact hEdgesOk i hie
      · have hiEq : i = eBv.toNat := by omega
        subst hiEq
        dsimp only [euBv, evBv] at heuLt hevLt hjust1
        rw [huvOrd] at heuLt hevLt hjust1; rw [hekOrd] at hjust1
        exact ⟨heuLt, hevLt, hjust1⟩
    c0_hstraight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    have hnvsEq : (((((nvAndSort &&& (4294967295 : Val i64)) + (1 : Val i64) |||
        (nvAndSort >>> OfNat.ofNat 32) <<< OfNat.ofNat 32) |||
        fmBv <<< OfNat.ofNat 33) ||| eBv <<< OfNat.ofNat 34)) = nvsBv := rfl
    rw [hnvsEq, hscr64Val]; apply hJust
    unfold cpcJustifyLfkHypSpec; dsimp only [nvsBv]; rw [hnv1Fm]
    by_cases hfm : fmBv = 0#64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfm)]
      have hScrEq : ScrPred = region (scratchPtr + 64#64) (scrLen - 64) := hfm0 hfm
      have hmJust : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          bytes scratchPtr (bytes64 tmpNew) ⋆ region (scratchPtr + 64#64) (scrLen - 64) ⋆
          (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
            region (scratchPtr + 56#64) 8 ⋆ F)) m7 := by
        rw [harrBytes, hScrEq] at hm7; exact sep_cast hm7 (by ac_rfl)
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
        vmapOff, bytes64 tmpNew,
        ⟨.le, [⟨euBv.toNat + 1, 1⟩, ⟨evBv.toNat + 1, -1⟩, ⟨0, -ekBv.toInt⟩]⟩,
        scrLen - 64, bytes scratchPtr (bytes64 tmpNew), _,
        hstepPtr, hactCopy,
        by rw [hnv1Lo]; omega, by rw [hnv1Lo]; omega, by rw [hnv1Hi]; exact hasLe,
        hvmPtr, by rw [hnv1Lo]; omega, hhyBsDec, by rw [hnv1Lo]; omega,
        by dsimp only [wl] at hscrPtrNat hscrOffLe ⊢; rw [hsubScrNat, hscrPtrNat]; omega,
        by dsimp only [wl] at hscrPtrNat hscrOffLe ⊢; rw [hsubScrNat, hscrPtrNat, hscrLen]; omega,
        Or.inl ⟨by rw [hhyBsLen]; omega, rfl⟩,
        hmJust, fun rJ m8 hrJ01 hm8 hrJOk => ?_⟩
      have hm8Ord : OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws tmpNew ScrPred F
          m8 := by
        rw [← harrBytes, ← hScrEq] at hm8; exact sep_cast hm8 (by dsimp only [OrdEdgeMem]; ac_rfl)
      exact hAfterJust rJ m8 hrJ01 hm8Ord fun h1 => by
        have hj := hrJOk h1; dsimp only at hj; rwa [hnv1Hi, hnv1Lo, Nat.add_sub_cancel] at hj
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfm)]
      rcases hfm1 hfm with ⟨htCap, remB, htWs, hScrEq, hreadyWf⟩
      change ScrPred = LfkFastReady (scratchPtr + 64#64)
        ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat htCap remB htWs at hScrEq
      change LfkFastReadyWf workPtr workLen (scratchPtr + 64#64)
        ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat htCap remB htWs at hreadyWf
      rw [hnv1Nat] at hScrEq hreadyWf
      have hmJust : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          bytes scratchPtr (bytes64 tmpNew) ⋆
          LfkFastReady (scratchPtr + 64#64) (nvsBv &&& 0xFFFFFFFF#64).toNat htCap remB htWs ⋆
          (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
            array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
            region (scratchPtr + 56#64) 8 ⋆ F)) m7 := by
        rw [harrBytes, hScrEq] at hm7; rw [hnv1Lo]; exact sep_cast hm7 (by ac_rfl)
      refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
        allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
        vmapOff, bytes64 tmpNew,
        ⟨.le, [⟨euBv.toNat + 1, 1⟩, ⟨evBv.toNat + 1, -1⟩, ⟨0, -ekBv.toInt⟩]⟩,
        htCap, remB, htWs, bytes scratchPtr (bytes64 tmpNew), _,
        hstepPtr, hactCopy,
        by rw [hnv1Lo]; omega, by rw [hnv1Lo]; omega, by rw [hnv1Hi]; exact hasLe,
        hvmPtr, by rw [hnv1Lo]; omega, hhyBsDec, by rw [hnv1Lo]; exact hreadyWf,
        Or.inl ⟨by rw [hhyBsLen]; omega, rfl⟩,
        hmJust, fun rJ m8 hrJ01 hm8 hrJOk => ?_⟩
      have hm8Ord : OrdEdgeMem in0Ptr certPtr workPtr scratchPtr in0 cert wl ws tmpNew ScrPred F
          m8 := by
        rw [hnv1Lo, ← harrBytes, ← hScrEq] at hm8
        exact sep_cast hm8 (by dsimp only [OrdEdgeMem]; ac_rfl)
      exact hAfterJust rJ m8 hrJ01 hm8Ord fun h1 => by
        have hj := hrJOk h1; dsimp only at hj; rwa [hnv1Hi, hnv1Lo, Nat.add_sub_cancel] at hj
  · have heEq : eBv.toNat = nEdges := by
      dsimp only [Arg.val] at heGeB
      change (eBv.ult (auxRd64 cert (auxOff + ordOff + 8))) = false at heGeB
      rw [hneRd, BitVec.ult, decide_eq_false_iff_not] at heGeB; omega
    rw [heEq] at hEdgesOk
    c0_hfast_nobound
    refine hQ 1#64 ml (Or.inr rfl) (hUnpackExit htmpL hmL) fun _ => ?_
    dsimp only; intro e heMem
    exact decodeEdges_forall_of_idx
      (P := fun e => e.u < nVars ∧ e.v < nVars ∧
        DagLinHypJustified d premTerms s.header.concl arithSort vmapTids
          ⟨.le, [⟨e.u + 1, 1⟩, ⟨e.v + 1, -1⟩, ⟨0, -e.k⟩]⟩)
      nEdges 2
      (fun i hi => by
        have h1 := hEdgesOk i hi
        dsimp only at h1 ⊢
        rwa [show 3 + 2 * i = 2 + 2 * i + 1 by omega] at h1) e heMem


#assert_std3 cpc_lin_mul_i64_wp
#assert_std3 cpc_validate_vmap_wp
#assert_std3 cpc_justify_lfk_hyp_wp
#assert_std3 cpc_check_ord_edges_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
