/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeSym
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Core, Int, & Non-Indexed BitVec Operator Typing WP Proofs (`Cpc.Proofs.Validate.NodeOpsCoreInt`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps):
1. Structural `rawOpChildren` decomposition helpers (`cnt = 0, 1, 2, 3, ≥ 1`) shared with
   `NodeOpsBvTable.lean`.
2. WP soundness theorems for:
   - `cpc_check_op_core`
   - `cpc_check_op_int`
   - `cpc_check_op_bv_simple`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Structural `rawOpChildren` Helpers (`cnt = 0, 1, 2, 3, ≥ 1`) -/

@[expose] public def rawOpCnt (nr : CpcNodeRec) : Nat :=
  if (nr.op_ar >>> 16) = 3#32 then nr.a1.toNat else (nr.op_ar >>> 16).toNat

public theorem rawOpChildren_length (poolBs : List UInt8) (poolWordOff : Nat) (nr : CpcNodeRec) :
    (rawOpChildren poolBs poolWordOff nr).length = rawOpCnt nr := by
  unfold rawOpChildren rawOpCnt
  dsimp only
  rw [List.length_map, List.length_range]

private theorem rawOpChildren_cnt0 {poolBs : List UInt8} {poolWordOff : Nat} {nr : CpcNodeRec}
    (h0 : rawOpCnt nr = 0) :
    rawOpChildren poolBs poolWordOff nr = [] := by
  apply List.eq_nil_of_length_eq_zero
  rw [rawOpChildren_length, h0]

public theorem rawOpChildren_cnt1 {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (h1 : rawOpCnt (rawNodeRec in0 cert selfId) = 1) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    (nr.op_ar >>> 16) = 1#32 ∧
    rawOpChildren t.1 (t.2.1 / 4) nr = [nr.a0.toNat] ∧
    nr.a0.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert nr.a0.toNat).sort_id.toNat < rawSortBound isCert in0 cert := by
  dsimp only
  unfold rawOpCnt at h1
  rcases hfr.2.2 with ⟨har, _⟩ | ⟨har, ha0Lt, _⟩ | ⟨har, _⟩ | ⟨har, ha1Ge3, _⟩
  · rw [har, ite_eq_right (by decide)] at h1; exact absurd h1 (by decide)
  · have hb := Nat.lt_trans ha0Lt hctx.2.1
    have hs := (hctx.2.2.2 _ ha0Lt).1
    refine ⟨har, ?_, hb, hs⟩
    unfold rawOpChildren; dsimp only
    rw [har, ite_eq_right (by decide)]; rfl
  · rw [har, ite_eq_right (by decide)] at h1; exact absurd h1 (by decide)
  · rw [har, ite_eq_left rfl] at h1; rw [h1] at ha1Ge3; exact absurd ha1Ge3 (by decide)

public theorem rawOpChildren_cnt2 {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId : Nat}
    (hctx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (h2 : rawOpCnt (rawNodeRec in0 cert selfId) = 2) :
    let nr := rawNodeRec in0 cert selfId
    let t := rawLocalPoolLit isCert in0 cert
    (nr.op_ar >>> 16) = 2#32 ∧
    rawOpChildren t.1 (t.2.1 / 4) nr = [nr.a0.toNat, nr.a1.toNat] ∧
    nr.a0.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert nr.a0.toNat).sort_id.toNat < rawSortBound isCert in0 cert ∧
    nr.a1.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert nr.a1.toNat).sort_id.toNat < rawSortBound isCert in0 cert := by
  dsimp only
  unfold rawOpCnt at h2
  rcases hfr.2.2 with ⟨har, _⟩ | ⟨har, _⟩ | ⟨har, ha0Lt, ha1Lt⟩ | ⟨har, ha1Ge3, _⟩
  · rw [har, ite_eq_right (by decide)] at h2; exact absurd h2 (by decide)
  · rw [har, ite_eq_right (by decide)] at h2; exact absurd h2 (by decide)
  · have hb0 := Nat.lt_trans ha0Lt hctx.2.1; have hs0 := (hctx.2.2.2 _ ha0Lt).1
    have hb1 := Nat.lt_trans ha1Lt hctx.2.1; have hs1 := (hctx.2.2.2 _ ha1Lt).1
    refine ⟨har, ?_, hb0, hs0, hb1, hs1⟩
    unfold rawOpChildren; dsimp only
    rw [har, ite_eq_right (by decide)]; rfl
  · rw [har, ite_eq_left rfl] at h2; rw [h2] at ha1Ge3; exact absurd ha1Ge3 (by decide)

public theorem rawOpFramed_child_k {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {selfId k : Nat}
    (hctx : RawOpNodeCtx isCert in0Ptr in0 certPtr cert selfId)
    (hfr : RawOpFramedAt isCert in0 cert selfId)
    (hk : k < rawOpCnt (rawNodeRec in0 cert selfId)) :
    let nr := rawNodeRec in0 cert selfId
    let ar := nr.op_ar >>> 16
    let t := rawLocalPoolLit isCert in0 cert
    let cid := rawOpChildAt t.1 (t.2.1 / 4) ar nr.a0 nr.a1 k
    1 ≤ ar.toNat ∧ ar.toNat ≤ 3 ∧
    (ar = 3#32 → k < nr.a1.toNat ∧ 4 * (t.2.1 / 4 + nr.a0.toNat + nr.a1.toNat) ≤ t.1.length) ∧
    cid.toNat ∈ rawOpChildren t.1 (t.2.1 / 4) nr ∧
    cid.toNat < rawNodeBound isCert in0 cert ∧
    (rawNodeRec in0 cert cid.toNat).sort_id.toNat < rawSortBound isCert in0 cert := by
  dsimp only
  have hlpB := rawLocalPoolLit_bounds_proj hctx.1
  dsimp only at hlpB
  have harLe3 : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≤ 3 := hfr.2.1
  have harGe1 : 1 ≤ ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat := by
    by_cases h0 : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 0#32
    · unfold rawOpCnt at hk; rw [h0, ite_eq_right (by decide)] at hk
      exact absurd hk (Nat.not_lt_zero k)
    · exact Nat.pos_of_ne_zero fun h => h0 (BitVec.eq_of_toNat_eq h)
  have h3Imp : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 3#32 →
      k < (rawNodeRec in0 cert selfId).a1.toNat ∧
      4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4 +
        (rawNodeRec in0 cert selfId).a0.toNat +
        (rawNodeRec in0 cert selfId).a1.toNat) ≤
        (rawLocalPoolLit isCert in0 cert).1.length := by
    intro h3
    have hkA1 : k < (rawNodeRec in0 cert selfId).a1.toNat := by
      unfold rawOpCnt at hk; rw [h3, ite_eq_left rfl] at hk; exact hk
    rcases hfr.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, _, ha01, _⟩
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · have ha01' : (rawNodeRec in0 cert selfId).a0.toNat +
          (rawNodeRec in0 cert selfId).a1.toNat ≤ (rawLocalPoolLit isCert in0 cert).2.2.1 := by
        cases isCert <;> exact ha01
      exact ⟨hkA1, Nat.le_trans
        (Nat.mul_le_mul_left 4 (by rw [Nat.add_assoc]; exact Nat.add_le_add_left ha01' _))
        hlpB.2.2.2.1⟩
  have hmem :
      (rawOpChildAt (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4)
        ((rawNodeRec in0 cert selfId).op_ar >>> 16)
        (rawNodeRec in0 cert selfId).a0 (rawNodeRec in0 cert selfId).a1 k).toNat ∈
      rawOpChildren (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4) (rawNodeRec in0 cert selfId) := by
    unfold rawOpChildren; dsimp only
    apply List.mem_map_of_mem
    rw [List.mem_range]; exact hk
  have hcidLt := rawOpFramed_children_lt hfr _ hmem
  have hb := Nat.lt_trans hcidLt hctx.2.1
  have hs := (hctx.2.2.2 _ hcidLt).1
  exact ⟨harGe1, harLe3, h3Imp, hmem, hb, hs⟩

public theorem rawOpChildren_cnt3 (poolBs : List UInt8) (poolWordOff : Nat) (nr : CpcNodeRec)
    (h3 : rawOpCnt nr = 3) :
    let ar := nr.op_ar >>> 16
    rawOpChildren poolBs poolWordOff nr =
      [(rawOpChildAt poolBs poolWordOff ar nr.a0 nr.a1 0).toNat,
       (rawOpChildAt poolBs poolWordOff ar nr.a0 nr.a1 1).toNat,
       (rawOpChildAt poolBs poolWordOff ar nr.a0 nr.a1 2).toNat] := by
  dsimp only
  unfold rawOpChildren
  dsimp only
  change ((List.range (rawOpCnt nr)).map _) = _
  rw [h3]
  rfl

private theorem rawOpChildren_pos_cons (poolBs : List UInt8) (poolWordOff : Nat) (nr : CpcNodeRec)
    (hpos : 1 ≤ rawOpCnt nr) :
    let ar := nr.op_ar >>> 16
    let c0 := (rawOpChildAt poolBs poolWordOff ar nr.a0 nr.a1 0).toNat
    ∃ rest,
      rawOpChildren poolBs poolWordOff nr = c0 :: rest ∧
      rest.length = rawOpCnt nr - 1 := by
  dsimp only
  unfold rawOpChildren
  dsimp only
  change ∃ rest, (List.range (rawOpCnt nr)).map _ = _ :: rest ∧ _
  obtain ⟨m, hm⟩ : ∃ m, rawOpCnt nr = m + 1 := ⟨rawOpCnt nr - 1, (Nat.sub_add_cancel hpos).symm⟩
  rw [hm, List.range_succ_eq_map]
  refine ⟨((List.range m).map (· + 1)).map fun j =>
    (rawOpChildAt poolBs poolWordOff (nr.op_ar >>> 16) nr.a0 nr.a1 j).toNat, rfl, ?_⟩
  rw [List.length_map, List.length_map, List.length_range, Nat.add_sub_cancel]

/-! ## 2. `wp_jnz_split`, `rawOpCnt` Ternary Join Helpers, & `cpc_check_op_core_wp` -/

public theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X e1 m)
    (hf : c.val = false → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz c e1 e2) m := by
  rw [wp_jnz]
  exact ⟨ht, hf⟩

public theorem rawOpCnt_of_shiftr16_eq3 {nr : CpcNodeRec}
    (h : nr.op_ar >>> (16 : Val i32) = (3 : Val i32)) :
    nr.a1.toNat = rawOpCnt nr :=
  (ite_eq_left (h : (nr.op_ar >>> 16) = 3#32)).symm

public theorem rawOpCnt_of_shiftr16_ne3 {nr : CpcNodeRec}
    (h : ¬ nr.op_ar >>> (16 : Val i32) = (3 : Val i32)) :
    (nr.op_ar >>> (16 : Val i32)).toNat = rawOpCnt nr :=
  (ite_eq_right (h : (nr.op_ar >>> 16) ≠ 3#32)).symm

private theorem cnt_eq_of_eq {cnt c : BitVec 32} {n : Nat}
    (hcnt : cnt.toNat = n) (hc : cnt = c) : n = c.toNat :=
  hcnt.symm.trans (congrArg BitVec.toNat hc)

private theorem loadVal_rawNodeRec {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {nid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hnid : nid < rawNodeBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    let p := rawNodeAddr in0Ptr certPtr in0 cert nid
    let nr := rawNodeRec in0 cert nid
    loadVal m i32 p = some nr.a0 ∧
    loadVal m i32 (p + 4#64) = some nr.a1 ∧
    loadVal m i32 (p + 8#64) = some nr.op_ar := by
  obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hdag hnid hm
  dsimp only
  have hlen : (rawNodeRec in0 cert nid).toBytes.length = 16 :=
    (rawNodeRec in0 cert nid).toBytes_length
  have h0 : loadVal m i32 (rawNodeAddr in0Ptr certPtr in0 cert nid) =
      some (rawNodeRec in0 cert nid).a0 := by
    have h := hmN
    rw [bytes_prefix_rw _ _ _ 4 (hlen ▸ by decide) (hlen ▸ by decide)
      (rawNodeRec in0 cert nid).slice_a0, sep_assoc] at h
    exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes h (by decide)
  have h1 : loadVal m i32 (rawNodeAddr in0Ptr certPtr in0 cert nid + 4#64) =
      some (rawNodeRec in0 cert nid).a1 := by
    have h := hmN
    rw [bytes_slice_rw _ _ _ 4 4 (hlen ▸ by decide) (hlen ▸ by decide)
      (rawNodeRec in0 cert nid).slice_a1, sep_assoc] at h
    exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes h (by decide)
  have h2 : loadVal m i32 (rawNodeAddr in0Ptr certPtr in0 cert nid + 8#64) =
      some (rawNodeRec in0 cert nid).op_ar := by
    have h := hmN
    rw [bytes_slice_rw _ _ _ 8 4 (hlen ▸ by decide) (hlen ▸ by decide)
      (rawNodeRec in0 cert nid).slice_op_ar, sep_assoc] at h
    exact FC.C0Stepper.loadVal_toBytes_bv_of_bytes h (by decide)
  exact ⟨h0, h1, h2⟩

public theorem cpc_check_op_core_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAllSp : Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec) :
    ∀ xs m Q X, cpcCheckOpCoreSpec xs m Q X →
      Func.wp Γ cpc_check_op_core_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, op, declSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlpB := rawLocalPoolLit_bounds_proj hctx.1
  dsimp only at hlpB
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpCoreOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by
    cases (isCertW != 0#32) <;> exact hQ
  have ⟨hlA0, hlA1, hlOpAr⟩ := loadVal_rawNodeRec hctx.1 hctx.2.1 hm
  dsimp only [Func.wp, cpc_check_op_core_body]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hctx.2.1, hm, ?_⟩
  c0_hfast_nogrp_nobound
  refine ⟨nr.op_ar, hlOpAr, ?_⟩
  c0_hfast_nogrp_nobound
  refine wp_join_same (ts := [i32])
    (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
    (fun _jC (cnt, ()) hcnt => ?_)
    (fun _jC hJC => by
      c0_hfast_nobound
      · refine ⟨nr.a1, hlA1, ?_⟩; c0_hfast_nobound
        exact hJC _ (rawOpCnt_of_shiftr16_eq3 (by assumption))
      · exact hJC _ (rawOpCnt_of_shiftr16_ne3 (by assumption)))
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, fun hne => bne_iff_ne.mpr hne, hm, ?_⟩
  refine wp_join_same (ts := [])
    (fun () => op = 0x0002#32 ∨ op = 0x0003#32)
    (fun _ () hTF => ?_) (fun _j1 hJ1 => ?_)
  · c0_hfast_nobound; all_goals try exact herr0
    have hc0 : rawOpCnt nr = 0 := cnt_eq_of_eq hcnt (by assumption : cnt = 0#32)
    exact hQ' 1#64 (Or.inr rfl) fun _ => Or.inl ⟨hTF, rawOpChildren_cnt0 hc0, by assumption⟩
  · c0_hfast_nogrp_nobound; all_goals try exact herr0
    · exact hJ1 () (Or.inl (by assumption))
    · exact hJ1 () (Or.inr (by assumption))
    · -- `0x0008` (`NOT`)
      have hNot : op = 0x0008#32 := by assumption
      have hc1 : rawOpCnt nr = 1 := cnt_eq_of_eq hcnt (by assumption : cnt = 1#32)
      have hdB : declSp = 0#64 := by assumption
      rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hchEq, ha0B, ha0S⟩
      c0_hfast_nobound; refine ⟨nr.a0, hlA0, ?_⟩
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
      refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha0B, ha0S, hm, ?_⟩
      c0_hfast_nobound; all_goals try exact herr0
      exact hQ' 1#64 (Or.inr rfl) fun _ =>
        Or.inr (Or.inl ⟨hNot, nr.a0.toNat, hchEq, hdB, by assumption⟩)
    · -- `0x0009 | 0x000A | 0x000B` (`AND | OR | XOR`)
      refine wp_join_same (ts := [])
        (fun () => op = 0x0009#32 ∨ op = 0x000A#32 ∨ op = 0x000B#32)
        (fun _ () hAOX => ?_) (fun _j3 hJ3 => ?_)
      · c0_hfast_nobound; all_goals try exact herr0
        have hc2 : 2 ≤ rawOpCnt nr := hcnt ▸ Nat.le_of_not_lt (by assumption)
        have hdB : declSp = 0#64 := by assumption
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
        refine ⟨in0, cert, R, hctx, hfr, hm, fun r hr01 hr1 => ?_⟩
        c0_hfast_nobound
        apply hQ' r hr01; intro h1
        have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
            rawNodeSpack in0 cert c = 0#64 := by
          have h' := hr1 h1; cases (isCertW != 0#32) <;> exact h'
        exact Or.inr (Or.inr (Or.inl
          ⟨hAOX, by rw [rawOpChildren_length]; exact hc2, hdB, hall⟩))
      · c0_hfast_nogrp_nobound; all_goals try exact herr0
        · exact hJ3 () (Or.inl (by assumption))
        · exact hJ3 () (Or.inr (Or.inl (by assumption)))
        · exact hJ3 () (Or.inr (Or.inr (by assumption)))
        · -- `0x000C` (`IMPLIES`)
          have hImp : op = 0x000C#32 := by assumption
          have hc2 : rawOpCnt nr = 2 := cnt_eq_of_eq hcnt (by assumption : cnt = 2#32)
          have hdB : declSp = 0#64 := by assumption
          rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hchEq, ha0B, ha0S, ha1B, ha1S⟩
          c0_hfast_nobound; refine ⟨nr.a0, hlA0, ?_⟩
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
          refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha0B, ha0S, hm, ?_⟩
          c0_hfast_nobound; all_goals try exact herr0
          have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0#64 := by assumption
          refine ⟨nr.a1, hlA1, ?_⟩
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
          refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha1B, ha1S, hm, ?_⟩
          c0_hfast_nobound; all_goals try exact herr0
          exact hQ' 1#64 (Or.inr rfl) fun _ =>
            Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hImp, nr.a0.toNat, nr.a1.toNat, hchEq, hdB, hsp0, by assumption⟩)))
        · -- `0x000D | 0x000E` (`EQ | DISTINCT`)
          refine wp_join_same (ts := [])
            (fun () => op = 0x000D#32 ∨ op = 0x000E#32)
            (fun _ () hED => ?_) (fun _j5 hJ5 => ?_)
          · c0_hfast_nobound; all_goals try exact herr0
            have hc2 : 2 ≤ rawOpCnt nr := hcnt ▸ Nat.le_of_not_lt (by assumption)
            have hdB : declSp = 0#64 := by assumption
            rcases rawOpFramed_child_k hctx hfr (k := 0)
                (Nat.lt_of_lt_of_le (by decide) hc2) with ⟨har1, har3, h3Imp, _, hc0B, hc0S⟩
            refine ⟨nr.a0, hlA0, ?_⟩; c0_hfast_nobound; refine ⟨nr.a1, hlA1, ?_⟩
            obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
            refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
              t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp, hmBuf, ?_⟩
            clear hmBuf Rbuf; try c0_hfast_nobound
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
            refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hc0B, hc0S, hm, ?_⟩
            try c0_hfast_nobound
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
            refine ⟨in0, cert, R, hctx, hfr, hm, fun r hr01 hr1 => ?_⟩
            c0_hfast_nobound
            apply hQ' r hr01; intro h1
            have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                rawNodeSpack in0 cert c =
                  rawNodeSpack in0 cert
                    (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0).toNat := by
              have h' := hr1 h1; cases (isCertW != 0#32) <;> exact h'
            rcases rawOpChildren_pos_cons t.1 (t.2.1 / 4) nr
                (Nat.le_trans (by decide) hc2) with ⟨rest, hcons, _⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hED, by rw [rawOpChildren_length]; exact hc2, hdB, _, rest, hcons, hall⟩))))
          · c0_hfast_nogrp_nobound; all_goals try exact herr0
            · exact hJ5 () (Or.inl (by assumption))
            · exact hJ5 () (Or.inr (by assumption))
            · -- `0x000F` (`ITE`)
              have hIte : op = 0x000F#32 := by assumption
              have hc3 : rawOpCnt nr = 3 := cnt_eq_of_eq hcnt (by assumption : cnt = 3#32)
              rcases rawOpFramed_child_k hctx hfr (k := 0) (by rw [hc3]; decide) with
                ⟨har1, har3, h3Imp0, _, hc0B, hc0S⟩
              rcases rawOpFramed_child_k hctx hfr (k := 1) (by rw [hc3]; decide) with
                ⟨_, _, h3Imp1, _, hc1B, hc1S⟩
              rcases rawOpFramed_child_k hctx hfr (k := 2) (by rw [hc3]; decide) with
                ⟨_, _, h3Imp2, _, hc2B, hc2S⟩
              obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
              refine ⟨nr.a0, hlA0, ?_⟩; c0_hfast_nogrp_nobound; refine ⟨nr.a1, hlA1, ?_⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
              refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp0, hmBuf, ?_⟩
              refine ⟨nr.a0, hlA0, ?_⟩; c0_hfast_nogrp_nobound; refine ⟨nr.a1, hlA1, ?_⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
              refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp1, hmBuf, ?_⟩
              refine ⟨nr.a0, hlA0, ?_⟩; c0_hfast_nogrp_nobound; refine ⟨nr.a1, hlA1, ?_⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
              refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp2, hmBuf, ?_⟩
              clear hmBuf Rbuf; try c0_hfast_nobound
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
              refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hc1B, hc1S, hm, ?_⟩
              try c0_hfast_nobound
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
              refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hc0B, hc0S, hm, ?_⟩
              c0_hfast_nobound; all_goals try exact herr0
              have hsp0 : rawNodeSpack in0 cert
                  (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16)
                    nr.a0 nr.a1 0).toNat = 0#64 := by assumption
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
              refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hc2B, hc2S, hm, ?_⟩
              c0_hfast_nobound; all_goals try exact herr0
              exact hQ' 1#64 (Or.inr rfl) fun _ =>
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hIte, _, _, _, rawOpChildren_cnt3 t.1 (t.2.1 / 4) nr hc3,
                    hsp0, by first | assumption | (symm; assumption),
                    by first | assumption | (symm; assumption)⟩)))))
            · -- `0x0090` (`PURIFY`)
              have hPur : op = 0x0090#32 := by assumption
              have hc1 : rawOpCnt nr = 1 := cnt_eq_of_eq hcnt (by assumption : cnt = 1#32)
              rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hchEq, ha0B, ha0S⟩
              c0_hfast_nobound; refine ⟨nr.a0, hlA0, ?_⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
              refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha0B, ha0S, hm, ?_⟩
              c0_hfast_nobound; all_goals try exact herr0
              exact hQ' 1#64 (Or.inr rfl) fun _ =>
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨hPur, nr.a0.toNat, hchEq, by first | assumption | (symm; assumption)⟩)))))

/-! ## 3. `cpc_check_op_int_wp` -/

public theorem cpc_check_op_int_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAllSp : Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec) :
    ∀ xs m Q X, cpcCheckOpIntSpec xs m Q X →
      Func.wp Γ cpc_check_op_int_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, op, declSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpIntOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by
    cases (isCertW != 0#32) <;> exact hQ
  have ⟨hlA0, hlA1, hlOpAr⟩ := loadVal_rawNodeRec hctx.1 hctx.2.1 hm
  dsimp only [Func.wp, cpc_check_op_int_body]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hctx.2.1, hm, ?_⟩
  c0_hfast_nogrp_nobound
  refine ⟨nr.op_ar, hlOpAr, ?_⟩
  c0_hfast_nogrp_nobound
  refine wp_join_same (ts := [i32])
    (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
    (fun _jC (cnt, ()) hcnt => ?_)
    (fun _jC hJC => by
      c0_hfast_nobound
      · refine ⟨nr.a1, hlA1, ?_⟩; c0_hfast_nobound
        exact hJC _ (rawOpCnt_of_shiftr16_eq3 (by assumption))
      · exact hJC _ (rawOpCnt_of_shiftr16_ne3 (by assumption)))
  refine wp_join_same (ts := [])
    (fun () => op = 0x0020#32 ∨ op = 0x0021#32 ∨ op = 0x002D#32 ∨ op = 0x002E#32 ∨
      op = 0x0091#32 ∨ op = 0x0092#32)
    (fun _ () hU1 => ?_) (fun _j1 hJ1 => ?_)
  · c0_hfast_nobound; all_goals try exact herr0
    have hc1 : rawOpCnt nr = 1 := cnt_eq_of_eq hcnt (by assumption : cnt = 1#32)
    have hdI : declSp = 0x0000000100000000#64 := by assumption
    rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hchEq, ha0B, ha0S⟩
    refine ⟨nr.a0, hlA0, ?_⟩
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
    refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha0B, ha0S, hm, ?_⟩
    c0_hfast_nobound; all_goals try exact herr0
    exact hQ' 1#64 (Or.inr rfl) fun _ =>
      Or.inl ⟨hU1, nr.a0.toNat, hchEq, hdI, by assumption⟩
  · c0_hfast_nogrp_nobound; all_goals try exact herr0
    · exact hJ1 () (Or.inl (by assumption))
    · exact hJ1 () (Or.inr (Or.inl (by assumption)))
    · exact hJ1 () (Or.inr (Or.inr (Or.inl (by assumption))))
    · exact hJ1 () (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))
    · exact hJ1 () (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))))
    · exact hJ1 () (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by assumption))))))
    · -- `0x002F` (`INT_IS_POW2`)
      have hIsp : op = 0x002F#32 := by assumption
      have hc1 : rawOpCnt nr = 1 := cnt_eq_of_eq hcnt (by assumption : cnt = 1#32)
      have hdB : declSp = 0#64 := by assumption
      rcases rawOpChildren_cnt1 hctx hfr hc1 with ⟨_, hchEq, ha0B, ha0S⟩
      c0_hfast_nobound; refine ⟨nr.a0, hlA0, ?_⟩
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
      refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha0B, ha0S, hm, ?_⟩
      c0_hfast_nobound; all_goals try exact herr0
      exact hQ' 1#64 (Or.inr rfl) fun _ =>
        Or.inr (Or.inl ⟨hIsp, nr.a0.toNat, hchEq, hdB, by assumption⟩)
    · -- `0x0022 | 0x0024` (`INT_ADD | INT_MUL`)
      refine wp_join_same (ts := [])
        (fun () => op = 0x0022#32 ∨ op = 0x0024#32)
        (fun _ () hAM => ?_) (fun _j3 hJ3 => ?_)
      · c0_hfast_nobound; all_goals try exact herr0
        have hc2 : 2 ≤ rawOpCnt nr := hcnt ▸ Nat.le_of_not_lt (by assumption)
        have hdI : declSp = 0x0000000100000000#64 := by assumption
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
        refine ⟨in0, cert, R, hctx, hfr, hm, fun r hr01 hr1 => ?_⟩
        c0_hfast_nobound
        apply hQ' r hr01; intro h1
        have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
            rawNodeSpack in0 cert c = 0x0000000100000000#64 := by
          have h' := hr1 h1; cases (isCertW != 0#32) <;> exact h'
        exact Or.inr (Or.inr (Or.inl
          ⟨hAM, by rw [rawOpChildren_length]; exact hc2, hdI, hall⟩))
      · c0_hfast_nogrp_nobound
        · exact hJ3 () (Or.inl (by assumption))
        · exact hJ3 () (Or.inr (by assumption))
        · -- `[0x0023..0x0028]` and `[0x0029..0x002C]`
          refine wp_join_same (ts := []) (fun () => True)
            (fun _ () _ => ?_) (fun _j4 hJ4 => ?_)
          · c0_hfast_nobound; all_goals try exact herr0
            have hCmp : 0x0029 ≤ op.toNat ∧ op.toNat ≤ 0x002C :=
              ⟨by assumption, by assumption⟩
            have hc2 : rawOpCnt nr = 2 := cnt_eq_of_eq hcnt (by assumption : cnt = 2#32)
            have hdB : declSp = 0#64 := by assumption
            rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hchEq, ha0B, ha0S, ha1B, ha1S⟩
            refine ⟨nr.a0, hlA0, ?_⟩
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
            refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha0B, ha0S, hm, ?_⟩
            c0_hfast_nobound; all_goals try exact herr0
            have hsp0 : rawNodeSpack in0 cert nr.a0.toNat =
                0x0000000100000000#64 := by assumption
            refine ⟨nr.a1, hlA1, ?_⟩
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
            refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha1B, ha1S, hm, ?_⟩
            c0_hfast_nobound; all_goals try exact herr0
            exact hQ' 1#64 (Or.inr rfl) fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hCmp.1, hCmp.2, nr.a0.toNat, nr.a1.toNat, hchEq, hdB, hsp0, by assumption⟩)))
          · c0_hfast_nogrp_nobound; all_goals try exact herr0
            · have hBinI : 0x0023 ≤ op.toNat ∧ op.toNat ≤ 0x0028 :=
                ⟨by assumption, by assumption⟩
              have hc2 : rawOpCnt nr = 2 := cnt_eq_of_eq hcnt (by assumption : cnt = 2#32)
              have hdI : declSp = 0x0000000100000000#64 := by assumption
              rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hchEq, ha0B, ha0S, ha1B, ha1S⟩
              c0_hfast_nobound; refine ⟨nr.a0, hlA0, ?_⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
              refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha0B, ha0S, hm, ?_⟩
              c0_hfast_nobound; all_goals try exact herr0
              have hsp0 : rawNodeSpack in0 cert nr.a0.toNat =
                  0x0000000100000000#64 := by assumption
              refine ⟨nr.a1, hlA1, ?_⟩
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
              refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha1B, ha1S, hm, ?_⟩
              c0_hfast_nobound; all_goals try exact herr0
              exact hQ' 1#64 (Or.inr rfl) fun _ =>
                Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hBinI.1, hBinI.2, nr.a0.toNat, nr.a1.toNat, hchEq, hdI, hsp0, by assumption⟩)))
            · exact hJ4 () trivial
            · exact hJ4 () trivial

/-! ## 4. `cpc_check_op_bv_simple_wp` -/

public theorem cpc_check_op_bv_simple_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hChildAt : Γ.Has "cpc_op_child_at" cpcOpChildAtSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAllSp : Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec)
    (hSumBv : Γ.Has "cpc_sum_bv_children" cpcSumBvChildrenSpec) :
    ∀ xs m Q X, cpcCheckOpBvSimpleSpec xs m Q X →
      Func.wp Γ cpc_check_op_bv_simple_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, op, declSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlpB := rawLocalPoolLit_bounds_proj hctx.1
  dsimp only at hlpB
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpBvSimpleOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by
    cases (isCertW != 0#32) <;> exact hQ
  have ⟨hlA0, hlA1, hlOpAr⟩ := loadVal_rawNodeRec hctx.1 hctx.2.1 hm
  dsimp only [Func.wp, cpc_check_op_bv_simple_body]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hctx.2.1, hm, ?_⟩
  c0_hfast_nogrp_nobound
  refine ⟨nr.op_ar, hlOpAr, ?_⟩
  c0_hfast_nogrp_nobound
  refine wp_join_same (ts := [i32])
    (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
    (fun _jC (cnt, ()) hcnt => ?_)
    (fun _jC hJC => by
      c0_hfast_nobound
      · refine ⟨nr.a1, hlA1, ?_⟩; c0_hfast_nobound
        exact hJC _ (rawOpCnt_of_shiftr16_eq3 (by assumption))
      · exact hJC _ (rawOpCnt_of_shiftr16_ne3 (by assumption)))
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, fun hne => bne_iff_ne.mpr hne, hm, ?_⟩
  fsteps_straight
  fguard_ok herr0 => hcntNe0
  have hcntPos : 1 ≤ rawOpCnt nr :=
    hcnt ▸ Nat.pos_of_ne_zero fun h => hcntNe0 (BitVec.eq_of_toNat_eq h)
  rcases rawOpFramed_child_k hctx hfr (k := 0) hcntPos with
    ⟨har1, har3, h3Imp0, _, hc0B, hc0S⟩
  rcases rawOpChildren_pos_cons t.1 (t.2.1 / 4) nr hcntPos with ⟨rest, hcons, hrestLen⟩
  let c0 := (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0).toNat
  refine ⟨nr.a0, hlA0, ?_⟩; c0_hfast_nogrp_nobound; refine ⟨nr.a1, hlA1, ?_⟩
  obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hm
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
  refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
    t.1, t.2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1, har1, har3, h3Imp0, hmBuf, ?_⟩
  clear hmBuf Rbuf; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
  refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, hc0B, hc0S, hm, ?_⟩
  dsimp only; fguard_ok herr0 => hbv0
  refine wp_join_same (ts := [])
    (fun () => op = 0x0040#32 ∨ op = 0x0041#32)
    (fun _ () hG1 => ?_) (fun _j1 hJ1 => ?_)
  · c0_hfast_nobound; all_goals try exact herr0
    have hc1 : rawOpCnt nr = 1 := cnt_eq_of_eq hcnt (by assumption : cnt = 1#32)
    have hrNil : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hrestLen, hc1])
    exact hQ' 1#64 (Or.inr rfl) fun _ =>
      ⟨c0, rest, hcons, hbv0, Or.inl ⟨hG1, hrNil, by first | assumption | (symm; assumption)⟩⟩
  · c0_hfast_nogrp_nobound
    · exact hJ1 () (Or.inl (by assumption))
    · exact hJ1 () (Or.inr (by assumption))
    · -- Group 2 (`0x0042`):
      have hG2 : op = 0x0042#32 := by assumption
      c0_hfast_nobound; all_goals try exact herr0
      have hc1 : rawOpCnt nr = 1 := cnt_eq_of_eq hcnt (by assumption : cnt = 1#32)
      have hrNil : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hrestLen, hc1])
      exact hQ' 1#64 (Or.inr rfl) fun _ =>
        ⟨c0, rest, hcons, hbv0, Or.inr (Or.inl ⟨hG2, hrNil, by assumption⟩)⟩
    · -- Group 3 (`0x006C | 0x006D | 0x006E`):
      refine wp_join_same (ts := [])
        (fun () => op = 0x006C#32 ∨ op = 0x006D#32 ∨ op = 0x006E#32)
        (fun _ () hG3 => ?_) (fun _j3 hJ3 => ?_)
      · c0_hfast_nobound; all_goals try exact herr0
        have hc1 : rawOpCnt nr = 1 := cnt_eq_of_eq hcnt (by assumption : cnt = 1#32)
        have hrNil : rest = [] := List.eq_nil_of_length_eq_zero (by rw [hrestLen, hc1])
        exact hQ' 1#64 (Or.inr rfl) fun _ =>
          ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inl ⟨hG3, hrNil, by assumption⟩))⟩
      · c0_hfast_nogrp_nobound
        · exact hJ3 () (Or.inl (by assumption))
        · exact hJ3 () (Or.inr (Or.inl (by assumption)))
        · exact hJ3 () (Or.inr (Or.inr (by assumption)))
        · -- Group 4 (`0x0043 | 0x0044 | 0x0045 | 0x0049 | 0x004B`):
          refine wp_join_same (ts := [])
            (fun () => op = 0x0043#32 ∨ op = 0x0044#32 ∨ op = 0x0045#32 ∨
              op = 0x0049#32 ∨ op = 0x004B#32)
            (fun _ () hG4 => ?_) (fun _j4 hJ4 => ?_)
          · c0_hfast_nobound; all_goals try exact herr0
            have hc2 : 2 ≤ rawOpCnt nr := hcnt ▸ Nat.le_of_not_lt (by assumption)
            have hrNe : rest ≠ [] := fun h =>
              Nat.ne_of_gt (Nat.sub_pos_of_lt hc2) (hrestLen ▸ congrArg List.length h)
            have hdEq : declSp = rawNodeSpack in0 cert c0 :=
              by first | assumption | (symm; assumption)
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
            refine ⟨in0, cert, R, hctx, hfr, hm, fun r hr01 hr1 => ?_⟩
            c0_hfast_nobound
            apply hQ' r hr01; intro h1
            have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                rawNodeSpack in0 cert c = rawNodeSpack in0 cert c0 := by
              have h' := hr1 h1; cases (isCertW != 0#32) <;> exact h'
            exact ⟨c0, rest, hcons, hbv0,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨hG4, hrNe, hdEq, hall⟩)))⟩
          · c0_hfast_nogrp_nobound
            · exact hJ4 () (Or.inl (by assumption))
            · exact hJ4 () (Or.inr (Or.inl (by assumption)))
            · exact hJ4 () (Or.inr (Or.inr (Or.inl (by assumption))))
            · exact hJ4 () (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))
            · exact hJ4 () (Or.inr (Or.inr (Or.inr (Or.inr (by assumption)))))
            · -- Group 5 (`[0x46..0x48] | 0x4A | [0x4C..0x53]`):
              refine wp_join_same (ts := [])
                (fun () => (0x0046 ≤ op.toNat ∧ op.toNat ≤ 0x0048) ∨
                  op = 0x004A#32 ∨ (0x004C ≤ op.toNat ∧ op.toNat ≤ 0x0053))
                (fun _ () hG5 => ?_) (fun _j5 hJ5 => ?_)
              · c0_hfast_nobound; all_goals try exact herr0
                have hc2 : rawOpCnt nr = 2 := cnt_eq_of_eq hcnt (by assumption : cnt = 2#32)
                have hdEq : declSp = rawNodeSpack in0 cert c0 :=
                  by first | assumption | (symm; assumption)
                rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hch2, _, _, ha1B, ha1S⟩
                have hrest1 : rest = [nr.a1.toNat] := by
                  rw [hch2] at hcons; exact (List.cons.inj hcons).2.symm
                refine ⟨nr.a1, hlA1, ?_⟩
                apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha1B, ha1S, hm, ?_⟩
                c0_hfast_nobound; all_goals try exact herr0
                exact hQ' 1#64 (Or.inr rfl) fun _ =>
                  ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl ⟨hG5, nr.a1.toNat, hrest1, hdEq,
                      by first | assumption | (symm; assumption)⟩))))⟩
              · -- Tail: G5 + G6 (`0x54`) + G7 (`0x55`) + G8 (`[0x5C..0x6A]`)
                dsimp only
                refine wp_join_same (ts := []) (fun () => True)
                  (fun _ () _ => ?_)
                  (fun _j5a hJ5a => by
                    c0_hfast_nogrp_nobound
                    · exact hJ5 () (Or.inl ⟨by assumption, by assumption⟩)
                    · exact hJ5a () trivial
                    · exact hJ5a () trivial)
                c0_hfast_nogrp_nobound
                · exact hJ5 () (Or.inr (Or.inl (by assumption)))
                · refine wp_join_same (ts := []) (fun () => True)
                    (fun _ () _ => ?_)
                    (fun _j5b hJ5b => by
                      c0_hfast_nogrp_nobound
                      · exact hJ5 () (Or.inr (Or.inr ⟨by assumption, by assumption⟩))
                      · exact hJ5b () trivial
                      · exact hJ5b () trivial)
                  c0_hfast_nobound; all_goals try exact herr0
                  · -- Group 6 (`0x0054`):
                    have hG6 : op = 0x0054#32 := by assumption
                    have hc2 : rawOpCnt nr = 2 := cnt_eq_of_eq hcnt (by assumption : cnt = 2#32)
                    have hdEq : declSp = (3#64 <<< 32) ||| BitVec.ofNat 64 1 := by assumption
                    rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hch2, _, _, ha1B, ha1S⟩
                    have hrest1 : rest = [nr.a1.toNat] := by
                      rw [hch2] at hcons; exact (List.cons.inj hcons).2.symm
                    refine ⟨nr.a1, hlA1, ?_⟩
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                    refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha1B, ha1S, hm, ?_⟩
                    c0_hfast_nobound; all_goals try exact herr0
                    exact hQ' 1#64 (Or.inr rfl) fun _ =>
                      ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl ⟨hG6, nr.a1.toNat, hrest1, hdEq,
                          by first | assumption | (symm; assumption)⟩)))))⟩
                  · -- Group 7 (`0x0055`):
                    have hG7 : op = 0x0055#32 := by assumption
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSumBv
                    refine ⟨in0, cert, R, hctx, hfr, hm, fun tw htw => ?_⟩
                    c0_hfast_nobound; all_goals try exact herr0
                    have htwNe : tw ≠ 0#64 := by assumption
                    have htwProps :
                        2 ≤ (rawOpChildren t.1 (t.2.1 / 4) nr).length ∧
                        (∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                          (rawNodeSpack in0 cert c >>> 32) = 3#64) ∧
                        tw.toNat =
                          ((rawOpChildren t.1 (t.2.1 / 4) nr).map fun c =>
                            (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat).sum ∧
                        1 ≤ tw.toNat ∧ tw.toNat < maxBvWidth := by
                      have hp := htw htwNe; cases (isCertW != 0#32) <;> exact hp
                    rcases htwProps with ⟨hlen2, hbvAll, htwSum, htw1, htwMax⟩
                    have hrNe : rest ≠ [] := fun h => by
                      rw [hcons, h, List.length_singleton] at hlen2
                      exact absurd hlen2 (by decide)
                    have htwOfNat : BitVec.ofNat 64 tw.toNat = tw := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tw.isLt]
                    have hdEq : declSp = (3#64 <<< 32) |||
                        BitVec.ofNat 64
                          ((rawOpChildren t.1 (t.2.1 / 4) nr).map fun c =>
                            (BitVec.setWidth 32 (rawNodeSpack in0 cert c)).toNat).sum := by
                      rw [← htwSum, htwOfNat]
                      first | assumption | (symm; assumption)
                    exact hQ' 1#64 (Or.inr rfl) fun _ =>
                      ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inl ⟨hG7, hrNe, hbvAll,
                          by rw [← htwSum]; exact htw1,
                          by rw [← htwSum]; exact htwMax, hdEq⟩))))))⟩
                  · -- Group 8 (`0x005C .. 0x006A`):
                    have hG8 : 0x005C ≤ op.toNat ∧ op.toNat ≤ 0x006A :=
                      ⟨by assumption, by assumption⟩
                    have hc2 : rawOpCnt nr = 2 := cnt_eq_of_eq hcnt (by assumption : cnt = 2#32)
                    have hdB : declSp = 0#64 := by assumption
                    rcases rawOpChildren_cnt2 hctx hfr hc2 with ⟨_, hch2, _, _, ha1B, ha1S⟩
                    have hrest1 : rest = [nr.a1.toNat] := by
                      rw [hch2] at hcons; exact (List.cons.inj hcons).2.symm
                    refine ⟨nr.a1, hlA1, ?_⟩
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                    refine ⟨isCertW != 0#32, in0, cert, R, hctx.1, ha1B, ha1S, hm, ?_⟩
                    c0_hfast_nobound; all_goals try exact herr0
                    exact hQ' 1#64 (Or.inr rfl) fun _ =>
                      ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr ⟨hG8.1, hG8.2, nr.a1.toNat, hrest1, hdB,
                          by first | assumption | (symm; assumption)⟩))))))⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
