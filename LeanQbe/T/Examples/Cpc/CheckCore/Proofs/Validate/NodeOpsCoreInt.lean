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
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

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
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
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
  · rw [har] at h1; simp at h1
  · have hb := Nat.lt_trans ha0Lt hctx.2.1
    have hs := (hctx.2.2.2 _ ha0Lt).1
    refine ⟨har, ?_, hb, hs⟩
    unfold rawOpChildren; dsimp only
    simp [har, rawOpChildAt]
  · rw [har] at h1; simp at h1
  · rw [har] at h1; simp only [↓reduceIte] at h1; omega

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
  · rw [har] at h2; simp at h2
  · rw [har] at h2; simp at h2
  · have hb0 := Nat.lt_trans ha0Lt hctx.2.1; have hs0 := (hctx.2.2.2 _ ha0Lt).1
    have hb1 := Nat.lt_trans ha1Lt hctx.2.1; have hs1 := (hctx.2.2.2 _ ha1Lt).1
    refine ⟨har, ?_, hb0, hs0, hb1, hs1⟩
    unfold rawOpChildren; dsimp only
    have hr2 : List.range 2 = [0, 1] := rfl
    simp [har, hr2, rawOpChildAt]
  · rw [har] at h2; simp only [↓reduceIte] at h2; omega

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
    · unfold rawOpCnt at hk; rw [h0] at hk; simp at hk
    · have : ((rawNodeRec in0 cert selfId).op_ar >>> 16).toNat ≠ 0 := fun h =>
        h0 (BitVec.eq_of_toNat_eq h)
      omega
  have h3Imp : ((rawNodeRec in0 cert selfId).op_ar >>> 16) = 3#32 →
      k < (rawNodeRec in0 cert selfId).a1.toNat ∧
      4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4 +
        (rawNodeRec in0 cert selfId).a0.toNat +
        (rawNodeRec in0 cert selfId).a1.toNat) ≤
        (rawLocalPoolLit isCert in0 cert).1.length := by
    intro h3
    have hkA1 : k < (rawNodeRec in0 cert selfId).a1.toNat := by
      unfold rawOpCnt at hk; simpa [h3] using hk
    rcases hfr.2.2 with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, _, ha01, _⟩
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · rw [h3] at hc; exact absurd hc (by decide)
    · have := hlpB.2.2.2.1
      have ha01' : (rawNodeRec in0 cert selfId).a0.toNat +
          (rawNodeRec in0 cert selfId).a1.toNat ≤ (rawLocalPoolLit isCert in0 cert).2.2.1 := by
        cases isCert <;> exact ha01
      exact ⟨hkA1, by omega⟩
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
  obtain ⟨m, hm⟩ : ∃ m, rawOpCnt nr = m + 1 := ⟨rawOpCnt nr - 1, by omega⟩
  rw [hm, List.range_succ_eq_map]
  refine ⟨((List.range m).map (· + 1)).map fun j =>
    (rawOpChildAt poolBs poolWordOff (nr.op_ar >>> 16) nr.a0 nr.a1 j).toNat, rfl, ?_⟩
  simp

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
    nr.a1.toNat = rawOpCnt nr := by
  have h3 : (nr.op_ar >>> 16) = 3#32 := h
  unfold rawOpCnt
  simp [h3]

public theorem rawOpCnt_of_shiftr16_ne3 {nr : CpcNodeRec}
    (h : ¬ nr.op_ar >>> (16 : Val i32) = (3 : Val i32)) :
    (nr.op_ar >>> (16 : Val i32)).toNat = rawOpCnt nr := by
  have hne : (nr.op_ar >>> 16) ≠ 3#32 := h
  unfold rawOpCnt
  simp [hne]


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
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hlpB := rawLocalPoolLit_bounds_proj hdag
  dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpCoreOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by
    cases (isCertW != 0#32) <;> exact hQ
  clear hQ
  have hctxB : CtxBox _ := hctx; have hfrB : CtxBox _ := hfr
  have hlpBB : CtxBox _ := hlpB; have herrB : CtxBox _ := herr0
  have hQB : CtxBox _ := hQ'; clear hctx hfr hdag hselfLt hlpB herr0 hQ'
  unfold Func.wp cpc_check_op_core_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hctxB.elim.2.1, hhm.elim, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i32])
            (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
            (fun _jC (cnt, ()) hcnt => ?_)
            (fun _jC _hJC => ?_)
          · clear hmNode Rnode
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
            refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, fun hne => bne_iff_ne.mpr hne,
              hhm.elim, ?_⟩
            by_cases hTF : op = 0x0002#32 ∨ op = 0x0003#32
            · rcases hTF with rfl | rfl <;> (
                c0_hfast
                all_goals try exact herrB.elim
                all_goals try (exfalso; first | contradiction | bv_omega)
                all_goals (
                  have hc0 : rawOpCnt nr = 0 := by rw [← hcnt]; bv_omega
                  exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                    Or.inl ⟨by simp, rawOpChildren_cnt0 hc0, by bv_omega⟩))
            · simp only [not_or] at hTF
              by_cases hNot : op = 0x0008#32
              · subst hNot
                c0_hfast
                all_goals try exact herrB.elim
                all_goals try (exfalso; first | contradiction | bv_omega)
                have hc1 : rawOpCnt nr = 1 := by rw [← hcnt]; bv_omega
                have hdB : declSp = 0#64 := by bv_omega
                rcases rawOpChildren_cnt1 hctxB.elim hfrB.elim hc1 with ⟨_, hchEq, ha0B, ha0S⟩
                obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hmN Rn
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                    refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha0B, ha0S, hhm.elim, ?_⟩
                    c0_hfast_nobound
                    all_goals try exact herrB.elim
                    exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                      Or.inr (Or.inl ⟨rfl, nr.a0.toNat, hchEq, hdB, by bv_omega⟩)
              · by_cases hAOX : op = 0x0009#32 ∨ op = 0x000A#32 ∨ op = 0x000B#32
                · rcases hAOX with rfl | rfl | rfl <;> (
                    c0_hfast
                    all_goals try exact herrB.elim
                    all_goals try (exfalso; first | contradiction | bv_omega)
                    all_goals (
                      have hc2 : 2 ≤ rawOpCnt nr := by rw [← hcnt]; bv_omega
                      have hdB : declSp = 0#64 := by bv_omega
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
                      refine ⟨in0, cert, R, hctxB.elim, hfrB.elim, hhm.elim, fun r hr01 hr1 => ?_⟩
                      c0_hfast_nobound
                      apply hQB.elim r hr01; intro h1
                      have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                          rawNodeSpack in0 cert c = 0#64 := by
                        have h' := hr1 h1
                        cases (isCertW != 0#32) <;> exact h'
                      exact Or.inr (Or.inr (Or.inl
                        ⟨by simp, by rw [rawOpChildren_length]; exact hc2, hdB, hall⟩))))
                · simp only [not_or] at hAOX
                  by_cases hImp : op = 0x000C#32
                  · subst hImp
                    c0_hfast
                    all_goals try exact herrB.elim
                    all_goals try (exfalso; first | contradiction | bv_omega)
                    have hc2 : rawOpCnt nr = 2 := by rw [← hcnt]; bv_omega
                    have hdB : declSp = 0#64 := by bv_omega
                    rcases rawOpChildren_cnt2 hctxB.elim hfrB.elim hc2 with ⟨_, hchEq, ha0B, ha0S,
                      ha1B, ha1S⟩
                    obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hmN Rn
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                        refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha0B, ha0S, hhm.elim,
                          ?_⟩
                        c0_hfast_nobound
                        all_goals try exact herrB.elim
                        have hsp0 : rawNodeSpack in0 cert nr.a0.toNat = 0#64 := by bv_omega
                        obtain ⟨Rn2, hmN2⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            clear hmN2 Rn2
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                            refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha1B, ha1S,
                              hhm.elim, ?_⟩
                            c0_hfast_nobound
                            all_goals try exact herrB.elim
                            exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                              Or.inr (Or.inr (Or.inr (Or.inl
                                ⟨rfl, nr.a0.toNat, nr.a1.toNat, hchEq, hdB, hsp0,
                                  by bv_omega⟩)))
                  · by_cases hED : op = 0x000D#32 ∨ op = 0x000E#32
                    · rcases hED with rfl | rfl <;> (
                        c0_hfast
                        all_goals try exact herrB.elim
                        all_goals try (exfalso; first | contradiction | bv_omega)
                        all_goals (
                          have hc2 : 2 ≤ rawOpCnt nr := by rw [← hcnt]; bv_omega
                          have hdB : declSp = 0#64 := by bv_omega
                          rcases rawOpFramed_child_k hctxB.elim hfrB.elim (k := 0)
                              (Nat.lt_of_lt_of_le (by decide) hc2) with
                            ⟨har1, har3, h3Imp, _, hc0B, hc0S⟩
                          obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hmN Rn
                              obtain ⟨Rbuf, hmBuf⟩ := hlpBB.elim.2.2.2.2.2.2 hhm.elim
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
                              refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                                t.1, t.2.1 / 4, Rbuf, hlpBB.elim.2.2.1, hlpBB.elim.1, har1, har3,
                                  h3Imp,
                                hmBuf, ?_⟩
                              clear hmBuf Rbuf
                              try c0_hfast_nobound
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                              refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hc0B, hc0S,
                                hhm.elim, ?_⟩
                              try c0_hfast_nobound
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
                              refine ⟨in0, cert, R, hctxB.elim, hfrB.elim, hhm.elim,
                                fun r hr01 hr1 => ?_⟩
                              c0_hfast_nobound
                              apply hQB.elim r hr01; intro h1
                              have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                                  rawNodeSpack in0 cert c =
                                    rawNodeSpack in0 cert
                                      (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16)
                                        nr.a0 nr.a1 0).toNat := by
                                have h' := hr1 h1
                                cases (isCertW != 0#32) <;> exact h'
                              rcases rawOpChildren_pos_cons t.1 (t.2.1 / 4) nr
                                  (Nat.le_trans (by decide) hc2) with
                                ⟨rest, hcons, _⟩
                              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                ⟨by simp, by rw [rawOpChildren_length]; exact hc2, hdB,
                                  _, rest, hcons, hall⟩))))))
                    · simp only [not_or] at hED
                      by_cases hIte : op = 0x000F#32
                      · subst hIte
                        c0_hfast
                        all_goals try exact herrB.elim
                        all_goals try (exfalso; first | contradiction | bv_omega)
                        have hc3 : rawOpCnt nr = 3 := by rw [← hcnt]; bv_omega
                        rcases rawOpFramed_child_k hctxB.elim hfrB.elim (k := 0) (by
                            rw [hc3]; decide) with
                          ⟨har1, har3, h3Imp0, _, hc0B, hc0S⟩
                        rcases rawOpFramed_child_k hctxB.elim hfrB.elim (k := 1) (by
                            rw [hc3]; decide) with
                          ⟨_, _, h3Imp1, _, hc1B, hc1S⟩
                        rcases rawOpFramed_child_k hctxB.elim hfrB.elim (k := 2) (by
                            rw [hc3]; decide) with
                          ⟨_, _, h3Imp2, _, hc2B, hc2S⟩
                        obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            clear hmN Rn
                            obtain ⟨Rbuf, hmBuf⟩ := hlpBB.elim.2.2.2.2.2.2 hhm.elim
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
                            refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                              t.1, t.2.1 / 4, Rbuf, hlpBB.elim.2.2.1, hlpBB.elim.1, har1, har3,
                                h3Imp0,
                              hmBuf, ?_⟩
                            clear hmBuf Rbuf
                            obtain ⟨Rn,
                              hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                clear hmN Rn
                                obtain ⟨Rbuf, hmBuf⟩ := hlpBB.elim.2.2.2.2.2.2 hhm.elim
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
                                refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                                  t.1, t.2.1 / 4, Rbuf, hlpBB.elim.2.2.1, hlpBB.elim.1, har1,
                                    har3, h3Imp1,
                                  hmBuf, ?_⟩
                                clear hmBuf Rbuf
                                obtain ⟨Rn,
                                  hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    clear hmN Rn
                                    obtain ⟨Rbuf, hmBuf⟩ := hlpBB.elim.2.2.2.2.2.2 hhm.elim
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                    apply hChildAt
                                    refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                                      t.1, t.2.1 / 4, Rbuf, hlpBB.elim.2.2.1, hlpBB.elim.1, har1,
                                        har3,
                                      h3Imp2, hmBuf, ?_⟩
                                    clear hmBuf Rbuf
                                    try c0_hfast_nobound
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                                    refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hc1B, hc1S,
                                      hhm.elim, ?_⟩
                                    try c0_hfast_nobound
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                                    refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hc0B, hc0S,
                                      hhm.elim, ?_⟩
                                    c0_hfast_nobound
                                    all_goals try exact herrB.elim
                                    have hsp0 :
                                        rawNodeSpack in0 cert
                                          (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16)
                                            nr.a0 nr.a1 0).toNat = 0#64 := by bv_omega
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                                    refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hc2B, hc2S,
                                      hhm.elim, ?_⟩
                                    c0_hfast_nobound
                                    all_goals try exact herrB.elim
                                    exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                                      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                                        ⟨rfl, _, _, _, rawOpChildren_cnt3 t.1 (t.2.1 / 4) nr hc3,
                                          hsp0, by first | assumption | (symm; assumption),
                                            by first | assumption | (symm; assumption)⟩)))))
                      · by_cases hPur : op = 0x0090#32
                        · subst hPur
                          c0_hfast
                          all_goals try exact herrB.elim
                          all_goals try (exfalso; first | contradiction | bv_omega)
                          have hc1 : rawOpCnt nr = 1 := by rw [← hcnt]; bv_omega
                          rcases rawOpChildren_cnt1 hctxB.elim hfrB.elim hc1 with ⟨_, hchEq, ha0B,
                            ha0S⟩
                          obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hmN Rn
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                              refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha0B, ha0S,
                                hhm.elim, ?_⟩
                              c0_hfast_nobound
                              all_goals try exact herrB.elim
                              exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                  ⟨rfl, nr.a0.toNat, hchEq,
                                    by first | assumption | (symm; assumption)⟩)))))
                        · c0_hfast
                          all_goals try exact herrB.elim
                          all_goals try (exfalso; first | contradiction | bv_omega)
          · sym =>
              fsteps
              · tactic => exact rawOpCnt_of_shiftr16_eq3 (by assumption)
              · tactic => exact rawOpCnt_of_shiftr16_ne3 (by assumption)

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
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpIntOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by
    cases (isCertW != 0#32) <;> exact hQ
  clear hQ
  have hctxB : CtxBox _ := hctx; have hfrB : CtxBox _ := hfr
  have herrB : CtxBox _ := herr0; have hQB : CtxBox _ := hQ'
  clear hctx hfr hdag hselfLt herr0 hQ'
  unfold Func.wp cpc_check_op_int_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hctxB.elim.2.1, hhm.elim, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i32])
            (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
            (fun _jC (cnt, ()) hcnt => ?_)
            (fun _jC _hJC => ?_)
          · clear hmNode Rnode
            by_cases hU1 : op = 0x0020#32 ∨ op = 0x0021#32 ∨ op = 0x002D#32 ∨ op = 0x002E#32 ∨
                op = 0x0091#32 ∨ op = 0x0092#32
            · rcases hU1 with rfl | rfl | rfl | rfl | rfl | rfl <;> (
                c0_hfast
                all_goals try exact herrB.elim
                all_goals try (exfalso; first | contradiction | bv_omega)
                all_goals (
                  have hc1 : rawOpCnt nr = 1 := by rw [← hcnt]; bv_omega
                  have hdI : declSp = 0x0000000100000000#64 := by bv_omega
                  rcases rawOpChildren_cnt1 hctxB.elim hfrB.elim hc1 with ⟨_, hchEq, ha0B, ha0S⟩
                  obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      clear hmN Rn
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                      refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha0B, ha0S, hhm.elim, ?_⟩
                      c0_hfast_nobound
                      all_goals try exact herrB.elim
                      exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                        Or.inl ⟨by simp, nr.a0.toNat, hchEq, hdI, by bv_omega⟩))
            · simp only [not_or] at hU1
              by_cases hIsp : op = 0x002F#32
              · subst hIsp
                c0_hfast
                all_goals try exact herrB.elim
                all_goals try (exfalso; first | contradiction | bv_omega)
                have hc1 : rawOpCnt nr = 1 := by rw [← hcnt]; bv_omega
                have hdB : declSp = 0#64 := by bv_omega
                rcases rawOpChildren_cnt1 hctxB.elim hfrB.elim hc1 with ⟨_, hchEq, ha0B, ha0S⟩
                obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    clear hmN Rn
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                    refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha0B, ha0S, hhm.elim, ?_⟩
                    c0_hfast_nobound
                    all_goals try exact herrB.elim
                    exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                      Or.inr (Or.inl ⟨rfl, nr.a0.toNat, hchEq, hdB, by bv_omega⟩)
              · by_cases hAM : op = 0x0022#32 ∨ op = 0x0024#32
                · rcases hAM with rfl | rfl <;> (
                    c0_hfast
                    all_goals try exact herrB.elim
                    all_goals try (exfalso; first | contradiction | bv_omega)
                    all_goals (
                      have hc2 : 2 ≤ rawOpCnt nr := by rw [← hcnt]; bv_omega
                      have hdI : declSp = 0x0000000100000000#64 := by bv_omega
                      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
                      refine ⟨in0, cert, R, hctxB.elim, hfrB.elim, hhm.elim, fun r hr01 hr1 => ?_⟩
                      c0_hfast_nobound
                      apply hQB.elim r hr01; intro h1
                      have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                          rawNodeSpack in0 cert c = 0x0000000100000000#64 := by
                        have h' := hr1 h1
                        cases (isCertW != 0#32) <;> exact h'
                      exact Or.inr (Or.inr (Or.inl
                        ⟨by simp, by rw [rawOpChildren_length]; exact hc2, hdI, hall⟩))))
                · simp only [not_or] at hAM
                  by_cases hBinI : 0x0023 ≤ op.toNat ∧ op.toNat ≤ 0x0028
                  · c0_hfast
                    all_goals try exact herrB.elim
                    all_goals try (exfalso; first | contradiction | bv_omega)
                    have hc2 : rawOpCnt nr = 2 := by rw [← hcnt]; bv_omega
                    have hdI : declSp = 0x0000000100000000#64 := by bv_omega
                    rcases rawOpChildren_cnt2 hctxB.elim hfrB.elim hc2 with ⟨_, hchEq, ha0B, ha0S,
                      ha1B, ha1S⟩
                    obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        clear hmN Rn
                        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                        refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha0B, ha0S, hhm.elim,
                          ?_⟩
                        c0_hfast_nobound
                        all_goals try exact herrB.elim
                        have hsp0 : rawNodeSpack in0 cert nr.a0.toNat =
                            0x0000000100000000#64 := by bv_omega
                        obtain ⟨Rn2, hmN2⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            clear hmN2 Rn2
                            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                            refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha1B, ha1S,
                              hhm.elim, ?_⟩
                            c0_hfast_nobound
                            all_goals try exact herrB.elim
                            exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                              Or.inr (Or.inr (Or.inr (Or.inl
                                ⟨hBinI.1, hBinI.2, nr.a0.toNat, nr.a1.toNat, hchEq, hdI,
                                  hsp0, by bv_omega⟩)))
                  · by_cases hCmp : 0x0029 ≤ op.toNat ∧ op.toNat ≤ 0x002C
                    · c0_hfast
                      all_goals try exact herrB.elim
                      all_goals try (exfalso; first | contradiction | bv_omega)
                      have hc2 : rawOpCnt nr = 2 := by rw [← hcnt]; bv_omega
                      have hdB : declSp = 0#64 := by bv_omega
                      rcases rawOpChildren_cnt2 hctxB.elim hfrB.elim hc2 with ⟨_, hchEq, ha0B,
                        ha0S, ha1B, ha1S⟩
                      obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hmN Rn
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                          refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha0B, ha0S,
                            hhm.elim, ?_⟩
                          c0_hfast_nobound
                          all_goals try exact herrB.elim
                          have hsp0 : rawNodeSpack in0 cert nr.a0.toNat =
                              0x0000000100000000#64 := by bv_omega
                          obtain ⟨Rn2,
                            hmN2⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              clear hmN2 Rn2
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                              refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha1B, ha1S,
                                hhm.elim, ?_⟩
                              c0_hfast_nobound
                              all_goals try exact herrB.elim
                              exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                                Or.inr (Or.inr (Or.inr (Or.inr
                                  ⟨hCmp.1, hCmp.2, nr.a0.toNat, nr.a1.toNat, hchEq, hdB,
                                    hsp0, by bv_omega⟩)))
                    · c0_hfast
                      all_goals try exact herrB.elim
                      all_goals try (exfalso; first | contradiction | bv_omega)
          · sym =>
              fsteps
              · tactic => exact rawOpCnt_of_shiftr16_eq3 (by assumption)
              · tactic => exact rawOpCnt_of_shiftr16_ne3 (by assumption)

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
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hlpB := rawLocalPoolLit_bounds_proj hdag
  dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpBvSimpleOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by
    cases (isCertW != 0#32) <;> exact hQ
  clear hQ
  have hctxB : CtxBox _ := hctx; have hfrB : CtxBox _ := hfr
  have hlpBB : CtxBox _ := hlpB; have herrB : CtxBox _ := herr0
  have hQB : CtxBox _ := hQ'; clear hctx hfr hdag hselfLt hlpB herr0 hQ'
  unfold Func.wp cpc_check_op_bv_simple_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hctxB.elim.2.1, hhm.elim, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_same (ts := [i32])
            (fun (cnt, ()) => cnt.toNat = rawOpCnt nr)
            (fun _jC (cnt, ()) hcnt => ?_)
            (fun _jC _hJC => ?_)
          · clear hmNode Rnode
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
            refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, fun hne => bne_iff_ne.mpr hne,
              hhm.elim, ?_⟩
            c0_hstraight
            refine wp_jnz_split (fun _ => ?_) (fun hcntRaw => ?_)
            · c0_hstraight; exact herrB.elim
            · have hcntPos : 1 ≤ rawOpCnt nr := by
                have hne0 : (cnt : BitVec 32) ≠ 0#32 := beq_eq_false_iff_ne.mp hcntRaw
                have hneNat : cnt.toNat ≠ 0 := fun h => hne0 (BitVec.eq_of_toNat_eq h)
                dsimp only at hcnt
                omega
              clear hcntRaw
              rcases rawOpFramed_child_k hctxB.elim hfrB.elim (k := 0) hcntPos with
                ⟨har1, har3, h3Imp0, _, hc0B, hc0S⟩
              rcases rawOpChildren_pos_cons t.1 (t.2.1 / 4) nr hcntPos with ⟨rest, hcons, hrestLen⟩
              let c0 := (rawOpChildAt t.1 (t.2.1 / 4) (nr.op_ar >>> 16) nr.a0 nr.a1 0).toNat
              obtain ⟨Rn, hmN⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
              sym =>
                fsteps_nogrp
                ftactic =>
                  clear hmN Rn
                  obtain ⟨Rbuf, hmBuf⟩ := hlpBB.elim.2.2.2.2.2.2 hhm.elim
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hChildAt
                  refine ⟨if (isCertW != 0#32) then certPtr else in0Ptr,
                    t.1, t.2.1 / 4, Rbuf, hlpBB.elim.2.2.1, hlpBB.elim.1, har1, har3, h3Imp0,
                      hmBuf, ?_⟩
                  clear hmBuf Rbuf
                  try c0_hstraight
                  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeSp
                  refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, hc0B, hc0S, hhm.elim, ?_⟩
                  dsimp only
                  c0_hstraight
                  refine wp_jnz_split (fun _ => ?_) (fun hbv0Raw => ?_)
                  · c0_hstraight; exact herrB.elim
                  · have hbv0 : (rawNodeSpack in0 cert c0 >>> 32) = 3#64 := by
                      dsimp only [Arg.val] at hbv0Raw
                      exact bne_eq_false_iff_eq.mp hbv0Raw
                    clear hbv0Raw
                    refine wp_join_same (ts := [])
                      (fun () => op = 0x0040#32 ∨ op = 0x0041#32)
                      (fun _ () hG1 => ?_)
                      (fun _j1 hJ1 => ?_)
                    · c0_hfast_nobound
                      all_goals try exact herrB.elim
                      have hc1 : rawOpCnt nr = 1 := by rw [← hcnt]; bv_omega
                      have hrNil : rest = [] :=
                        List.eq_nil_of_length_eq_zero (by rw [hrestLen, hc1])
                      exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                        ⟨c0, rest, hcons, hbv0, Or.inl ⟨hG1, hrNil,
                          by first | assumption | (symm; assumption)⟩⟩
                    · c0_hfast_nogrp_nobound
                      · apply hJ1; exact Or.inl (by bv_omega)
                      · apply hJ1; exact Or.inr (by bv_omega)
                      · -- Group 2 (`0x0042`):
                        have hG2 : op = 0x0042#32 := by bv_omega
                        c0_hfast_nobound
                        all_goals try exact herrB.elim
                        have hc1 : rawOpCnt nr = 1 := by rw [← hcnt]; bv_omega
                        have hrNil : rest = [] :=
                          List.eq_nil_of_length_eq_zero (by rw [hrestLen, hc1])
                        exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                          ⟨c0, rest, hcons, hbv0, Or.inr (Or.inl ⟨hG2, hrNil, by bv_omega⟩)⟩
                      · -- Group 3 (`0x006C | 0x006D | 0x006E`):
                        refine wp_join_same (ts := [])
                          (fun () => op = 0x006C#32 ∨ op = 0x006D#32 ∨ op = 0x006E#32)
                          (fun _ () hG3 => ?_)
                          (fun _j3 hJ3 => ?_)
                        · c0_hfast_nobound
                          all_goals try exact herrB.elim
                          have hc1 : rawOpCnt nr = 1 := by rw [← hcnt]; bv_omega
                          have hrNil : rest = [] :=
                            List.eq_nil_of_length_eq_zero (by rw [hrestLen, hc1])
                          exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                            ⟨c0, rest, hcons, hbv0,
                              Or.inr (Or.inr (Or.inl ⟨hG3, hrNil, by bv_omega⟩))⟩
                        · c0_hfast_nogrp_nobound
                          · apply hJ3; exact Or.inl (by bv_omega)
                          · apply hJ3; exact Or.inr (Or.inl (by bv_omega))
                          · apply hJ3; exact Or.inr (Or.inr (by bv_omega))
                          · -- Group 4 (`0x0043 | 0x0044 | 0x0045 | 0x0049 | 0x004B`):
                            refine wp_join_same (ts := [])
                              (fun () => op = 0x0043#32 ∨ op = 0x0044#32 ∨ op = 0x0045#32 ∨
                                op = 0x0049#32 ∨ op = 0x004B#32)
                              (fun _ () hG4 => ?_)
                              (fun _j4 hJ4 => ?_)
                            · c0_hfast_nobound
                              all_goals try exact herrB.elim
                              have hc2 : 2 ≤ rawOpCnt nr := by rw [← hcnt]; bv_omega
                              have hrNe : rest ≠ [] := fun h => by
                                have := congrArg List.length h; simp [hrestLen] at this; omega
                              have hdEq : declSp = rawNodeSpack in0 cert c0 :=
                                by first | assumption | (symm; assumption)
                              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
                              refine ⟨in0, cert, R, hctxB.elim, hfrB.elim, hhm.elim,
                                fun r hr01 hr1 => ?_⟩
                              c0_hfast_nobound
                              apply hQB.elim r hr01; intro h1
                              have hall : ∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                                  rawNodeSpack in0 cert c = rawNodeSpack in0 cert c0 := by
                                have h' := hr1 h1
                                cases (isCertW != 0#32) <;> exact h'
                              exact ⟨c0, rest, hcons, hbv0,
                                Or.inr (Or.inr (Or.inr (Or.inl ⟨hG4, hrNe, hdEq, hall⟩)))⟩
                            · c0_hfast_nogrp_nobound
                              · apply hJ4; exact Or.inl (by bv_omega)
                              · apply hJ4; exact Or.inr (Or.inl (by bv_omega))
                              · apply hJ4; exact Or.inr (Or.inr (Or.inl (by bv_omega)))
                              · apply hJ4; exact Or.inr (Or.inr (Or.inr (Or.inl (by bv_omega))))
                              · apply hJ4; exact Or.inr (Or.inr (Or.inr (Or.inr (by bv_omega))))
                              · -- Group 5 (`[0x46..0x48] | 0x4A | [0x4C..0x53]`):
                                refine wp_join_same (ts := [])
                                  (fun () => (0x0046 ≤ op.toNat ∧ op.toNat ≤ 0x0048) ∨
                                    op = 0x004A#32 ∨ (0x004C ≤ op.toNat ∧ op.toNat ≤ 0x0053))
                                  (fun _ () hG5 => ?_)
                                  (fun _j5 hJ5 => ?_)
                                · c0_hfast_nobound
                                  all_goals try exact herrB.elim
                                  have hc2 : rawOpCnt nr = 2 := by rw [← hcnt]; bv_omega
                                  have hdEq : declSp = rawNodeSpack in0 cert c0 :=
                                    by first | assumption | (symm; assumption)
                                  rcases rawOpChildren_cnt2 hctxB.elim hfrB.elim hc2 with
                                    ⟨_, hch2, _, _, ha1B, ha1S⟩
                                  have hrest1 : rest = [nr.a1.toNat] := by
                                    rw [hch2] at hcons
                                    exact (List.cons.inj hcons).2.symm
                                  obtain ⟨Rn2,
                                    hmN2⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1 hhm.elim
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      clear hmN2 Rn2
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                      apply hNodeSp
                                      refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1, ha1B,
                                        ha1S,
                                        hhm.elim, ?_⟩
                                      c0_hfast_nobound
                                      all_goals try exact herrB.elim
                                      exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                                        ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                                          (Or.inl ⟨hG5, nr.a1.toNat, hrest1, hdEq,
                                            by first | assumption | (symm; assumption)⟩))))⟩
                                · -- Tail: G5 + G6 (`0x54`) + G7 (`0x55`) + G8 (`[0x5C..0x6A]`)
                                  dsimp only
                                  refine wp_join_same (ts := []) (fun () => True)
                                    (fun _ () _ => ?_)
                                    (fun _j5a hJ5a => by
                                      c0_hfast_nogrp_nobound
                                      · apply hJ5; bv_omega
                                      · exact hJ5a () trivial
                                      · exact hJ5a () trivial)
                                  c0_hfast_nogrp_nobound
                                  · apply hJ5; bv_omega
                                  · refine wp_join_same (ts := []) (fun () => True)
                                      (fun _ () _ => ?_)
                                      (fun _j5b hJ5b => by
                                        c0_hfast_nogrp_nobound
                                        · apply hJ5; bv_omega
                                        · exact hJ5b () trivial
                                        · exact hJ5b () trivial)
                                    c0_hfast_nobound
                                    all_goals try exact herrB.elim
                                    · -- Group 6 (`0x0054`):
                                      have hG6 : op = 0x0054#32 := by bv_omega
                                      have hc2 : rawOpCnt nr = 2 := by rw [← hcnt]; bv_omega
                                      have hdEq : declSp =
                                          (3#64 <<< 32) ||| BitVec.ofNat 64 1 := by bv_omega
                                      rcases rawOpChildren_cnt2 hctxB.elim hfrB.elim hc2 with
                                        ⟨_, hch2, _, _, ha1B, ha1S⟩
                                      have hrest1 : rest = [nr.a1.toNat] := by
                                        rw [hch2] at hcons
                                        exact (List.cons.inj hcons).2.symm
                                      obtain ⟨Rn2,
                                        hmN2⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1
                                        hhm.elim
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          clear hmN2 Rn2
                                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                          apply hNodeSp
                                          refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1,
                                            ha1B, ha1S,
                                            hhm.elim, ?_⟩
                                          c0_hfast_nobound
                                          all_goals try exact herrB.elim
                                          exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                                            ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                                              (Or.inr (Or.inl ⟨hG6, nr.a1.toNat, hrest1, hdEq,
                                                by first | assumption | (symm; assumption)⟩)))))⟩
                                    · -- Group 7 (`0x0055`):
                                      have hG7 : op = 0x0055#32 := by bv_omega
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                      apply hSumBv
                                      refine ⟨in0, cert, R, hctxB.elim, hfrB.elim, hhm.elim,
                                        fun tw htw => ?_⟩
                                      c0_hfast_nobound
                                      all_goals try exact herrB.elim
                                      have htwNe : tw ≠ 0#64 := by bv_omega
                                      have htwProps :
                                          2 ≤ (rawOpChildren t.1 (t.2.1 / 4) nr).length ∧
                                          (∀ c ∈ rawOpChildren t.1 (t.2.1 / 4) nr,
                                            (rawNodeSpack in0 cert c >>> 32) = 3#64) ∧
                                          tw.toNat =
                                            ((rawOpChildren t.1 (t.2.1 / 4) nr).map fun c =>
                                              (BitVec.setWidth 32
                                                (rawNodeSpack in0 cert c)).toNat).sum ∧
                                          1 ≤ tw.toNat ∧ tw.toNat < maxBvWidth := by
                                        have hp := htw htwNe
                                        cases (isCertW != 0#32) <;> exact hp
                                      rcases htwProps with ⟨hlen2, hbvAll, htwSum, htw1, htwMax⟩
                                      have hrNe : rest ≠ [] := fun h => by
                                        rw [hcons, h] at hlen2; simp at hlen2
                                      have htwOfNat : BitVec.ofNat 64 tw.toNat = tw := by
                                        apply BitVec.eq_of_toNat_eq
                                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tw.isLt]
                                      have hdEq : declSp = (3#64 <<< 32) |||
                                          BitVec.ofNat 64
                                            ((rawOpChildren t.1 (t.2.1 / 4) nr).map fun c =>
                                              (BitVec.setWidth 32
                                                (rawNodeSpack in0 cert c)).toNat).sum := by
                                        rw [← htwSum, htwOfNat]
                                        (first | assumption | (symm; assumption))
                                      exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                                        ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                                          (Or.inr (Or.inr (Or.inl ⟨hG7, hrNe, hbvAll,
                                            by rw [← htwSum]; exact htw1,
                                            by rw [← htwSum]; exact htwMax,
                                            hdEq⟩))))))⟩
                                    · -- Group 8 (`0x005C .. 0x006A`):
                                      have hG8 : 0x005C ≤ op.toNat ∧ op.toNat ≤ 0x006A := by
                                        bv_omega
                                      have hc2 : rawOpCnt nr = 2 := by rw [← hcnt]; bv_omega
                                      have hdB : declSp = 0#64 := by bv_omega
                                      rcases rawOpChildren_cnt2 hctxB.elim hfrB.elim hc2 with
                                        ⟨_, hch2, _, _, ha1B, ha1S⟩
                                      have hrest1 : rest = [nr.a1.toNat] := by
                                        rw [hch2] at hcons
                                        exact (List.cons.inj hcons).2.symm
                                      obtain ⟨Rn2,
                                        hmN2⟩ := focus_rawNodeRec hctxB.elim.1 hctxB.elim.2.1
                                        hhm.elim
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          clear hmN2 Rn2
                                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                          apply hNodeSp
                                          refine ⟨isCertW != 0#32, in0, cert, R, hctxB.elim.1,
                                            ha1B, ha1S,
                                            hhm.elim, ?_⟩
                                          c0_hfast_nobound
                                          all_goals try exact herrB.elim
                                          exact hQB.elim 1#64 (Or.inr rfl) fun _ =>
                                            ⟨c0, rest, hcons, hbv0, Or.inr (Or.inr (Or.inr (Or.inr
                                              (Or.inr (Or.inr (Or.inr ⟨hG8.1, hG8.2, nr.a1.toNat,
                                                hrest1, hdB,
                                                  by first | assumption | (symm; assumption)⟩))))))⟩
          · sym =>
              fsteps
              · tactic => exact rawOpCnt_of_shiftr16_eq3 (by assumption)
              · tactic => exact rawOpCnt_of_shiftr16_ne3 (by assumption)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
