/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.LratParse
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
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
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega
/-!
# Shared LRAT (`StepOp.subLrat` `0x0083`) Sub-Checker WP Proofs (`Cpc.CheckCore.Proofs.Sub.Lrat`)
Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for all 7 LRAT C0 functions in `Cpc.CheckCore.Src.SubBvpLrat`:
Re-exports `Sub.LratParse`; verifies `cpc_lrat_formula_entails_cl_wp` & `cpc_check_sub_lrat_wp`.
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
local macro "c0fg" : tactic => `(tactic| c0_hfast_nogrp_nobound)
local macro "jzr_ " r:term:max : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0fg; exact $r) fun _ => ?_)
local macro "jzr " r:term:max "," h:ident : tactic =>
  `(tactic| refine wp_jnz_split' (fun _ => by c0fg; exact $r) fun $h => ?_)
/-! ## 5. `cpc_lrat_formula_entails_cl_wp` -/
private theorem u16_eq_of_bv32_ofNat {u want : UInt16} {v : BitVec 32} (h : BitVec.ofNat 32 u.toNat
    = v) (hw : v.toNat = want.toNat) : u = want := by
  have hu : u.toNat < 2 ^ 32 := Nat.lt_trans u.toNat_lt (by decide)
  have hn := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, hw] at hn
  exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
private theorem arity_eq_of_bv32_ofNat {ar want : ArityCode} {v : BitVec 32} (h : BitVec.ofNat 32
    ar.toUInt16.toNat = v) (hw : v.toNat = want.toUInt16.toNat) : ar = want := by
  have h1 := u16_eq_of_bv32_ofNat h hw
  cases ar <;> cases want <;> first | rfl | cases h1
private theorem lrat_pool_idx_add (a0 : UInt32) (kBv : BitVec 32) :
    (BitVec.setWidth 64 a0.toBitVec + BitVec.setWidth 64 kBv).toNat =
    a0.toNat + kBv.toNat := by
  have h1 := a0.toNat_lt; have h2 := kBv.isLt
  have hb64 : (BitVec.setWidth 64 a0.toBitVec).toNat + (BitVec.setWidth 64 kBv).toNat < 2 ^ 64 :=
    by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega
  rw [bv64_add_toNat hb64, bv32_setWidth64_toNat, bv32_setWidth64_toNat]; rfl
public theorem cpc_lrat_formula_entails_cl_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) (hPool : Γ.Has "cpc_node_pool_base"
    cpcNodePoolBaseSpec) (hLit : Γ.Has "cpc_lrat_lit_in_clause" cpcLratLitInClauseSpec) : ∀ xs m Q
    X, cpcLratFormulaEntailsClSpec xs m Q X → Func.wp Γ cpc_lrat_formula_entails_cl_body xs m Q X
    := by
  rintro ⟨workPtr, lmPtr, infoPtr, tidBv, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, st, lmOff, litMap, clBuf, nCl, nLits, clWs, F,
     hctx, hstEq, htidLt, hlmPtr, hlmBnd, hdecLm, hLmValid, hnClLe, hclFit, hinfoFit, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let lits := (clWs.take nCl.toNat).map decodeLratClCode
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hinv := rawDagCtx_inv hctx
  rcases hinv with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _, _, _, _, _, _, _, _⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]
    simp only [↓reduceIte, ← hpHdr, ← hcHdr, hnP, hnC]
  have hmSt : (bytes workPtr st.toBytes ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ array (t := i64)
    infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmInfo : (array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr
      cert ⋆ bytes workPtr st.toBytes ⋆ array (t := i64) clBuf clWs ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (bytes workPtr st.toBytes ⋆ array (t :=
      i64) infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ (bytes workPtr st.toBytes ⋆ array (t :=
      i64) infoPtr [clBuf, nCl, nLits] ⋆ array (t := i64) clBuf clWs ⋆ F)) m := hmDag
  have hstIn0 : st.in0_ptr = in0Ptr := (by rw [hstEq]; rfl)
  have hstCert : st.cert_ptr = certPtr := (by rw [hstEq]; rfl)
  have hstTotN : st.total_nodes = BitVec.ofNat 32 d.nNodes := by
    rw [hstEq]; dsimp only [mkExpectedCpcState, DagView.nNodes]; rw [hnP, hnC]
  have callLit : ∀ {t : BitVec 32} (ht : t.toNat < d.nNodes) {k : Tup Val [i64] → Expr Val Cont
      [i64]}, (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → DagLitInDimacsClause d litMap
      lits t.toNat) → wp Γ Q X (k (r, ())) m) → wp Γ Q X (Expr.call (as := [i64, i64, i64, i64,
      i32]) (bs := [i64]) "cpc_lrat_lit_in_clause" (Arg.var workPtr, Arg.var lmPtr, Arg.var nLits,
      Arg.var infoPtr, Arg.var t, ()) k) m := by
    intro t ht k hk; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLit
    exact ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, st, lmOff, litMap, clBuf, nCl, nLits, clWs, F,
      hctx, hstEq, ht, hlmPtr, hlmBnd, hdecLm, hLmValid, hnClLe, hclFit, hinfoFit, hm, hk⟩
  unfold Func.wp cpc_lrat_formula_entails_cl_body; try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  try c0_hstraight; rw [hstCert]
  refine lrat_wp_load_array_u64 infoPtr 2 (by simp) hmInfo (by dsimp [Arg.val]; rfl) ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; try c0_hstraight
  refine callLit htidLt fun r0 _ hr0Ok => ?_; c0_hstraight
  refine wp_jnz_split' (fun hr0B => ?_) (fun _ => ?_)
  · c0_hfast_nogrp_nobound
    have hr0 : r0 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hr0B; exact hr0B)
    exact hQ 1#64 (Or.inr rfl) fun _ => .lit htidLt (hr0Ok hr0)
  · obtain ⟨nr, hnr⟩ := lrat_nodeRec?_some_of_lt htidLt
    have hnb := nodeRec_bounds_of_rawDagCtx hctx htidLt hnr; dsimp only at hnb
    rcases hnb with ⟨_, _, hnNodesLt, _, ha0Eq, ha1Eq, _, hopEq, harEq, _,
      _, _, hInl2B, hPoolB, _, _, _⟩
    try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact htidLt, hmBufs, ?_⟩
    obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact htidLt) hmBufs
    let raw := rawNodeRec in0 cert tidBv.toNat
    change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tidBv.toNat) raw.toBytes ⋆ Rnode) m at hmNode
    dsimp only; try c0_hstraight
    refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
      (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_op_ar ?_
    c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
      (fun _ _ m' hm' => by
        subst m'; dsimp only [Blocks.get]; refine wp_join_state (fun _ : Unit => ()) (fun _ m'' =>
          m'' = m) (fun _ _ m'' hm'' => by subst m''; exact hret0) (fun Jend hJend => ?_)
        c0_hstraight
        refine wp_jnz_split' (fun hopAndB => ?_) (fun _ => by c0fg; exact hJend () m rfl)
        have hopAnd : nr.op = NodeOp.and.toUInt16 := by
          have h := of_decide_eq_true (by dsimp [Arg.val] at hopAndB; exact hopAndB)
          rw [hopEq] at h; exact u16_eq_of_bv32_ofNat h rfl
        c0_hstraight; refine wp_jnz_split' (fun har2B => ?_) (fun _ => ?_)
        · have har2 : nr.ar = .inline2 := by
            have h := of_decide_eq_true (by dsimp [Arg.val] at har2B; exact har2B); rw [harEq] at h
            exact arity_eq_of_bv32_ofNat h rfl
          have hchB : nr.a0.toNat < tidBv.toNat ∧ nr.a1.toNat < tidBv.toNat := by
            rcases hInl2B har2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
            · rw [hopAnd] at hdt; exact absurd hdt (by decide)
            · exact ⟨h0, h1⟩
          have ha0Lt : nr.a0.toNat < d.nNodes := Nat.lt_trans hchB.1 htidLt
          have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans hchB.2 htidLt; try c0_hstraight
          refine wp_load_bytes_zero rfl (by decide) hmNode rfl (by rw [raw.toBytes_length]; decide)
            (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_; rw [ha0Eq]; try c0_hstraight
          refine callLit (by simpa using ha0Lt) fun ra0 _ hra0Ok => ?_; c0_hstraight
          refine wp_jnz_split' (fun hra0B => ?_) (fun _ => ?_)
          · c0_hfast_nogrp_nobound
            have hra0 : ra0 = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hra0B; exact hra0B)
            exact hQ 1#64 (Or.inr rfl) fun _ =>
              .andInline2Left htidLt hnr hopAnd har2 ha0Lt (hra0Ok hra0)
          · try c0_hstraight
            refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
              (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
              raw.slice_a1 ?_; rw [ha1Eq]; try c0_hstraight
            refine callLit (by simpa using ha1Lt) fun ra1 hr01a1 hra1Ok => ?_
            c0_hfast_nogrp_nobound; exact hQ ra1 hr01a1 fun hr1 =>
              .andInline2Right htidLt hnr hopAnd har2 ha1Lt (hra1Ok hr1)
        · c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m3 => Jend () m3)
            (fun _ _ _ hJ => by try dsimp only [Blocks.get]; c0fg; exact hJ) (fun Jend2 hJend2 =>
            ?_)
          c0_hstraight
          refine wp_jnz_split' (fun har3B => ?_) (fun _ => by
            c0_hfast_nogrp_nobound; exact hJend2 () m (hJend () m rfl))
          have har3 : nr.ar = .pooled := by
            have h := of_decide_eq_true (by dsimp [Arg.val] at har3B; exact har3B); rw [harEq] at h
            exact arity_eq_of_bv32_ofNat h rfl
          rcases hPoolB har3 with ⟨hpoolFit, hpoolCases⟩
          change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tidBv.toNat).size at hpoolFit
          have hpoolCh : ∀ j (_hj : j < nr.a1.toNat) (h : nr.a0.toNat + j < (d.poolForNode
              tidBv.toNat).size), ((d.poolForNode tidBv.toNat)[nr.a0.toNat + j]'h).toNat <
              tidBv.toNat := by
            rcases hpoolCases with ⟨hdt, _, _, _⟩ | ⟨_, _, hch⟩
            · rw [hopAnd] at hdt; exact absurd hdt (by decide)
            · exact hch
          try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPool
          refine ⟨in0, cert, _, hdag, hmDag, ?_⟩
          dsimp only; c0_hstraight; refine wp_loop_inv (ts := [i32])
            (fun (kBv, ()) ml => ml = m ∧ kBv.toNat ≤ nr.a1.toNat)
            (fun (kBv, ()) _ => nr.a1.toNat - kBv.toNat)
            (fun Jk hJk => by c0_hfast_nogrp_nobound; exact hJk (0#32, ()) m ⟨rfl, Nat.zero_le _⟩)
            (fun Jk (kBv, ()) ml ⟨hmlK, hkLe⟩ ihK => ?_)
          subst ml; try c0_hstraight
          refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
            (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide)
            raw.slice_a1 ?_; rw [ha1Eq]; c0_hstraight
          refine wp_jnz_split' (fun hkLtB => ?_) (fun _ => by
            c0_hfast_nogrp_nobound; exact hJend2 () m (hJend () m rfl))
          have hkLt : kBv.toNat < nr.a1.toNat := by
            dsimp only [Arg.val] at hkLtB; simpa [BitVec.ult] using hkLtB
          try c0_hstraight
          refine wp_load_bytes_zero rfl (by decide) hmNode rfl (by rw [raw.toBytes_length]; decide)
            (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_; rw [ha0Eq]; try c0_hstraight
          have hidxLt : nr.a0.toNat + kBv.toNat < (d.poolForNode tidBv.toNat).size := (by omega)
          have hidxVal := lrat_pool_idx_add nr.a0 kBv
          refine lrat_wp_call_pool_elem hRd32 hctx htidLt hidxLt hmDag rfl hidxVal ?_
          let ck := (d.poolForNode tidBv.toNat)[nr.a0.toNat + kBv.toNat]'hidxLt
          have hckLt : ck.toNat < d.nNodes := Nat.lt_trans (hpoolCh kBv.toNat hkLt hidxLt) htidLt
          try c0_hstraight; refine callLit (by simpa using hckLt) fun rck _ hrckOk => ?_
          c0_hstraight
          refine wp_jnz_split' (fun hrckB => ?_) (fun _ => by
            c0_hfast_nogrp_nobound
            have hk1 : (kBv + 1#32).toNat = kBv.toNat + 1 := by
              have h2 := nr.a1.toNat_lt
              rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
            exact ihK (kBv + 1#32, ()) m (by dsimp only; rw [hk1]; omega) ⟨rfl, by omega⟩)
          c0_hfast_nogrp_nobound
          have hrck : rck = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrckB; exact hrckB)
          exact hQ 1#64 (Or.inr rfl) fun _ => .andPooled htidLt hnr hopAnd har3 hkLt
            (Array.getElem?_eq_getElem hidxLt) hckLt (hrckOk hrck))
      (fun JafterOr hJafterOr => ?_)
    refine wp_jnz_split' (fun hopOrB => ?_) (fun _ => by
      c0_hfast_nogrp_nobound; exact hJafterOr () m rfl)
    have hopOr : nr.op = NodeOp.or.toUInt16 := by
      have h := of_decide_eq_true (by dsimp [Arg.val] at hopOrB; exact hopOrB); rw [hopEq] at h
      exact u16_eq_of_bv32_ofNat h rfl
    c0_hstraight; refine wp_jnz_split' (fun har3B => ?_) (fun _ => ?_)
    · have har3 : nr.ar = .pooled := by
        have h := of_decide_eq_true (by dsimp [Arg.val] at har3B; exact har3B); rw [harEq] at h
        exact arity_eq_of_bv32_ofNat h rfl
      rcases hPoolB har3 with ⟨hpoolFit, hpoolCases⟩
      change nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode tidBv.toNat).size at hpoolFit
      have hpoolCh : ∀ j (_hj : j < nr.a1.toNat) (h : nr.a0.toNat + j < (d.poolForNode
          tidBv.toNat).size), ((d.poolForNode tidBv.toNat)[nr.a0.toNat + j]'h).toNat < tidBv.toNat
          := by
        rcases hpoolCases with ⟨hdt, _, _, _⟩ | ⟨_, _, hch⟩
        · rw [hopOr] at hdt; exact absurd hdt (by decide)
        · exact hch
      try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPool
      refine ⟨in0, cert, _, hdag, hmDag, ?_⟩
      dsimp only; c0_hstraight; refine wp_loop_inv (ts := [i32])
        (fun (kBv, ()) ml => ml = m ∧ kBv.toNat ≤ nr.a1.toNat ∧
          ∀ j < kBv.toNat, ∃ dk, (d.poolForNode tidBv.toNat)[nr.a0.toNat + j]? = some dk ∧
            dk.toNat < d.nNodes ∧ DagLitInDimacsClause d litMap lits dk.toNat)
        (fun (kBv, ()) _ => nr.a1.toNat - kBv.toNat)
        (fun Jk hJk => by
          c0_hfast_nogrp_nobound
          exact hJk (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
        (fun Jk (kBv, ()) ml ⟨hmlK, hkLe, hall⟩ ihK => ?_)
      subst ml; try c0_hstraight
      refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [raw.toBytes_length]; decide) (by rw [raw.toBytes_length]; decide) raw.slice_a1 ?_
      rw [ha1Eq]; c0_hstraight; refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => ?_)
      · have hkLt : kBv.toNat < nr.a1.toNat := by
          dsimp only [Arg.val] at hkLtB; simpa [BitVec.ult] using hkLtB
        try c0_hstraight
        refine wp_load_bytes_zero rfl (by decide) hmNode rfl (by rw [raw.toBytes_length]; decide)
          (by rw [raw.toBytes_length]; decide) raw.slice_a0 ?_; rw [ha0Eq]; try c0_hstraight
        have hidxLt : nr.a0.toNat + kBv.toNat < (d.poolForNode tidBv.toNat).size := (by omega)
        have hidxVal := lrat_pool_idx_add nr.a0 kBv
        refine lrat_wp_call_pool_elem hRd32 hctx htidLt hidxLt hmDag rfl hidxVal ?_
        let dk := (d.poolForNode tidBv.toNat)[nr.a0.toNat + kBv.toNat]'hidxLt
        have hdkLt : dk.toNat < d.nNodes := Nat.lt_trans (hpoolCh kBv.toNat hkLt hidxLt) htidLt
        try c0_hstraight; refine callLit (by simpa using hdkLt) fun rdk hr01dk hrdkOk => ?_
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hrdkNeB => ?_)
        have hrdk1 : rdk = 1#64 := hr01dk.resolve_left
          (of_decide_eq_false (by dsimp [Arg.val] at hrdkNeB; exact hrdkNeB))
        c0_hfast_nogrp_nobound
        have hk1 : (kBv + 1#32).toNat = kBv.toNat + 1 := by
          have h2 := nr.a1.toNat_lt
          rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
        refine ihK (kBv + 1#32, ()) m (by dsimp only; rw [hk1]; omega)
          ⟨rfl, by omega, fun j hj => ?_⟩
        rw [hk1] at hj; by_cases hlt : j < kBv.toNat
        · exact hall j hlt
        · have hjEq : j = kBv.toNat := by omega
          subst hjEq; exact ⟨dk, Array.getElem?_eq_getElem hidxLt, hdkLt, hrdkOk hrdk1⟩
      · c0_hfast_nogrp_nobound
        have hkGe : nr.a1.toNat ≤ kBv.toNat := by
          have h : ¬ kBv.toNat < nr.a1.toNat := by
            dsimp only [Arg.val] at hkGeB; simpa [BitVec.ult] using hkGeB
          omega
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          .orPooled htidLt hnr hopOr har3 fun k hk => hall k (by omega)
    · c0_hstraight
      refine wp_jnz_split' (fun _ => ?_) (fun _ => by
        c0_hfast_nogrp_nobound; exact hJafterOr () m rfl)
      try c0_hstraight
      refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes ?_
      rw [hstTotN]; c0_hstraight; refine wp_loop_inv (ts := [i32, i64])
        (fun (curBv, budBv, ()) ml => ml = m ∧ curBv.toNat < d.nNodes ∧
          (DagFormulaEntailsClause d litMap lits curBv.toNat →
            DagFormulaEntailsClause d litMap lits tidBv.toNat))
        (fun (_, budBv, ()) _ => budBv.toNat)
        (fun Jc hJc => by c0_hfast_nogrp_nobound; exact hJc (tidBv, _, ()) m ⟨rfl, htidLt, id⟩)
        (fun Jc (curBv, budBv, ()) ml ⟨hmlC, hcurLt, hcurImp⟩ ihC => ?_)
      subst ml; c0_hstraight
      refine wp_jnz_split' (fun hbudB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hret0)
      have hbudPos : 0 < budBv.toNat := by
        dsimp only [Arg.val] at hbudB; simpa [BitVec.ult] using hbudB
      have hbud1 : (budBv - 1#64).toNat < budBv.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [show (1#64).toNat = 1 from rfl]; omega)), show (1#64).toNat = 1 from rfl]
        omega
      obtain ⟨cnr, hcnr⟩ := lrat_nodeRec?_some_of_lt hcurLt
      have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcurLt hcnr; dsimp only at hcnb
      rcases hcnb with ⟨_, _, _, _, hca0Eq, hca1Eq, _, hcopEq, hcarEq, _,
        _, _, hcInl2B, _, _, _, _⟩
      try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
      refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq]; exact hcurLt, hmBufs, ?_⟩
      obtain ⟨Rcnode, hmCnode⟩ := focus_rawNodeRec hdag (by rw [hnodeBoundEq]; exact hcurLt) hmBufs
      let craw := rawNodeRec in0 cert curBv.toNat
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert curBv.toNat) craw.toBytes ⋆ Rcnode) m
        at hmCnode; dsimp only; try c0_hstraight
      refine wp_load_bytes_off 8 rfl (by decide) hmCnode (congrArg (_ + ·) rfl)
        (by rw [craw.toBytes_length]; decide) (by rw [craw.toBytes_length]; decide)
        craw.slice_op_ar ?_
      c0_hstraight; refine wp_jnz_split' (fun hcor2B => ?_) (fun _ => ?_)
      · have hcorRaw : craw.op_ar = 0x0002000A#32 :=
          of_decide_eq_true (by dsimp [Arg.val] at hcor2B; exact hcor2B)
        have hcopOr : cnr.op = NodeOp.or.toUInt16 := by
          have h := hcopEq.symm; rw [hcorRaw] at h; exact u16_eq_of_bv32_ofNat h rfl
        have hcar2 : cnr.ar = .inline2 := by
          have h := hcarEq.symm; rw [hcorRaw] at h; exact arity_eq_of_bv32_ofNat h rfl
        have hcChB : cnr.a0.toNat < curBv.toNat ∧ cnr.a1.toNat < curBv.toNat := by
          rcases hcInl2B hcar2 with ⟨hdt, _, _, _⟩ | ⟨_, h0, h1⟩
          · rw [hcopOr] at hdt; exact absurd hdt (by decide)
          · exact ⟨h0, h1⟩
        have hca0Lt : cnr.a0.toNat < d.nNodes := Nat.lt_trans hcChB.1 hcurLt
        have hca1Lt : cnr.a1.toNat < d.nNodes := Nat.lt_trans hcChB.2 hcurLt; try c0_hstraight
        refine wp_load_bytes_zero rfl (by decide) hmCnode rfl (by rw [craw.toBytes_length]; decide)
          (by rw [craw.toBytes_length]; decide) craw.slice_a0 ?_; rw [hca0Eq]; try c0_hstraight
        refine callLit (by simpa using hca0Lt) fun rca0 hr01ca0 hrca0Ok => ?_; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0) (fun hrca0NeB => ?_)
        have hrca01 : rca0 = 1#64 := hr01ca0.resolve_left
          (of_decide_eq_false (by dsimp [Arg.val] at hrca0NeB; exact hrca0NeB))
        (try c0_hstraight); refine wp_load_bytes_off 4 rfl (by decide) hmCnode rfl
          (by rw [craw.toBytes_length]; decide) (by rw [craw.toBytes_length]; decide)
          craw.slice_a1 ?_
        rw [hca1Eq]; c0_hfast_nogrp_nobound; exact ihC (cnr.a1.toBitVec, budBv - 1#64, ()) m hbud1
          ⟨rfl, hca1Lt, fun hA1 =>
            hcurImp (.orInline2 hcurLt hcnr hcopOr hcar2 hca0Lt (hrca0Ok hrca01) hA1)⟩
      · (try c0_hstraight); refine callLit hcurLt fun rcur hr01cur hrcurOk => ?_
        c0_hfast_nogrp_nobound
        exact hQ rcur hr01cur fun hr1 => hcurImp (.lit hcurLt (hrcurOk hr1))
/-! ## 6. Workspace Carving, Premise Lookup, & `cpc_check_sub_lrat_wp` -/
private theorem rawResolvePrems?_getElem {stepIdx : Nat} {factWs : List (BitVec 32)} {prems : List
    FactId} {premTerms : List TermId} (hres : rawResolvePrems? stepIdx (decodeRawFacts factWs
    stepIdx) prems = some premTerms) (hstepLe : stepIdx ≤ factWs.length) : ∀ (pIdx : Nat) (hp :
    pIdx < prems.length), let pid := prems[pIdx]'hp; ∃ hpidLt : pid.toNat < factWs.length, pid.toNat
    < stepIdx ∧ factWs[pid.toNat]'hpidLt ≠ 0xFFFFFFFF#32 ∧ UInt32.ofBitVec
    (factWs[pid.toNat]'hpidLt) ∈ premTerms := by
  induction prems generalizing premTerms with
  | nil => intro _ hp; exact absurd hp (Nat.not_lt_zero _)
  | cons pf rest ih =>
    unfold rawResolvePrems? at hres; by_cases hpfLt : pf.toNat < stepIdx
    · simp only [hpfLt, ↓reduceIte] at hres
      have hdf := decodeRawFacts_getElem? factWs stepIdx pf.toNat hpfLt; rw [hdf] at hres
      have hpfFw : pf.toNat < factWs.length := Nat.lt_of_lt_of_le hpfLt hstepLe
      have hgdEq : factWs.getD pf.toNat 0xFFFFFFFF#32 = factWs[pf.toNat]'hpfFw := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpfFw, Option.getD_some]
      rw [hgdEq] at hres; by_cases hnone : factWs[pf.toNat]'hpfFw = 0xFFFFFFFF#32
      · simp [hnone] at hres
      · simp only [hnone, ↓reduceIte] at hres
        cases hrest : rawResolvePrems? stepIdx (decodeRawFacts factWs stepIdx) rest with
        | none => simp [hrest] at hres
        | some tids =>
          rw [hrest, Option.some.injEq] at hres; subst hres; intro pIdx hp; cases pIdx with
          | zero => exact ⟨hpfFw, hpfLt, hnone, List.mem_cons_self ..⟩
          | succ p' =>
            rcases ih hrest p' (Nat.lt_of_succ_lt_succ hp) with ⟨h1, h2, h3, h4⟩
            exact ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
    · simp [hpfLt] at hres
private theorem word8Array_eq_array64_loc :
    ∀ (a : BitVec 64) (xs : List (BitVec 64)),
      LeanQbe.Bedrock2.Test.word8Array a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, x :: xs => by
    have hcell : LeanQbe.Bedrock2.Test.word8 a x = cell (t := i64) a x := by
      have h1 : Int.toBytes 8 (x.toNat : Int) = Int.toBytes 8 x.toInt := by
        rw [← Int.toBytes_emod 8 (x.toNat : Int), ← Int.toBytes_emod 8 x.toInt]
        congr 1; simp only [Int.take, BitVec.toInt_eq_msb_cond]; cases x.msb
        · simp
        · simp only [↓reduceIte]
          rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right]
      unfold LeanQbe.Bedrock2.Test.word8 cell; dsimp only [Ty.bytes, toBits, BitVec.setWidth_eq]
      rw [h1]; rfl
    change LeanQbe.Bedrock2.Test.word8 a x ⋆ LeanQbe.Bedrock2.Test.word8Array (a + 8#64) xs =
      cell (t := i64) a x ⋆ array (t := i64) (a + 8#64) xs
    rw [hcell, word8Array_eq_array64_loc (a + 8#64) xs]
private theorem bytes_split_ordered_loc (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat) (h12
    : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) : ∃ F : Mem 64 → Prop,
    bytes a bs = (bytes (a + BitVec.ofNat 64 o1) (sliceBytes bs o1 l1) ⋆ bytes (a + BitVec.ofNat 64
    o2) (sliceBytes bs o2 l2) ⋆ F) := by
  have hs1 := bytes_slice a bs o1 l1 (by omega) hfit
  have hs2 := bytes_slice (a + BitVec.ofNat 64 (o1 + l1)) (bs.drop (o1 + l1)) (o2 - (o1 + l1)) l2
    (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
  have hptr2 : a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) = a + BitVec.ofNat
      64 o2 := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hsl2 : ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1))).take l2 = sliceBytes bs o2 l2 := by
    unfold sliceBytes; rw [List.drop_drop, show o1 + l1 + (o2 - (o1 + l1)) = o2 by omega]
  rw [hptr2, hsl2] at hs2
  refine ⟨bytes a (bs.take o1) ⋆ bytes (a + BitVec.ofNat 64 (o1 + l1)) ((bs.drop (o1 + l1)).take
    (o2 - (o1 + l1))) ⋆ bytes (a + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) +
    l2)) ((bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2)), ?_⟩
  rw [hs1, hs2]; unfold sliceBytes
  funext m; apply propext; constructor <;> intro hm <;> framecalc using hm
private theorem bytes_split_two_disjoint_loc (a : BitVec 64) (bs : List UInt8) (o1 l1 o2 l2 : Nat)
    (h1 : o1 + l1 ≤ bs.length) (h2 : o2 + l2 ≤ bs.length) (hdisj : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1)
    (hfit : bs.length ≤ 2 ^ 64) : ∃ F : Mem 64 → Prop, bytes a bs = (bytes (a + BitVec.ofNat 64 o1)
    (sliceBytes bs o1 l1) ⋆ bytes (a + BitVec.ofNat 64 o2) (sliceBytes bs o2 l2) ⋆ F) := by
  rcases hdisj with h12 | h21
  · exact bytes_split_ordered_loc a bs o1 l1 o2 l2 h12 h2 hfit
  · rcases bytes_split_ordered_loc a bs o2 l2 o1 l1 h21 h1 hfit with ⟨F, hF⟩; refine ⟨F, ?_⟩
    rw [hF]; funext m; apply propext; constructor <;> intro hm <;> framecalc using hm
private theorem array64_eq_array_loc :
    ∀ (a : BitVec 64) (xs : List (BitVec 64)), array64 a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, _ :: xs => by simp only [array64, array64_eq_array_loc _ xs]; rfl
private theorem lrat_carve_scratch {scr : BitVec 64} {remScr swLen : Nat} {R : Mem 64 → Prop} {m :
    Mem 64} (hle : swLen ≤ remScr) (hmod8 : swLen % 8 = 0) (hge : 256 ≤ swLen) (hfit : scr.toNat +
    remScr < 2 ^ 64) (hm : (region scr remScr ⋆ R) m) : let clCap := (swLen - 128) / 8; ∃ (o0 o1 i0
    i1 i2 : BitVec 64) (clWs : List (BitVec 64)) (Rem : Mem 64 → Prop), clWs.length = clCap ∧
    (region scr 80 ⋆ array (t := i64) (scr + 80#64) [o0, o1] ⋆ array (t := i64) (scr + 96#64) [i0,
    i1, i2] ⋆ array (t := i64) (scr + 128#64) clWs ⋆ Rem ⋆ R) m ∧ (∀ (o0' o1' i0' i1' i2' : BitVec
    64) (clWs' : List (BitVec 64)) (m' : Mem 64), clWs'.length = clCap → (region scr 80 ⋆ array (t
    := i64) (scr + 80#64) [o0', o1'] ⋆ array (t := i64) (scr + 96#64) [i0', i1', i2'] ⋆ array (t :=
    i64) (scr + 128#64) clWs' ⋆ Rem ⋆ R) m' → (region scr remScr ⋆ R) m') := by
  dsimp only; let clCap := (swLen - 128) / 8; have hcap8 : 8 * clCap = swLen - 128 := (by omega)
  have hsp0 := region_split_eq (a := scr) (n1 := swLen) (n2 := remScr - swLen) (n := remScr)
    (by omega) (by omega)
  have hsp1 := region_split_eq (a := scr) (n1 := 80) (n2 := swLen - 80) (n := swLen)
    (by omega) (by omega)
  have hm1 : (region (scr + 80#64) (swLen - 80) ⋆ (region scr 80 ⋆ region (scr + BitVec.ofNat 64
      swLen) (remScr - swLen) ⋆ R)) m := by
    rw [hsp0, hsp1] at hm; framecalc using hm
  obtain ⟨outWs, houtL, hm2⟩ := region_carve_array64_frame (cnt := 2) (by omega) (by omega) hm1
  rcases outWs with _ | ⟨o0, _ | ⟨o1, _ | _⟩⟩ <;> try (simp at houtL)
  rw [array64_eq_array_loc,
      show scr + 80#64 + BitVec.ofNat 64 (8 * 2) = scr + 96#64 from
        ptr_add_ofNat_assoc scr 80 16,
      show swLen - 80 - 8 * 2 = swLen - 96 by omega] at hm2
  obtain ⟨infoWs, hinfoL, hm3⟩ := region_carve_array64_frame (cnt := 3) (by omega) (by omega) hm2
  rcases infoWs with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | _⟩⟩⟩ <;> try (simp at hinfoL)
  rw [array64_eq_array_loc,
      show scr + 96#64 + BitVec.ofNat 64 (8 * 3) = scr + 120#64 from
        ptr_add_ofNat_assoc scr 96 24,
      show swLen - 96 - 8 * 3 = swLen - 120 by omega] at hm3
  have hspPad := region_split_eq (a := scr + 120#64) (n1 := 8) (n2 := swLen - 128)
    (n := swLen - 120) (by omega) (by omega)
  rw [show scr + 120#64 + BitVec.ofNat 64 8 = scr + 128#64 from
        ptr_add_ofNat_assoc scr 120 8] at hspPad
  have hm4 : (region (scr + 128#64) (swLen - 128) ⋆ (region scr 80 ⋆ array (t := i64) (scr + 80#64)
      [o0, o1] ⋆ array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆ region (scr + 120#64) 8 ⋆ region
      (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    rw [hspPad] at hm3; framecalc using hm3
  obtain ⟨clWs, hclL, hm5⟩ := region_carve_array64_frame (cnt := clCap) (by omega) (by omega) hm4
  rw [array64_eq_array_loc, hcap8, Nat.sub_self] at hm5
  let Rem : Mem 64 → Prop := region (scr + 128#64 + BitVec.ofNat 64 (swLen - 128)) 0 ⋆ region (scr
      + 120#64) 8 ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen)
  refine ⟨o0, o1, i0, i1, i2, clWs, Rem, hclL, by dsimp only [Rem]; framecalc using hm5,
    fun o0' o1' i0' i1' i2' clWs' m' hcl'L hm' => ?_⟩
  have hA : (array64 (scr + 80#64) [o0', o1'] ⋆ (array64 (scr + 96#64) [i0', i1', i2'] ⋆ array64
      (scr + 128#64) clWs' ⋆ region scr 80 ⋆ Rem ⋆ R)) m' := by
    simp only [array64_eq_array_loc]; framecalc using hm'
  have hB := sep_mono (fun _ h => array64_to_region_len (n := 2) rfl (by decide) h) hA
  change (region (scr + 80#64) 16 ⋆ _) m' at hB
  have hC : (array64 (scr + 96#64) [i0', i1', i2'] ⋆ (array64 (scr + 128#64) clWs' ⋆ region scr 80
      ⋆ region (scr + 80#64) 16 ⋆ Rem ⋆ R)) m' := by
    framecalc using hB
  have hD := sep_mono (fun _ h => array64_to_region_len (n := 3) rfl (by decide) h) hC
  change (region (scr + 96#64) 24 ⋆ _) m' at hD
  have hE : (array64 (scr + 128#64) clWs' ⋆ (region scr 80 ⋆ region (scr + 80#64) 16 ⋆ region (scr
      + 96#64) 24 ⋆ Rem ⋆ R)) m' := by
    framecalc using hD
  have hF := sep_mono (fun _ h => array64_to_region_len hcl'L (by omega) h) hE
  change (region (scr + 128#64) (8 * clCap) ⋆ _) m' at hF; rw [hcap8] at hF; dsimp only [Rem] at hF
  have hG : (region (scr + 128#64) (swLen - 128) ⋆ region (scr + 128#64 + BitVec.ofNat 64 (swLen -
      128)) 0 ⋆ (region scr 80 ⋆ region (scr + 80#64) 16 ⋆ region (scr + 96#64) 24 ⋆ region (scr +
      120#64) 8 ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m' := by framecalc
      using hF
  rw [← region_split_eq (a := scr + 128#64) (n1 := swLen - 128) (n2 := 0) (n := swLen - 128)
        (by omega) (by omega)] at hG
  have hH : ((region (scr + 120#64) 8 ⋆ region (scr + 128#64) (swLen - 128)) ⋆ (region scr 80 ⋆
      region (scr + 80#64) 16 ⋆ region (scr + 96#64) 24 ⋆ region (scr + BitVec.ofNat 64 swLen)
      (remScr - swLen) ⋆ R)) m' := by framecalc using hG
  rw [← hspPad] at hH
  have hI : ((region (scr + 96#64) 24 ⋆ region (scr + 120#64) (swLen - 120)) ⋆ (region scr 80 ⋆
      region (scr + 80#64) 16 ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m' :=
      by framecalc using hH
  rw [show scr + 120#64 = scr + 96#64 + BitVec.ofNat 64 24 from (ptr_add_ofNat_assoc scr 96
    24).symm, ← region_split_eq (a := scr + 96#64) (n1 := 24) (n2 := swLen - 120) (n := swLen - 96)
    (by omega) (by omega)] at hI
  have hJ : ((region (scr + 80#64) 16 ⋆ region (scr + 96#64) (swLen - 96)) ⋆ (region scr 80 ⋆
      region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m' := by
    framecalc using hI
  rw [show scr + 96#64 = scr + 80#64 + BitVec.ofNat 64 16 from (ptr_add_ofNat_assoc scr 80
    16).symm, ← region_split_eq (a := scr + 80#64) (n1 := 16) (n2 := swLen - 96) (n := swLen - 80)
    (by omega) (by omega)] at hJ
  have hK : ((region scr 80 ⋆ region (scr + 80#64) (swLen - 80)) ⋆ (region (scr + BitVec.ofNat 64
      swLen) (remScr - swLen) ⋆ R)) m' := by framecalc using hJ
  rw [← hsp1] at hK
  have hL : ((region scr swLen ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen)) ⋆ R) m' :=
    by framecalc using hK
  rwa [← hsp0] at hL
private theorem cnf_add_clauses_toList (cnf : CNF Nat) (cl : CNF.Clause Nat) : (cnf.add
    cl).clauses.toList = cnf.clauses.toList ++ [cl] := by
  simp [CNF.add]
private theorem parseClauses_succ_of_parseClause {mv k : Nat} {cnf : CNF Nat} {bs bs' : List UInt8}
    {cl : CNF.Clause Nat} (hcl : parseClause mv bs = some (cl, bs')) : parseClauses mv (k + 1) cnf
    bs = parseClauses mv k (cnf.add cl) bs' := by
  dsimp only [parseClauses]; rw [Dimacs.parseClauses]
  have hcl' : Dimacs.parseClause mv bs = some (cl, bs') := hcl; simp [hcl']
private theorem parseClauses_zero_of_empty {mv : Nat} {cnf : CNF Nat} {bs : List UInt8} (h :
    skipWsComments bs = []) : parseClauses mv 0 cnf bs = some cnf := by
  dsimp only [parseClauses]; rw [Dimacs.parseClauses]
  have h' : (Dimacs.skipWsComments bs).isEmpty = true := by
    change (skipWsComments bs).isEmpty = true; simp [h]
  simp [h']
private theorem cpcWorkAt_eq (workPtr : BitVec 64) (wl : WorkLayout) (remScr : Nat) (ws : CpcWork)
    : CpcWork.At workPtr wl remScr ws = (bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr
    + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
    wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
    region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr) := by
  funext m; apply propext
  dsimp only [CpcWork.At, Ws.Schema.At, Ws.At, Ws.Schema.toSetLens, SetLens.toStateLens,
    cpcWorkSchema, List.map, Ws.sepL, Ws.Store.get, CpcWork.state, CpcWork.fact,
    CpcWork.scope, CpcWork.mark]
  constructor <;> intro hm <;> framecalc using hm
private theorem wp_lrat_prem_entails_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mI3 : Mem 64}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hEntails : Γ.Has "cpc_lrat_formula_entails_cl"
    cpcLratFormulaEntailsClSpec) {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen
    stepPtr : BitVec 64} {factArrPtr scr lmPtr ciBv o0p o1p nLitsBv : BitVec 64} {npBv : BitVec 32}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {stepIdx pos lmOff nClNat
    : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {litMap : Array LitMapEntry} {cl
    : CNF.Clause Nat} {clWsP : List (BitVec 64)} {Rcert Rf : Mem 64 → Prop} {Jci : Cont [i64, i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) (hstEq :
    ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c
    ws.state.cur_depth) (hstTotN : ws.state.total_nodes = BitVec.ofNat 32 (⟨p, c⟩ :
    DagView).nNodes) (htotN32 : (⟨p, c⟩ : DagView).nNodes < 2 ^ 32) (hcertFit : certPtr.toNat +
    cert.length < 2 ^ 64) (hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 *
    (c.header.layout.stepOff / 4 + pos))) (hstepBnd : c.header.layout.stepOff + 4 * (pos + 4 +
    s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length) (hnpEq : npBv.toNat =
    s.header.nPrem.toNat) (hpremSz : s.prems.size = s.header.nPrem.toNat) (hpremsAt : ∀ (j : Nat)
    (hj : j < s.prems.size), s.prems[j]'hj = UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff
    / 4 + pos + 4 + j))) (hresPrems : rawResolvePrems? stepIdx (decodeRawFacts ws.fact stepIdx)
    s.prems.toList = some premTerms) (hnStepsLeFact : stepIdx ≤ ws.fact.length) (hlmPtrEq : lmPtr =
    certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + lmOff)) (hlmBnd : c.header.layout.auxOff +
    lmOff + 8 * nLitsBv.toNat ≤ cert.length) (hdecLm : decodeLitMap? c.aux lmOff nLitsBv.toNat =
    some litMap) (hLmValid : RawLitMapValid ⟨p, c⟩ litMap) (hnClBvNat : o0p.toNat = nClNat)
    (hnClLeP : nClNat ≤ clWsP.length) (hclLits : cl.literals = (clWsP.take nClNat).map
    decodeLratClCode) (hclBufFit : (scr + 128#64).toNat + 8 * clWsP.length < 2 ^ 64) (hinfoPtrFit :
    (scr + 96#64).toNat + 24 < 2 ^ 64) (hmCertI3 : (bytes certPtr cert ⋆ Rcert) mI3) (hmEntBase :
    (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆ array (t := i32)
    factArrPtr ws.fact ⋆ array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLitsBv] ⋆ array (t :=
    i64) (scr + 128#64) clWsP ⋆ Rf) mI3) (hret0I3 : Q (0#64, ()) mI3) (hNextCi : (∃ ftid ∈
    premTerms, DagFormulaEntailsClause ⟨p, c⟩ litMap cl.literals ftid.toNat) → Jci (o1p, ciBv +
    1#64, ()) mI3) : wp Γ Q X (.group (sig := [[i32, i32]]) (fun Jloop => Blocks.cons (fun epT =>
    .group (sig := [[]]) (fun _ => Blocks.cons (fun _ => .let_ (Op.mk (.cmp .eq i32 .bool (by
    decide)) (Arg.var epT.fst, Arg.imm 0, ())) fun cE0 => .jnz (Arg.var cE0.fst) (.ret (Arg.imm 0,
    ())) (.let_ (Op.mk (.add i64) (Arg.var ciBv, Arg.imm 1, ())) fun ci1 => .jump Jci (Arg.var o1p,
    Arg.var ci1.fst, ()))) Blocks.nil) fun Jexit => .let_ (Op.mk (.cmp .ult i32 .bool (by decide))
    (Arg.var epT.snd.fst, Arg.var npBv, ())) fun cPLt => .jnz (Arg.var cPLt.fst) (.let_ (Op.mk
    (.cmp .eq i32 .bool (by decide)) (Arg.var epT.fst, Arg.imm 0, ())) fun cE0' => .jnz (Arg.var
    cE0'.fst) (.let_ (Op.mk (.zext 32 64) (Arg.var epT.snd.fst, ())) fun p64 => .let_ (Op.mk (.add
    i64) (Arg.imm 4, Arg.var p64.fst, ())) fun idx4 => .call (as := [i64, i64]) (bs := [i32])
    "cpc_rd_u32" (Arg.var stepPtr, Arg.var idx4.fst, ()) fun pidT => .let_ (Op.mk (.zext 32 64)
    (Arg.var pidT.fst, ())) fun pid64 => .let_ (Op.mk (.mul i64) (Arg.var pid64.fst, Arg.imm 4,
    ())) fun pidOff => .let_ (Op.mk (.add i64) (Arg.var factArrPtr, Arg.var pidOff.fst, ())) fun
    fPtr => .load i32 (Arg.var fPtr.fst) fun ftLd => .group (sig := [[i32]]) (fun _ => Blocks.cons
    (fun eN => .let_ (Op.mk (.add i32) (Arg.var epT.snd.fst, Arg.imm 1, ())) fun p1 => .jump
    Jloop.fst (Arg.var eN.fst, Arg.var p1.fst, ())) Blocks.nil) fun Jouter => .let_ (Op.mk (.add
    i64) (Arg.var workPtr, Arg.imm 108, ())) fun pTot => .load i32 (Arg.var pTot.fst) fun totLd =>
    .let_ (Op.mk (.cmp .ult i32 .bool (by decide)) (Arg.var ftLd, Arg.var totLd, ())) fun cFt =>
    .jnz (Arg.var cFt.fst) (.group (sig := [[i32]]) (fun _ => Blocks.cons (fun eIn => .jump
    Jouter.fst (Arg.var eIn.fst, ())) Blocks.nil) fun Jinner => .let_ (Op.mk (.add i64) (Arg.var
    scr, Arg.imm 96, ())) fun p96 => .call (as := [i64, i64, i64, i32]) (bs := [i64])
    "cpc_lrat_formula_entails_cl" (Arg.var workPtr, Arg.var lmPtr, Arg.var p96.fst, Arg.var ftLd,
    ()) fun rEnt => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rEnt.fst, Arg.imm 1,
    ())) fun cR1 => .jnz (Arg.var cR1.fst) (.jump Jinner.fst (Arg.imm 1, ())) (.jump Jinner.fst
    (Arg.var epT.fst, ()))) (.jump Jouter.fst (Arg.var epT.fst, ()))) (.jump Jexit.fst ())) (.jump
    Jexit.fst ())) Blocks.nil) (fun Jloop => .jump Jloop.fst (Arg.imm 0, Arg.imm 0, ()))) mI3 := by
  let d : DagView := ⟨p, c⟩; let stepOff := c.header.layout.stepOff
  refine wp_loop_inv (ts := [i32, i32]) (fun (entBv, pBv, ()) mLP => mLP = mI3 ∧ pBv.toNat ≤
    s.header.nPrem.toNat ∧ (entBv = 0#32 ∨ entBv = 1#32) ∧ (entBv = 1#32 → ∃ ftid ∈ premTerms,
    DagFormulaEntailsClause d litMap cl.literals ftid.toNat)) (fun (_, pBv, ()) _ =>
    s.header.nPrem.toNat - pBv.toNat)
    (fun Jp hJp => by
      c0_hfast_nogrp_nobound; exact hJp (0#32, 0#32, ()) mI3
        ⟨rfl, Nat.zero_le _, Or.inl rfl, fun h => absurd h (by decide)⟩)
    (fun Jp (entBv, pBv, ()) mLP ⟨hmLP, hpLe, hent01, hentOk⟩ ihP => ?_)
  subst mLP; c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = mI3)
    (fun _ _ m' hm' => by
      subst m'; try dsimp only [Blocks.get]; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0I3) (fun hentNe0B => ?_)
      have hent1 : entBv = 1#32 := hent01.resolve_left
        (of_decide_eq_false (by dsimp [Arg.val] at hentNe0B; exact hentNe0B))
      c0_hfast_nogrp_nobound; exact hNextCi (hentOk hent1))
    (fun JpExit hJpExit => ?_)
  refine wp_jnz_split' (fun hpLtB => ?_) (fun _ => by
    c0_hfast_nogrp_nobound; exact hJpExit () mI3 rfl)
  c0_hstraight
  refine wp_jnz_split' (fun _ => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact hJpExit () mI3 rfl)
  have hpLt : pBv.toNat < s.header.nPrem.toNat := by
    have h : pBv.ult npBv = true := by
      dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hpLtB; exact hpLtB
    rw [BitVec.ult, decide_eq_true_eq, hnpEq] at h; exact h
  have hpLtSz : pBv.toNat < s.prems.size := (by rw [hpremSz]; exact hpLt)
  have h4p : ((4 : Val i64) + BitVec.setWidth 64 pBv).toNat = 4 + pBv.toNat := by
    have hp32 := pBv.isLt; rw [bv64_add_toNat (by
        rw [show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]; omega),
      show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
  try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
  refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit,
    by rw [h4p]; omega, hmCertI3, ?_⟩
  dsimp only; have hpidEq : BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + ((4 : Val i64) +
      BitVec.setWidth 64 pBv).toNat)) = (s.prems[pBv.toNat]'hpLtSz).toBitVec := by
    dsimp only [stepOff]; rw [h4p, show c.header.layout.stepOff / 4 + pos + (4 + pBv.toNat) =
        c.header.layout.stepOff / 4 + pos + 4 + pBv.toNat by omega,
      hpremsAt pBv.toNat hpLtSz]; rfl
  rw [hpidEq]
  rcases rawResolvePrems?_getElem hresPrems hnStepsLeFact pBv.toNat (by simpa using hpLtSz) with
    ⟨hpidFw, _, _, hftidMem⟩
  simp only [Array.getElem_toList] at hpidFw hftidMem; let pid := s.prems[pBv.toNat]'hpLtSz
  have hmFactI3 : (array (t := i32) factArrPtr ws.fact ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      bytes workPtr ws.state.toBytes ⋆ array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLitsBv]
      ⋆ array (t := i64) (scr + 128#64) clWsP ⋆ Rf)) mI3 := sep_cast hmEntBase (by ac_rfl)
  have hpidMul4 : (BitVec.setWidth 64 pid.toBitVec) * 4#64 = BitVec.ofNat 64 (4 * pid.toNat) := by
    have hp32 := pid.toNat_lt
    have hp4 : 4 * (BitVec.setWidth 64 pid.toBitVec).toNat < 2 ^ 64 := by
      rw [bv32_setWidth64_toNat]; change 4 * pid.toNat < 2 ^ 64; omega
    apply BitVec.eq_of_toNat_eq
    rw [bv64_mul4_toNat_of_lt hp4, bv32_setWidth64_toNat,
      bv64_ofNat_toNat_of_lt (by change 4 * pid.toNat < 2 ^ 64; omega)]; rfl
  (try c0_hstraight); refine lrat_wp_load_array_u32_loc factArrPtr pid.toNat hpidFw hmFactI3
    (by dsimp [Arg.val, pid]; rw [hpidMul4]) ?_
  let ftidBv := ws.fact[pid.toNat]'hpidFw
  have hmStI3 : (bytes workPtr ws.state.toBytes ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ array (t
      := i32) factArrPtr ws.fact ⋆ array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLitsBv] ⋆
      array (t := i64) (scr + 128#64) clWsP ⋆ Rf)) mI3 := sep_cast hmEntBase (by ac_rfl)
  refine wp_join_state (fun eN : BitVec 32 => (eN, ()))
    (fun eN m' => m' = mI3 ∧ (eN = 0#32 ∨ eN = 1#32) ∧
      (eN = 1#32 → ∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals ftid.toNat))
    (fun _ eN m' ⟨hm', he01, heOk⟩ => by
      subst m'; try dsimp only [Blocks.get]; c0_hfast_nogrp_nobound
      have hp1 : (pBv + 1#32).toNat = pBv.toNat + 1 := by
        have h2 := s.header.nPrem.toNat_lt
        rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      exact ihP (eN, pBv + 1#32, ()) mI3 (by dsimp only; rw [hp1]; omega)
        ⟨rfl, by omega, he01, heOk⟩)
    (fun JeN hJeN => ?_)
  (try c0_hstraight); refine wp_load_state_u32 108 hmStI3 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  rw [hstTotN]; c0_hstraight
  refine wp_jnz_split' (fun hftLtB => ?_) (fun _ => by
    c0_hfast_nogrp_nobound; exact hJeN entBv mI3 ⟨rfl, hent01, hentOk⟩)
  have hftLt : ftidBv.toNat < d.nNodes := by
    have h : ftidBv.toNat < (BitVec.ofNat 32 d.nNodes).toNat := by
      dsimp [Arg.val] at hftLtB; simpa [BitVec.ult] using hftLtB
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32] at h
  have hmEntCall : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆ array
      (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLitsBv] ⋆ array (t := i64) (scr + 128#64) clWsP
      ⋆ (array (t := i32) factArrPtr ws.fact ⋆ Rf)) mI3 := sep_cast hmEntBase (by ac_rfl)
  refine wp_join_state (fun eIn : BitVec 32 => (eIn, ())) (fun eIn m' => JeN (eIn, ()) m')
    (fun _ _ _ hJ => by simp only [Blocks.get, wp]; exact hJ)
    (fun Jinner hJinner => ?_)
  try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hEntails
  refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    allSorts, allSyms, allNodes, ws.state, lmOff, litMap, scr + 128#64, o0p, nLitsBv, clWsP, _,
    hctx, hstEq, hftLt, hlmPtrEq, hlmBnd, hdecLm, hLmValid,
    by rw [hnClBvNat]; exact hnClLeP, hclBufFit, hinfoPtrFit, hmEntCall, fun rEnt _ hrEntOk => ?_⟩
  c0_hstraight; refine wp_jnz_split'
    (fun hrEnt1B => by
      c0_hfast_nogrp_nobound
      have hrEnt1 : rEnt = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrEnt1B; exact hrEnt1B)
      have hentCl := hrEntOk hrEnt1; rw [hnClBvNat, ← hclLits] at hentCl
      exact hJinner 1#32 mI3 (hJeN 1#32 mI3 ⟨rfl, Or.inr rfl,
        fun _ => ⟨UInt32.ofBitVec ftidBv, hftidMem, hentCl⟩⟩))
    (fun _ => by
      c0_hfast_nogrp_nobound; exact hJinner entBv mI3 (hJeN entBv mI3 ⟨rfl, hent01, hentOk⟩))
private theorem wp_lrat_tail_check {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64} (hSkip :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec) (hLrat : Γ.Has "lrat_check_bytes"
    lratCheckBytesExactSpec) {in0Ptr certPtr workPtr dimPtr dimEnd dimLenBv lratPtr lratLenBv scr
    swBv : BitVec 64} {in0 cert dimBytes lratBytes rest0 : List UInt8} {p : Prob} {c : Cert} {ws :
    CpcWork} {s : StepRec} {premTerms : List TermId} {lmOff nLits dimOff dimLen lratOff lratLen :
    Nat} {litMap : Array LitMapEntry} {cnfAcc : CNF Nat} {wl : WorkLayout} {remScr mv nc curIdx :
    Nat} {Rskip F : Mem 64 → Prop} (hscrEq : scr = workPtr + BitVec.ofNat 64 wl.scratchOff)
    (hswLeRem : swBv.toNat ≤ remScr) (hscrFit : scr.toNat + remScr < 2 ^ 64) (hcertFit :
    certPtr.toNat + cert.length < 2 ^ 64) (hdimPtrEq : dimPtr = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + dimOff)) (hlratPtrEq : lratPtr = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + lratOff)) (hdimBytesDef : dimBytes = sliceBytes cert
    (c.header.layout.auxOff + dimOff) dimLen) (hlratBytesDef : lratBytes = sliceBytes cert
    (c.header.layout.auxOff + lratOff) lratLen) (hdimEndEq : dimEnd = dimPtr + BitVec.ofNat 64
    dimBytes.length) (hdimLenBv : dimLenBv = BitVec.ofNat 64 dimBytes.length) (hlratLenBv :
    lratLenBv = BitVec.ofNat 64 lratBytes.length) (hdimBnd : c.header.layout.auxOff + dimOff +
    dimLen ≤ cert.length) (hlratBnd : c.header.layout.auxOff + lratOff + lratLen ≤ cert.length)
    (hdisjDL : dimOff + dimLen ≤ lratOff ∨ lratOff + lratLen ≤ dimOff) (hdimFit : dimPtr.toNat +
    dimBytes.length < 2 ^ 64) (hlratFit : lratPtr.toNat + lratBytes.length < 2 ^ 64) (hcurLe :
    curIdx ≤ dimBytes.length) (hphDim : parseHeader dimBytes = some (mv, nc, rest0)) (hpcInv :
    parseClauses mv nc CNF.empty rest0 = parseClauses mv 0 cnfAcc (dimBytes.drop curIdx)) (hsubArgs
    : s.subLratArgs? = some ⟨lmOff, nLits, dimOff, dimLen, lratOff, lratLen⟩) (hdecLm :
    decodeLitMap? c.aux lmOff nLits = some litMap) (hLmValid : RawLitMapValid ⟨p, c⟩ litMap)
    (hdimAuxEq : sliceBytes c.aux dimOff dimLen = dimBytes) (hcnfEnt : ∀ cl ∈
    cnfAcc.clauses.toList, ∃ ftid ∈ premTerms, DagFormulaEntailsClause ⟨p, c⟩ litMap cl.literals
    ftid.toNat) (hmSkip : (bytes dimPtr dimBytes ⋆ Rskip) mL) (hmWorkL : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mL) (hQ : ∀ (r : BitVec 64) (m' : Mem 64),
    (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr
    ws ⋆ F) m' → (r = 1#64 → RawSubLratStepOk p c s premTerms) → Q (r, ()) m') : wp Γ Q X (.call
    (as := [i64, i64]) (bs := [i64]) "cpc_lrat_skip_ws_comments" (Arg.var (dimPtr + BitVec.ofNat 64
    curIdx), Arg.var dimEnd, ()) fun endT => .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var
    endT.fst, Arg.var dimEnd, ())) fun cNe => .jnz (Arg.var cNe.fst) (.ret (Arg.imm 0, ())) (.call
    (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes" (Arg.var dimPtr,
    Arg.var dimLenBv, Arg.var lratPtr, Arg.var lratLenBv, Arg.var scr, Arg.var swBv, ()) fun rT =>
    .group (sig := [[i64]]) (fun _ => Blocks.cons (fun rc => .ret (Arg.var rc.fst, ())) Blocks.nil)
    fun Js => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rT.fst, Arg.imm 1, ())) fun
    cEq => .jnz (Arg.var cEq.fst) (.jump Js.fst (Arg.imm 1, ())) (.jump Js.fst (Arg.imm 0, ()))))
    mL := by
  have hret0L : Q (0#64, ()) mL := hQ 0#64 mL (Or.inl rfl) hmWorkL (fun h => absurd h (by decide))
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSkip
  refine ⟨dimPtr, dimBytes, curIdx, _, hdimFit, hcurLe, rfl, hdimEndEq, hmSkip,
    fun endIdx _ hendLe hskipEnd => ?_⟩
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact hret0L) (fun hendEqB => ?_)
  have hendIdx : endIdx = dimBytes.length := by
    have heq : dimPtr + BitVec.ofNat 64 endIdx = dimEnd :=
      bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hendEqB; exact hendEqB)
    rw [hdimEndEq] at heq; have hn := congrArg BitVec.toNat heq
    rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)] at hn; omega
  subst hendIdx
  have hparseDim : parseDimacs dimBytes = some cnfAcc := by
    unfold parseDimacs; simp only [hphDim, Bind.bind, Option.bind]
    rw [hpcInv, parseClauses_zero_of_empty (by rw [← hskipEnd, List.drop_length])]
  let RworkRest : Mem 64 → Prop := bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
      wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
      bytes in0Ptr in0 ⋆ F
  have hmUnpL : (region scr remScr ⋆ bytes certPtr cert ⋆ RworkRest) mL := by
    have h1 := hmWorkL; rw [cpcWorkAt_eq, ← hscrEq] at h1
    exact sep_cast h1 (by dsimp [RworkRest]; ac_rfl)
  have hspSw := region_split_eq (a := scr) (n1 := swBv.toNat) (n2 := remScr - swBv.toNat)
    (n := remScr) (by omega) (by omega)
  obtain ⟨Fdl, hsplitDL⟩ := bytes_split_two_disjoint_loc certPtr cert (c.header.layout.auxOff +
    dimOff) dimLen (c.header.layout.auxOff + lratOff) lratLen hdimBnd hlratBnd
    (by rcases hdisjDL with h | h <;> first | (left; omega) | (right; omega)) (by omega)
  rw [← hdimPtrEq, ← hlratPtrEq, ← hdimBytesDef, ← hlratBytesDef] at hsplitDL
  have hmLratCall : ((Eq (dimBytes.At dimPtr) ⋆ Eq (lratBytes.At lratPtr) ⋆ region scr swBv.toNat)
      ⋆ (Fdl ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆ RworkRest)) mL :=
      by
    rw [hspSw, hsplitDL] at hmUnpL; exact sep_cast hmUnpL (by dsimp [bytes]; ac_rfl)
  have hargsLrat : (dimPtr, dimLenBv, lratPtr, lratLenBv, scr, swBv, ()) = (dimPtr, BitVec.ofNat 64
      dimBytes.length, lratPtr, BitVec.ofNat 64 lratBytes.length, scr, BitVec.ofNat 64 swBv.toNat,
      ()) := by
    rw [hdimLenBv, hlratLenBv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hLrat
  refine ⟨dimPtr, lratPtr, scr, dimBytes, lratBytes, swBv.toNat, _,
    hargsLrat, hdimFit, hlratFit, by omega, hmLratCall, fun rL mF hrLDef hmF => ?_⟩
  have hmWorkF : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mF :=
    by
      have h1 : ((region scr swBv.toNat ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr -
          swBv.toNat)) ⋆ (bytes dimPtr dimBytes ⋆ bytes lratPtr lratBytes ⋆ Fdl) ⋆ RworkRest) mF :=
        sep_cast hmF (by dsimp [bytes]; ac_rfl)
      rw [← hspSw, ← hsplitDL] at h1; rw [cpcWorkAt_eq, ← hscrEq]
      exact sep_cast h1 (by dsimp [RworkRest]; ac_rfl)
  dsimp only; c0_hstraight; refine wp_join_state (fun rc : BitVec 64 => (rc, ()))
    (fun rc m' => m' = mF ∧ (rc = 0#64 ∨ rc = 1#64) ∧
      (rc = 1#64 → RawSubLratStepOk p c s premTerms))
    (fun _ rc m' ⟨hm', h01, hok⟩ => by
      subst m'; simp only [Blocks.get, wp]; exact hQ rc mF h01 hmWorkF hok)
    (fun Jret hJret => ?_)
  refine wp_jnz_split'
    (fun hrL1B => by
      c0_hfast_nogrp_nobound
      have hrL1 : rL = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrL1B; exact hrL1B)
      have hrunTrue : runLratCheckBytes dimBytes lratBytes swBv.toNat = true := by
        rw [hrLDef] at hrL1; cases h : runLratCheckBytes dimBytes lratBytes swBv.toNat
        · rw [h] at hrL1; exact absurd hrL1 (by decide)
        · rfl
      obtain ⟨cnf', hparse', hunsat'⟩ := runLratCheckBytes_sound hrunTrue
      obtain rfl : cnfAcc = cnf' := Option.some.inj (hparseDim.symm.trans hparse')
      exact hJret 1#64 mF ⟨rfl, Or.inr rfl, fun _ =>
        ⟨⟨lmOff, nLits, dimOff, dimLen, lratOff, lratLen⟩, litMap, cnfAcc, hsubArgs, hdecLm,
          hLmValid, by rw [hdimAuxEq]; exact hparseDim, hunsat', hcnfEnt⟩⟩)
    (fun _ => by
      c0_hfast_nogrp_nobound; exact hJret 0#64 mF ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
private theorem wp_lrat_clause_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {mH : Mem 64} (p : Prob)
    (c : Cert) (premTerms : List TermId) (litMap : Array LitMapEntry) (hParseCl : Γ.Has
    "cpc_lrat_parse_clause" cpcLratParseClauseSpec) {certPtr dimPtr dimEnd mvBv ncBv scr outPtr
    infoPtr clBufPtr clCapBv nLitsBv cur0Bv : BitVec 64} {o0 o1 i0 i1 i2 : BitVec 64} {clWs0 : List
    (BitVec 64)} {cert dimBytes rest0 : List UInt8} {mv nc clCap : Nat} {RdimRest RemScr Rfix : Mem
    64 → Prop} {kPrem : Tup Cont [[i64, i64]] → Tup Val [i64, i64] → Val i64 → Val i64 → Expr Val
    Cont [i64]} {kTail : Tup Val [i64, i64] → Expr Val Cont [i64]} (hcertDimEq : bytes certPtr cert
    = (bytes dimPtr dimBytes ⋆ RdimRest)) (houtEq : outPtr = scr + 80#64) (hinfoEq : infoPtr = scr
    + 96#64) (hclBufEq : clBufPtr = scr + 128#64) (hdimEndEq : dimEnd = dimPtr + BitVec.ofNat 64
    dimBytes.length) (hdimFit : dimPtr.toNat + dimBytes.length < 2 ^ 64) (hcur0Eq : cur0Bv = dimPtr
    + BitVec.ofNat 64 (dimBytes.length - rest0.length)) (hrest0Eq : rest0 = dimBytes.drop
    (dimBytes.length - rest0.length)) (hrest0Le : rest0.length ≤ dimBytes.length) (hmvNat :
    mvBv.toNat = mv) (hmvB : mv < dimacsBound) (hncNat : ncBv.toNat = nc) (_hncB : nc <
    dimacsBound) (hcapNat : clCapBv.toNat = clCap) (hcl0L : clWs0.length = clCap) (hclBufFit :
    clBufPtr.toNat + 8 * clCap < 2 ^ 64) (houtPtrFit : outPtr.toNat + 16 < 2 ^ 64) (hmReg80 :
    (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0, o1] ⋆ array (t :=
    i64) (scr + 96#64) [i0, i1, i2] ⋆ array (t := i64) (scr + 128#64) clWs0 ⋆ RemScr ⋆ Rfix) mH)
    (hret0All : ∀ o0' o1' i0' i1' i2' clWs' m', clWs'.length = clCap → (region scr 80 ⋆ bytes
    certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0', o1'] ⋆ array (t := i64) (scr + 96#64) [i0',
    i1', i2'] ⋆ array (t := i64) (scr + 128#64) clWs' ⋆ RemScr ⋆ Rfix) m' → Q (0#64, ()) m')
    (hkPrem : ∀ (Js : Tup Cont [[i64, i64]]) (curIdx : Nat) (ciBv : BitVec 64) (nClNat nxtIdx :
    Nat) (cl : CNF.Clause Nat) (o0p o1p : BitVec 64) (clWsP : List (BitVec 64)) (mI3 : Mem 64),
    ciBv.toNat < nc → nClNat ≤ clWsP.length → o0p.toNat = nClNat → o1p = dimPtr + BitVec.ofNat 64
    nxtIdx → clWsP.length = clCap → cl.literals = (clWsP.take nClNat).map decodeLratClCode →
    (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0p, o1p] ⋆ array (t :=
    i64) (scr + 96#64) [scr + 128#64, o0p, nLitsBv] ⋆ array (t := i64) (scr + 128#64) clWsP ⋆
    RemScr ⋆ Rfix) mI3 → ((∃ ftid ∈ premTerms, DagFormulaEntailsClause ⟨p, c⟩ litMap cl.literals
    ftid.toNat) → Js.fst (o1p, ciBv + 1#64, ()) mI3) → wp Γ Q X (kPrem Js (dimPtr + BitVec.ofNat 64
    curIdx, ciBv, ()) o0p o1p) mI3) (hkTail : ∀ (curIdx : Nat) (ciBv : BitVec 64) (cnfAcc : CNF
    Nat) (o0c o1c i0c i1c i2c : BitVec 64) (clWsC : List (BitVec 64)) (mL : Mem 64), curIdx ≤
    dimBytes.length → clWsC.length = clCap → parseClauses mv nc CNF.empty rest0 = parseClauses mv 0
    cnfAcc (dimBytes.drop curIdx) → (∀ cl ∈ cnfAcc.clauses.toList, ∃ ftid ∈ premTerms,
    DagFormulaEntailsClause ⟨p, c⟩ litMap cl.literals ftid.toNat) → (region scr 80 ⋆ bytes certPtr
    cert ⋆ array (t := i64) (scr + 80#64) [o0c, o1c] ⋆ array (t := i64) (scr + 96#64) [i0c, i1c,
    i2c] ⋆ array (t := i64) (scr + 128#64) clWsC ⋆ RemScr ⋆ Rfix) mL → wp Γ Q X (kTail (dimPtr +
    BitVec.ofNat 64 curIdx, ciBv, ())) mL) : wp Γ Q X (.group (sig := [[i64, i64]]) (fun Js =>
    Blocks.cons (fun ccT => .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var ccT.snd.fst,
    Arg.var ncBv, ())) fun cCi => .jnz (Arg.var cCi.fst) (.call (as := [i64, i64, i64, i64, i64,
    i64]) (bs := [i64]) "cpc_lrat_parse_clause" (Arg.var ccT.fst, Arg.var dimEnd, Arg.var mvBv,
    Arg.var clBufPtr, Arg.var clCapBv, Arg.var outPtr, ()) fun rcT => .let_ (Op.mk (.cmp .eq i64
    .bool (by decide)) (Arg.var rcT.fst, Arg.imm 0, ())) fun cRc0 => .jnz (Arg.var cRc0.fst) (.ret
    (Arg.imm 0, ())) (.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun i0s => .let_ (Op.mk (.mul
    i64) (Arg.var i0s.fst, Arg.imm 8, ())) fun o0m => .let_ (Op.mk (.add i64) (Arg.var outPtr,
    Arg.var o0m.fst, ())) fun p0a => .load i64 (Arg.var p0a.fst) fun ldN => .let_ (Op.mk (.sext 32
    64) (Arg.imm 1, ())) fun i1s => .let_ (Op.mk (.mul i64) (Arg.var i1s.fst, Arg.imm 8, ())) fun
    o1m => .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var o1m.fst, ())) fun p1a => .load i64
    (Arg.var p1a.fst) fun ldNxt => .let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) fun s0s => .let_
    (Op.mk (.mul i64) (Arg.var s0s.fst, Arg.imm 8, ())) fun s0m => .let_ (Op.mk (.add i64) (Arg.var
    infoPtr, Arg.var s0m.fst, ())) fun sp0 => .store (t := i64) (Arg.var clBufPtr) (Arg.var
    sp0.fst) (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun s1s => .let_ (Op.mk (.mul i64)
    (Arg.var s1s.fst, Arg.imm 8, ())) fun s1m => .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var
    s1m.fst, ())) fun sp1 => .store (t := i64) (Arg.var ldN) (Arg.var sp1.fst) (.let_ (Op.mk (.sext
    32 64) (Arg.imm 2, ())) fun s2s => .let_ (Op.mk (.mul i64) (Arg.var s2s.fst, Arg.imm 8, ()))
    fun s2m => .let_ (Op.mk (.add i64) (Arg.var infoPtr, Arg.var s2m.fst, ())) fun sp2 => .store (t
    := i64) (Arg.var nLitsBv) (Arg.var sp2.fst) (kPrem Js ccT ldN ldNxt))))) (kTail ccT))
    Blocks.nil) (fun Js => .jump Js.fst (Arg.var cur0Bv, Arg.imm 0, ()))) mH := by
  subst houtEq; subst hinfoEq; subst hclBufEq; let d : DagView := ⟨p, c⟩
  refine wp_loop_inv (ts := [i64, i64]) (fun (curBv, ciBv, ()) mL => ciBv.toNat ≤ nc ∧ ∃ (curIdx :
    Nat) (cnfAcc : CNF Nat) (o0c o1c i0c i1c i2c : BitVec 64) (clWsC : List (BitVec 64)), curIdx ≤
    dimBytes.length ∧ curBv = dimPtr + BitVec.ofNat 64 curIdx ∧ clWsC.length = clCap ∧ parseClauses
    mv nc CNF.empty rest0 = parseClauses mv (nc - ciBv.toNat) cnfAcc (dimBytes.drop curIdx) ∧ (∀ cl
    ∈ cnfAcc.clauses.toList, ∃ ftid ∈ premTerms, DagFormulaEntailsClause d litMap cl.literals
    ftid.toNat) ∧
        (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0c, o1c] ⋆
          array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆
          array (t := i64) (scr + 128#64) clWsC ⋆ RemScr ⋆ Rfix) mL)
    (fun (_, ciBv, ()) _ => nc - ciBv.toNat)
    (fun Jci hJci => by
      c0_hfast_nogrp_nobound; exact hJci (cur0Bv, 0#64, ()) mH
        ⟨Nat.zero_le _, dimBytes.length - rest0.length, CNF.empty, o0, o1, i0, i1, i2, clWs0,
          by omega, hcur0Eq, hcl0L, by simp [← hrest0Eq],
          fun _ hmem => by simp [CNF.empty] at hmem, hmReg80⟩)
    (fun Jci (curBv, ciBv, ()) mL
      ⟨hciLe, curIdx, cnfAcc, o0c, o1c, i0c, i1c, i2c, clWsC,
       hcurLe, hcurEq, hclCL, hpcInv, hcnfEnt, hmL⟩ ihCi => ?_)
  subst hcurEq; c0_hstraight; refine wp_jnz_split' (fun hciLtB => ?_) (fun hciGeB => ?_)
  · have hciLt : ciBv.toNat < nc := by
      have h : ciBv.toNat < ncBv.toNat := by
        dsimp [Arg.val] at hciLtB; simpa [BitVec.ult] using hciLtB
      rwa [hncNat] at h
    have hmParseCl : (bytes dimPtr dimBytes ⋆ array (t := i64) (scr + 128#64) clWsC ⋆ array (t :=
        i64) (scr + 80#64) [o0c, o1c] ⋆ (RdimRest ⋆ region scr 80 ⋆ array (t := i64) (scr + 96#64)
        [i0c, i1c, i2c] ⋆ RemScr ⋆ Rfix)) mL := by
      have h1 := hmL; rw [hcertDimEq] at h1; exact sep_cast h1 (by ac_rfl)
    try c0_hstraight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hParseCl
    refine ⟨dimPtr, dimBytes, curIdx, clWsC, o0c, o1c, _,
      hdimFit, hcurLe, rfl, hdimEndEq, by rw [hcapNat, hclCL],
      by rwa [hclCL], houtPtrFit, by rw [hmvNat]; exact hmvB, hmParseCl,
      fun rcP o0p o1p clWsP mP h01P hclPL hmP hparseOk => ?_⟩
    have hmPFull : (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0p, o1p]
        ⋆ array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆ array (t := i64) (scr + 128#64) clWsP ⋆
        RemScr ⋆ Rfix) mP := by
      rw [hcertDimEq]; exact sep_cast hmP (by ac_rfl)
    c0_hstraight; refine wp_jnz_split'
      (fun _ => by
        c0_hfast_nogrp_nobound; exact hret0All _ _ _ _ _ _ mP (hclPL.trans hclCL) hmPFull)
      (fun hrcPNeB => ?_)
    obtain ⟨nClNat, nxtIdx, cl, _, hnxtLe, hnClLeP, ho0p, ho1p, hparseCl, hclLits⟩ :=
      hparseOk (h01P.resolve_left
        (of_decide_eq_false (by dsimp [Arg.val] at hrcPNeB; exact hrcPNeB)))
    rw [hmvNat] at hparseCl; have hmOutP : (array (t := i64) (scr + 80#64) [o0p, o1p] ⋆
        (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆
         array (t := i64) (scr + 128#64) clWsP ⋆ RemScr ⋆ Rfix)) mP := sep_cast hmPFull (by ac_rfl)
    try c0_hstraight
    refine lrat_wp_load_array_u64 (scr + 80#64) 0 (by simp) hmOutP (by dsimp [Arg.val]; simp) ?_
    try c0_hstraight
    refine lrat_wp_load_array_u64 (scr + 80#64) 1 (by simp) hmOutP (by dsimp [Arg.val]; rfl) ?_
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
    have hmInfoP : (array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆
        (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0p, o1p] ⋆
         array (t := i64) (scr + 128#64) clWsP ⋆ RemScr ⋆ Rfix)) mP := sep_cast hmPFull (by ac_rfl)
    (try c0_hstraight); refine lrat_wp_store_array_u64 (scr + 96#64) 0 (by simp) hmInfoP
      (by dsimp [Arg.val]; simp) fun mI1 hmI1 => ?_
    (try c0_hstraight); refine lrat_wp_store_array_u64 (scr + 96#64) 1 (by simp) hmI1
      (by dsimp [Arg.val]; rfl) fun mI2 hmI2 => ?_
    (try c0_hstraight); refine lrat_wp_store_array_u64 (scr + 96#64) 2 (by simp) hmI2
      (by dsimp [Arg.val]; rfl) fun mI3 hmI3 => ?_
    dsimp only [List.set_cons_zero, List.set_cons_succ] at hmI3
    have hnClBvNat : o0p.toNat = nClNat := (by rw [ho0p, bv64_ofNat_toNat_of_lt (by omega)])
    have hmI3Full : (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0p, o1p]
        ⋆ array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLitsBv] ⋆ array (t := i64) (scr +
        128#64) clWsP ⋆ RemScr ⋆ Rfix) mI3 := sep_cast hmI3 (by ac_rfl)
    refine hkPrem (Jci, ()) curIdx ciBv nClNat nxtIdx cl o0p o1p clWsP mI3
      hciLt hnClLeP hnClBvNat ho1p (hclPL.trans hclCL) hclLits hmI3Full fun hentCl => ?_
    have hci1 : (ciBv + 1#64).toNat = ciBv.toNat + 1 := by
      rw [bv64_add_toNat (by rw [show (1#64).toNat = 1 from rfl]; omega)]; rfl
    refine ihCi (o1p, ciBv + 1#64, ()) mI3 (by dsimp only; rw [hci1]; omega)
      ⟨by omega, nxtIdx, cnfAcc.add cl, o0p, o1p, scr + 128#64, o0p, nLitsBv, clWsP,
        hnxtLe, ho1p, hclPL.trans hclCL, ?_, ?_, hmI3Full⟩
    · rw [hpcInv, show nc - ciBv.toNat = (nc - (ciBv.toNat + 1)) + 1 by omega,
        hci1, parseClauses_succ_of_parseClause hparseCl]
    · intro cl' hcl'; rw [cnf_add_clauses_toList, List.mem_append, List.mem_singleton] at hcl'
      rcases hcl' with hprev | rfl
      · exact hcnfEnt cl' hprev
      · exact hentCl
  · have hciEqNc : ciBv.toNat = nc := by
      have h : ¬ ciBv.toNat < ncBv.toNat := by
        dsimp [Arg.val] at hciGeB; simpa [BitVec.ult] using hciGeB
      rw [hncNat] at h; omega
    rw [hciEqNc, Nat.sub_self] at hpcInv
    exact hkTail curIdx ciBv cnfAcc o0c o1c i0c i1c i2c clWsC mL hcurLe hclCL hpcInv hcnfEnt hmL
private theorem lrat_sub_step_props {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr
    workLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p
      rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
    RawDagFramed true in0Ptr in0 certPtr cert ∧ RawCertFramed cert ∧
    c.header = (certHdrAt cert).toWire ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
    ws.state =
      mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c ws.state.cur_depth ∧
    (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 ∧ allNodes.size = (⟨p, c⟩ : DagView).nNodes ∧
    (∀ nid (_h : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) ∧
    (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat ∧
    stepIdx ≤ ws.fact.length ∧ c.aux.length = c.header.auxBytes.toNat ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    (cert.drop c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux ∧
    s.prems.size = s.header.nPrem.toNat ∧ s.args.size = s.header.nArg.toNat ∧
    c.header.layout.stepOff % 4 = 0 ∧
    c.header.layout.stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
    pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
    (∀ j (hj : j < s.prems.size), s.prems[j] =
      UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos + 4 + j))) ∧
    (∀ j (hj : j < s.args.size), s.args[j] =
      UInt32.ofNat (u32AtBytes cert
        (c.header.layout.stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j))) ∧
    (((stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).opc_flags >>> 16) = 0#32 ↔
      s.header.flags = stepFlagNone) ∧
    s.header.nPrem = UInt32.ofBitVec (stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).n_prem ∧
    s.header.nArg = UInt32.ofBitVec (stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).n_arg ∧
    rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧ ws.state.work_len = workLen ∧
    ws.state.fact_off =
      BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).factOff ∧
    ws.state.scratch_off =
      BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ∧
    ws.state.total_nodes = BitVec.ofNat 32 (⟨p, c⟩ : DagView).nNodes ∧
    (certHdrAt cert).aux_bytes = c.header.auxBytes.toBitVec ∧
    rawResolvePrems? stepIdx (decodeRawFacts ws.fact stepIdx) s.prems.toList = some premTerms := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, _, _,
    _, hstepLt, hsAt, hposEnc, _, _, hresPrems⟩
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, _,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdc : decodeCert cert = some c := hctx.2.2.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have htotND32 : d.nNodes < 2 ^ 32 := (by dsimp [d, DagView.nNodes]; rw [hnP, hnC]; exact htotN32)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32; dsimp only at hwp
  have hscrLeWl : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hnStepsLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  rcases cert_aux_eq_drop_take hdc with ⟨hauxLen, hauxEndBnd, hauxEq⟩
  have hstepLtA : stepIdx < c.steps.size := by
    have := (cert_all_section_drops hdc).1; unfold Cert.WellFramed Cert.wellFramedB at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this; omega
  have hdropSteps : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := (by simpa using hstepLtA)
    have hsGet : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hsGet, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdropSteps] at hposEnc; rcases cert_step_at_pos_of_decodeCert hdc hdropSteps hposEnc with
    ⟨_, _, hpremSz, hargSz, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremsAt, hargsAt, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, hflZeroIff, _, hnpEq, hnaEq⟩
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC]
  refine ⟨hctx, hdag, hcf, hcHdr, hcertFit, hworkFit, hstEq, htotND32, haNodesSz, hnodePack,
    hscrLeWl, hnStepsLeFact, hauxLen, hauxEndBnd, hauxEq, hpremSz, hargSz, hstep4, hstepBnd,
    hnextLe, hpremsAt, hargsAt, hflZeroIff, hnpEq, hnaEq, hnodeBoundEq, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    ?_, congrArg (UInt32.toBitVec ∘ CertHeader.auxBytes) hcHdr.symm, hresPrems⟩
  rw [hstEq]; dsimp only [mkExpectedCpcState, d, DagView.nNodes]; rw [hnP, hnC]
private theorem lrat_aidx_val {npBv : BitVec 32} {nPrem : UInt32}
    (hnp : nPrem = UInt32.ofBitVec npBv) {k : Nat} (hk : k < 6) :
    ((4#64 + BitVec.setWidth 64 npBv) + BitVec.ofNat 64 k).toNat = 4 + nPrem.toNat + k := by
  have hnpLt := npBv.isLt; have hnLt : nPrem.toNat < 2 ^ 32 := nPrem.toNat_lt
  have h1 : (4#64 + BitVec.setWidth 64 npBv).toNat = 4 + nPrem.toNat := by
    rw [bv64_add_toNat (by rw [show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat]; omega),
      show (4#64).toNat = 4 from rfl, bv32_setWidth64_toNat, hnp]; rfl
  rw [bv64_add_toNat (by rw [h1, bv64_ofNat_toNat_of_lt (by omega)]; omega),
    h1, bv64_ofNat_toNat_of_lt (by omega)]
private theorem lrat_u32_add_le {x y z : UInt32}
    (h : (BitVec.setWidth 64 x.toBitVec + BitVec.setWidth 64 y.toBitVec).ule
      (BitVec.setWidth 64 z.toBitVec) = true) : x.toNat + y.toNat ≤ z.toNat := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  rw [BitVec.ule, decide_eq_true_eq, bv64_add_toNat (by
      rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; change x.toNat + y.toNat < 2 ^ 64; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h; exact h
private theorem lrat_sub_arg_bounds {a0 a1 a2 a3 a4 a5 auxB : UInt32}
    (h1 : (0x04000000#64 : BitVec 64).ult (BitVec.setWidth 64 a1.toBitVec) = false)
    (h2 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a0.toBitVec) = false)
    (h3 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a0.toBitVec).ult
      ((BitVec.setWidth 64 a1.toBitVec) <<< (OfNat.ofNat 3 : Nat)) = false)
    (h4 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a2.toBitVec) = false)
    (h5 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a2.toBitVec).ult
      (BitVec.setWidth 64 a3.toBitVec) = false)
    (h6 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a4.toBitVec) = false)
    (h7 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a4.toBitVec).ult
      (BitVec.setWidth 64 a5.toBitVec) = false) :
    a1.toNat ≤ 0x04000000 ∧ a0.toNat ≤ auxB.toNat ∧ 8 * a1.toNat ≤ auxB.toNat - a0.toNat ∧
    a2.toNat ≤ auxB.toNat ∧ a3.toNat ≤ auxB.toNat - a2.toNat ∧ a4.toNat ≤ auxB.toNat ∧
    a5.toNat ≤ auxB.toNat - a4.toNat := by
  have le_ {x y : UInt32} (h : (BitVec.setWidth 64 y.toBitVec).ult
      (BitVec.setWidth 64 x.toBitVec) = false) : x.toNat ≤ y.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    exact Nat.le_of_not_lt h
  have subLe {x y z : UInt32} (hxy : x.toNat ≤ y.toNat)
      (h : (BitVec.setWidth 64 y.toBitVec - BitVec.setWidth 64 x.toBitVec).ult
        (BitVec.setWidth 64 z.toBitVec) = false) : z.toNat ≤ y.toNat - x.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact hxy)),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at h
    exact Nat.le_of_not_lt h
  have ha0 := le_ h2; have ha2 := le_ h4; have ha4 := le_ h6
  have ha1 : a1.toNat ≤ 0x04000000 := by
    rw [BitVec.ult, decide_eq_false_iff_not, bv32_setWidth64_toNat,
      show (0x04000000#64 : BitVec 64).toNat = 0x04000000 from rfl] at h1
    exact Nat.le_of_not_lt h1
  have hlm : 8 * a1.toNat ≤ auxB.toNat - a0.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact ha0)),
      BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
      bv32_setWidth64_toNat, Nat.shiftLeft_eq] at h3
    change ¬ auxB.toNat - a0.toNat < a1.toNat * 8 % 2 ^ 64 at h3
    rw [Nat.mod_eq_of_lt (by omega)] at h3; omega
  exact ⟨ha1, ha0, hlm, ha2, subLe ha2 h5, ha4, subLe ha4 h7⟩
private theorem lrat_carve_dims {certPtr workPtr dimPtr dimEnd lratPtr scr : BitVec 64}
    {cert : List UInt8} {c : Cert} {a2 a3 a4 a5 : UInt32} {scrOff workLen remScr : Nat}
    (hdp0 : dimPtr =
      certPtr + BitVec.ofNat 64 c.header.layout.auxOff + BitVec.setWidth 64 a2.toBitVec)
    (hde0 : dimEnd = dimPtr + BitVec.setWidth 64 a3.toBitVec)
    (hlp0 : lratPtr =
      certPtr + BitVec.ofNat 64 c.header.layout.auxOff + BitVec.setWidth 64 a4.toBitVec)
    (hsp0 : scr = workPtr + BitVec.ofNat 64 scrOff)
    (hsw32 : ∀ u : UInt32, BitVec.setWidth 64 u.toBitVec = BitVec.ofNat 64 u.toNat)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxEq : (cert.drop c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux)
    (hauxEnd : c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length)
    (hdO : a2.toNat ≤ c.header.auxBytes.toNat) (hdL : a3.toNat ≤ c.header.auxBytes.toNat - a2.toNat)
    (hlO : a4.toNat ≤ c.header.auxBytes.toNat) (hlL : a5.toNat ≤ c.header.auxBytes.toNat - a4.toNat)
    (hworkFit : workPtr.toNat + workLen < 2 ^ 64) (hscrLe : scrOff ≤ workLen)
    (hrem : remScr = workLen - scrOff) :
    let auxOff := c.header.layout.auxOff
    let dimBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
    let lratBytes := sliceBytes cert (auxOff + a4.toNat) a5.toNat
    dimBytes.length = a3.toNat ∧ lratBytes.length = a5.toNat ∧
    sliceBytes c.aux a2.toNat a3.toNat = dimBytes ∧
    dimPtr = certPtr + BitVec.ofNat 64 (auxOff + a2.toNat) ∧
    lratPtr = certPtr + BitVec.ofNat 64 (auxOff + a4.toNat) ∧
    dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length ∧
    dimPtr.toNat + dimBytes.length < 2 ^ 64 ∧ lratPtr.toNat + lratBytes.length < 2 ^ 64 ∧
    scr.toNat + remScr < 2 ^ 64 := by
  intro auxOff dimBytes lratBytes
  have hdl : dimBytes.length = a3.toNat := List.length_take_of_le (by simp; omega)
  have hll : lratBytes.length = a5.toNat := List.length_take_of_le (by simp; omega)
  have hdAux : sliceBytes c.aux a2.toNat a3.toNat = dimBytes := by
    rw [← hauxEq]; dsimp only [dimBytes, sliceBytes]
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hdp : dimPtr = certPtr + BitVec.ofNat 64 (auxOff + a2.toNat) := by
    rw [hdp0, hsw32, ptr_add_ofNat_assoc]
  have hlp : lratPtr = certPtr + BitVec.ofNat 64 (auxOff + a4.toNat) := by
    rw [hlp0, hsw32, ptr_add_ofNat_assoc]
  have hde : dimEnd = dimPtr + BitVec.ofNat 64 dimBytes.length := by rw [hde0, hsw32, hdl]
  have hdf : dimPtr.toNat + dimBytes.length < 2 ^ 64 := by
    rw [hdp, hdl, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hlf : lratPtr.toNat + lratBytes.length < 2 ^ 64 := by
    rw [hlp, hll, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  have hsf : scr.toNat + remScr < 2 ^ 64 := by
    rw [hsp0, hrem, bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]; omega
  exact ⟨hdl, hll, hdAux, hdp, hlp, hde, hdf, hlf, hsf⟩
private theorem lrat_hdr_unpack_props {scr swBv : BitVec 64} {remScr mv nc : Nat}
    (hge : 256 ≤ swBv.toNat) (hswLe : swBv.toNat ≤ remScr) (hsf : scr.toNat + remScr < 2 ^ 64)
    (hmvB : mv < dimacsBound) (hncB : nc < dimacsBound) :
    ((swBv - (128 : Val i64)) >>> (OfNat.ofNat 3 : Nat)).toNat = (swBv.toNat - 128) / 8 ∧
    (BitVec.ofNat 64 mv).toNat = mv ∧ (BitVec.ofNat 64 nc).toNat = nc ∧
    (scr + 128#64).toNat + 8 * ((swBv.toNat - 128) / 8) < 2 ^ 64 ∧
    (scr + 80#64).toNat + 16 < 2 ^ 64 ∧ (scr + 96#64).toNat + 24 < 2 ^ 64 := by
  have hcap : ((swBv - (128 : Val i64)) >>> (OfNat.ofNat 3 : Nat)).toNat = (swBv.toNat - 128) / 8 :=
    by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [show (128 : Val i64).toNat = 128 from rfl]; omega)),
        show (128 : Val i64).toNat = 128 from rfl]
  have hmv : (BitVec.ofNat 64 mv).toNat = mv :=
    bv64_ofNat_toNat_of_lt (by unfold dimacsBound at hmvB; omega)
  have hnc : (BitVec.ofNat 64 nc).toNat = nc :=
    bv64_ofNat_toNat_of_lt (by unfold dimacsBound at hncB; omega)
  have hcb : (scr + 128#64).toNat + 8 * ((swBv.toNat - 128) / 8) < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (128#64).toNat = 128 from rfl]; omega),
      show (128#64).toNat = 128 from rfl]; omega
  have hop : (scr + 80#64).toNat + 16 < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (80#64).toNat = 80 from rfl]; omega),
      show (80#64).toNat = 80 from rfl]; omega
  have hip : (scr + 96#64).toNat + 24 < 2 ^ 64 := by
    rw [bv64_add_toNat (by rw [show (96#64).toNat = 96 from rfl]; omega),
      show (96#64).toNat = 96 from rfl]; omega
  exact ⟨hcap, hmv, hnc, hcb, hop, hip⟩
public theorem cpc_check_sub_lrat_wp (Γ : Env) (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) (hHdr : Γ.Has "lb_parse_dimacs_header"
    lbParseDimacsHeaderSpec) (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec) (hSkip :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec) (hParseCl : Γ.Has
    "cpc_lrat_parse_clause" cpcLratParseClauseSpec) (hEntails : Γ.Has "cpc_lrat_formula_entails_cl"
    cpcLratFormulaEntailsClSpec) : ∀ xs m Q X, cpcCheckSubLratSpec xs m Q X → Func.wp Γ
    cpc_check_sub_lrat_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0,
    cert, p, rom, c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact,
    hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; have hwlLt64 : workLen.toNat < 2 ^ 64 := workLen.isLt
  have hret0 : ∀ m', (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)
      m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hret0M : Q (0#64, ()) m := hret0 m hm
  rcases lrat_sub_step_props hact with ⟨hctx, hdag, hcf, hcHdr, hcertFit, hworkFit, hstEq,
    htotND32, haNodesSz, hnodePack, hscrLeWl, hnStepsLeFact, hauxLen, hauxEndBnd, hauxEq,
    hpremSz, hargSz, hstep4, hstepBnd, hnextLe, hpremsAt, hargsAt, hflZeroIff, hnpEq, hnaEq,
    hnodeBoundEq, hstIn0, hstCert, hstWorkLen, hstFactOff, hstScrOff, hstTotN, hchAuxB, hresPrems⟩
  change wl.scratchOff ≤ workLen.toNat at hscrLeWl
  let auxOff := c.header.layout.auxOff; let stepOff := c.header.layout.stepOff
  let ch := certHdrAt cert; let sh := stepHdrAt cert (stepOff + 4 * pos)
  have hmUnp : (bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
      wl.factOff) ws.fact ⋆ region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆ array (t :=
      i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.markOff) ws.mark ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F) m := by
    have h1 := hm; dsimp only [wl, remScr] at h1 ⊢; rw [cpcWorkAt_eq] at h1
    exact sep_cast h1 (by ac_rfl)
  have hmSt : (bytes workPtr ws.state.toBytes ⋆ (array (t := i32) (workPtr + BitVec.ofNat 64
      wl.factOff) ws.fact ⋆ region (workPtr + BitVec.ofNat 64 wl.scratchOff) remScr ⋆ array (t :=
      i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.markOff) ws.mark ⋆ bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ F)) m :=
    sep_cast hmUnp (by ac_rfl)
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    sep_cast hm (by dsimp only [wl, remScr]; ac_rfl)
  have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) (by omega) (by omega) hmCert
  unfold Func.wp cpc_check_sub_lrat_body; try c0_hstraight
  refine wp_load_state_0 hmSt rfl ?_; try c0_hstraight; rw [hstIn0]
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  try c0_hstraight; rw [hstCert]; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert, ?_⟩; dsimp only; rw [← hcHdr]; try c0_hstraight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl)
    (CpcCertHdr.toBytes_length ch) (by decide) (CpcCertHdr.slice_aux_bytes ch) ?_; rw [hchAuxB]
  (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight); refine wp_load_bytes_zero rfl (by decide) hmSh hstepPtr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight); refine wp_load_bytes_off 8 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  (try c0_hstraight); refine wp_load_bytes_off 12 rfl (by decide) hmSh (by rw [hstepPtr]; rfl)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  c0_hstraight; jzr_ hret0M; c0_hstraight; jzr hret0M, hflEqB; c0_hstraight; jzr hret0M, hnaEqB
  have hsFlags0 : s.header.flags = stepFlagNone :=
    hflZeroIff.mp (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hflEqB; exact hflEqB))
  have hna6 : sh.n_arg = 6#32 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hnaEqB; exact hnaEqB)
  have hsNa6 : s.args.size = 6 := (by rw [hargSz, hnaEq, hna6]; rfl)
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr]; congr 2; omega
  have haidxVal : ∀ k < 6, ((4#64 + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat = 4 +
      s.header.nPrem.toNat + k := fun k hk => lrat_aidx_val hnpEq hk
  have readArg : ∀ (k : Nat) (hk : k < 6) {aIdx : Arg Val i64} {cont : Tup Val [i32] → Expr Val
      Cont [i64]}, aIdx.val.toNat = 4 + s.header.nPrem.toNat + k → wp Γ Q X (cont ((s.args[k]'(by
      omega)).toBitVec, ())) m → wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
      (Arg.var stepPtr, aIdx, ()) cont) m := fun k hk aIdx cont haIdx hcont => by
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    have : s.header.nArg.toNat = 6 := by rw [hnaEq, hna6]; rfl
    refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, by rw [haIdx]; omega,
      hmCert, ?_⟩; dsimp only
    have heq : BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + aIdx.val.toNat)) =
        (s.args[k]'(by omega)).toBitVec := by
      rw [hargsAt k (by omega), haIdx, show stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k) =
          stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k by omega]; rfl
    rwa [heq]
  (try c0_hstraight); refine readArg 0 (by decide) (by simpa using haidxVal 0 (by decide)) ?_
  (try c0_hstraight); refine readArg 1 (by decide) (haidxVal 1 (by decide)) ?_
  (try c0_hstraight); refine readArg 2 (by decide) (haidxVal 2 (by decide)) ?_
  (try c0_hstraight); refine readArg 3 (by decide) (haidxVal 3 (by decide)) ?_
  (try c0_hstraight); refine readArg 4 (by decide) (haidxVal 4 (by decide)) ?_
  (try c0_hstraight); refine readArg 5 (by decide) (haidxVal 5 (by decide)) ?_; c0_hstraight
  let a0 := s.args[0]'(by omega); let a1 := s.args[1]'(by omega); let a2 := s.args[2]'(by omega)
  let a3 := s.args[3]'(by omega); let a4 := s.args[4]'(by omega); let a5 := s.args[5]'(by omega)
  let args : SubLratArgs := ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat⟩
  have hsubArgs : s.subLratArgs? = some args := by
    unfold StepRec.subLratArgs?; simp [hsNa6, hsFlags0, stepFlagNone, args, a0, a1, a2, a3, a4, a5]
  jzr hret0M, hnlMaxB; c0_hstraight; jzr hret0M, hlmOffB; c0_hstraight; jzr hret0M, hlmLenB
  c0_hstraight; jzr hret0M, hdimOffB; c0_hstraight; jzr hret0M, hdimLenB; c0_hstraight
  jzr hret0M, hlratOffB; c0_hstraight; jzr hret0M, hlratLenB
  obtain ⟨hnlMax, hlmOffLe, hlmLenLe, hdimOffLe, hdimLenLe, hlratOffLe, hlratLenLe⟩ :=
    lrat_sub_arg_bounds (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5)
      (by dsimp [Arg.val] at hnlMaxB; exact hnlMaxB)
      (by dsimp [Arg.val] at hlmOffB; exact hlmOffB) (by dsimp [Arg.val] at hlmLenB; exact hlmLenB)
      (by dsimp [Arg.val] at hdimOffB; exact hdimOffB)
      (by dsimp [Arg.val] at hdimLenB; exact hdimLenB)
      (by dsimp [Arg.val] at hlratOffB; exact hlratOffB)
      (by dsimp [Arg.val] at hlratLenB; exact hlratLenB)
  c0_hstraight; refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ (a2.toNat +
      a3.toNat ≤ a4.toNat ∨ a4.toNat + a5.toNat ≤ a2.toNat)) (fun _ _ m' ⟨hm', hdisjDL⟩ => ?_)
    (fun Jdisj hJdisj => wp_jnz_split' (fun h1B => by
        c0fg; exact hJdisj () m ⟨rfl, Or.inl (lrat_u32_add_le
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h1B; exact h1B))⟩)
      (fun _ => by
        c0_hstraight; exact wp_jnz_split' (fun h2B => by
            c0fg; exact hJdisj () m ⟨rfl, Or.inr (lrat_u32_add_le
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at h2B; exact h2B))⟩)
          (fun _ => by c0fg; exact hret0M)))
  subst m'; try dsimp only [Blocks.get]; try c0_hstraight
  refine wp_load_state_u64 40 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
  rw [hstWorkLen]; try c0_hstraight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  rw [hstScrOff]; c0_hstraight
  have hrawSw : (((workLen - BitVec.ofNat 64 wl.scratchOff) >>> (OfNat.ofNat 3 : Nat)) <<<
      (OfNat.ofNat 3 : Nat)).toNat = (remScr / 8) * 8 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (BitVec.le_def.mpr
        (by rw [bv64_ofNat_toNat_of_lt (by omega)]; exact hscrLeWl)),
      bv64_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    change (remScr / 8) * 8 % 2 ^ 64 = (remScr / 8) * 8; exact Nat.mod_eq_of_lt (by omega)
  refine wp_join_state (fun sw : BitVec 64 => (sw, ())) (fun sw m' => m' = m ∧ sw.toNat ≤ remScr ∧
      sw.toNat ≤ 0x40000000 ∧ sw.toNat % 8 = 0) (fun _ swBv m' ⟨hm', hswLeRem, _, hswMod8⟩ => ?_)
    (fun Jsw hJsw => wp_jnz_split' (fun hgtB => by
        c0fg; have h : (0x40000000#64 : BitVec 64).ult (((workLen - BitVec.ofNat 64 wl.scratchOff)
            >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = true :=
          by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hgtB; exact hgtB
        rw [BitVec.ult, decide_eq_true_eq, hrawSw] at h
        exact hJsw 0x40000000#64 m ⟨rfl, by dsimp [remScr] at h ⊢; omega, Nat.le_refl _, by decide⟩)
      (fun hleB => by
        c0fg; have h : (0x40000000#64 : BitVec 64).ult (((workLen - BitVec.ofNat 64 wl.scratchOff)
            >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = false :=
          by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hleB; exact hleB
        rw [BitVec.ult, decide_eq_false_iff_not, hrawSw] at h
        exact hJsw _ m ⟨rfl, by rw [hrawSw]; omega,
          by rw [hrawSw]; exact Nat.le_of_not_lt h, by rw [hrawSw]; omega⟩))
  subst m'; (try dsimp only [Blocks.get]); c0_hstraight
  refine wp_jnz_split' (fun _ => by c0fg; exact hret0M) (fun hswGeB => ?_)
  have hswGe256 : 256 ≤ swBv.toNat := by
    have h : swBv.ult 256#64 = false := (by dsimp [Arg.val] at hswGeB; exact hswGeB)
    rw [BitVec.ult, decide_eq_false_iff_not] at h; exact Nat.le_of_not_lt h
  have hsw32Eq : ∀ u : UInt32, BitVec.setWidth 64 u.toBitVec = BitVec.ofNat 64 u.toNat := fun u =>
    by
      apply BitVec.eq_of_toNat_eq
      rw [bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt (Nat.lt_trans u.toNat_lt (by decide))]; rfl
  obtain ⟨litMap, hdecLm, hlmSz, hlmGet⟩ :=
    lrat_decodeLitMap?_of_bound (aux := c.aux) (off := a0.toNat) (n := a1.toNat)
      (by rw [hauxLen]; omega)
  let lmPtr : BitVec 64 := (certPtr + BitVec.ofNat 64 auxOff) + BitVec.setWidth 64 a0.toBitVec
  have hlmPtrEq : lmPtr = certPtr + BitVec.ofNat 64 (auxOff + a0.toNat) := by
    dsimp only [lmPtr]; rw [hsw32Eq, ptr_add_ofNat_assoc]
  have hmBufsM : (cpcBufs true in0Ptr in0 certPtr cert ⋆ (CpcWork.At workPtr wl remScr ws ⋆ F)) m :=
    sep_cast hm (by dsimp [cpcBufs, wl, remScr]; ac_rfl); c0_hstraight
  refine lrat_wp_litmap_loop hSpack hAux32 hdag hcertFit hauxEq hnodeBoundEq haNodesSz hnodePack
    hstTotN htotND32 (bv32_setWidth64_toNat _) hnlMax hlmPtrEq
    (by change a0.toNat + 8 * a1.toNat ≤ _; omega) hauxEndBnd hlmSz hlmGet hmSt hmCert hmBufsM
    hret0M fun hLmValid => ?_
  let dimPtr : BitVec 64 := (certPtr + BitVec.ofNat 64 auxOff) + BitVec.setWidth 64 a2.toBitVec
  let dimEnd : BitVec 64 := dimPtr + BitVec.setWidth 64 a3.toBitVec
  let lratPtr : BitVec 64 := (certPtr + BitVec.ofNat 64 auxOff) + BitVec.setWidth 64 a4.toBitVec
  let scr : BitVec 64 := workPtr + BitVec.ofNat 64 wl.scratchOff
  let dimBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
  let lratBytes := sliceBytes cert (auxOff + a4.toNat) a5.toNat
  rcases lrat_carve_dims (dimPtr := dimPtr) (dimEnd := dimEnd) (lratPtr := lratPtr) (scr := scr)
    rfl rfl rfl rfl hsw32Eq hcertFit hauxEq hauxEndBnd hdimOffLe hdimLenLe hlratOffLe hlratLenLe
    hworkFit hscrLeWl rfl with ⟨hdimBLen, hlratBLen, hdimAuxEq, hdimPtrEq, hlratPtrEq, hdimEndEq,
      hdimFit, hlratFit, hscrFit⟩
  try c0_hstraight
  refine wp_load_state_u64 72 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
  rw [hstScrOff]; try c0_hstraight
  let Rfix : Mem 64 → Prop := bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
      wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
      bytes in0Ptr in0 ⋆ F
  obtain ⟨o0, o1, i0, i1, i2, clWs0, RemScr, hcl0L, hmCarv, hUnCarv⟩ :=
    lrat_carve_scratch hswLeRem hswMod8 hswGe256 hscrFit (m := m) (R := bytes certPtr cert ⋆ Rfix)
      (sep_cast hmUnp (by dsimp [Rfix, scr]; ac_rfl))
  have hdimSlice := bytes_slice certPtr cert (auxOff + a2.toNat) a3.toNat (by omega) (by omega)
  let RdimRest : Mem 64 → Prop := bytes certPtr (cert.take (auxOff + a2.toNat)) ⋆ bytes (certPtr +
      BitVec.ofNat 64 (auxOff + a2.toNat + a3.toNat)) (cert.drop (auxOff + a2.toNat + a3.toNat))
  have hcertDimEq : bytes certPtr cert = (bytes dimPtr dimBytes ⋆ RdimRest) := by
    rw [hdimSlice, ← hdimPtrEq]; rfl
  have hmHdrCall : (Eq (dimBytes.At dimPtr) ⋆ region scr 80 ⋆ (RdimRest ⋆ array (t := i64) (scr +
      80#64) [o0, o1] ⋆ array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆ array (t := i64) (scr +
      128#64) clWs0 ⋆ RemScr ⋆ Rfix)) m := by
    rw [hcertDimEq] at hmCarv; exact sep_cast hmCarv (by dsimp [bytes]; ac_rfl)
  have uncarveWork : ∀ o0' o1' i0' i1' i2' clWs' m', clWs'.length = (swBv.toNat - 128) / 8 →
      (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0', o1'] ⋆ array (t :=
      i64) (scr + 96#64) [i0', i1', i2'] ⋆ array (t := i64) (scr + 128#64) clWs' ⋆ RemScr ⋆ Rfix)
      m' → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) m' := by
    intro o0' o1' i0' i1' i2' clWs' m' hL hm'
    have h1 := hUnCarv o0' o1' i0' i1' i2' clWs' m' hL (sep_cast hm' (by ac_rfl))
    dsimp only [wl, remScr]; rw [cpcWorkAt_eq]
    exact sep_cast h1 (by dsimp [Rfix, scr, wl, remScr]; ac_rfl)
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdr
  refine ⟨dimPtr, scr, dimBytes, _, by dsimp only [dimPtr, dimEnd] at hdimEndEq; rw [← hdimEndEq],
    hdimFit, by omega, hmHdrCall, fun rH mH hHdrRes => ?_⟩
  dsimp only; cases hphDim : parseHeader dimBytes with
  | none =>
    rw [hphDim] at hHdrRes; rcases hHdrRes with ⟨rfl, hmH0⟩
    have hmH0' := uncarveWork o0 o1 i0 i1 i2 clWs0 mH hcl0L
      (by rw [hcertDimEq]; exact sep_cast hmH0 (by dsimp [bytes]; ac_rfl))
    c0_hstraight; refine wp_jnz_split' (fun _ => by simp only [wp]; exact hret0 mH hmH0')
      (fun h => by simp [Arg.val] at h)
  | some hdrT =>
    rcases hdrT with ⟨mv, nc, rest0⟩; rw [hphDim] at hHdrRes
    rcases hHdrRes with
      ⟨rfl, hmvB, hncB, hrest0Eq, hrest0Le, w2, w3, w4, w5, w6, w7, w8, hmH1⟩
    rw [word8Array_eq_array64_loc] at hmH1
    let hdrWs : List (BitVec 64) := [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6,
        w7, w8, dimPtr + BitVec.ofNat 64 (dimBytes.length - rest0.length)]
    have hmH1Full : (array (t := i64) scr hdrWs ⋆ (bytes certPtr cert ⋆ array (t := i64) (scr +
        80#64) [o0, o1] ⋆ array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆ array (t := i64) (scr +
        128#64) clWs0 ⋆ RemScr ⋆ Rfix)) mH := by
      rw [hcertDimEq]; exact sep_cast hmH1 (by dsimp [bytes, hdrWs]; ac_rfl)
    c0_hstraight; refine wp_jnz_split' (fun hzB => by simp [Arg.val] at hzB) (fun _ => ?_)
    try c0_hstraight
    refine lrat_wp_load_array_u64 scr 0 (by simp [hdrWs]) hmH1Full
      (by dsimp [Arg.val, scr, wl]; simp) ?_
    try c0_hstraight
    refine lrat_wp_load_array_u64 scr 1 (by simp [hdrWs]) hmH1Full (by dsimp [Arg.val]; rfl) ?_
    try c0_hstraight
    refine lrat_wp_load_array_u64 scr 9 (by simp [hdrWs]) hmH1Full (by dsimp [Arg.val]; rfl) ?_
    dsimp only [hdrWs, List.getElem_cons_zero, List.getElem_cons_succ]
    have hmReg80 : (region scr 80 ⋆ bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0, o1] ⋆
        array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆ array (t := i64) (scr + 128#64) clWs0 ⋆
        RemScr ⋆ Rfix) mH := by
      have hA : (array64 scr hdrWs ⋆ (bytes certPtr cert ⋆ array (t := i64) (scr + 80#64) [o0, o1]
          ⋆ array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆ array (t := i64) (scr + 128#64) clWs0 ⋆
          RemScr ⋆ Rfix)) mH := by
        rw [array64_eq_array_loc]; exact hmH1Full
      have hB := sep_mono (fun _ h => array64_to_region_len (n := 10) rfl (by decide) h) hA
      change (region scr 80 ⋆ _) mH at hB; exact sep_cast hB (by ac_rfl)
    have hret0H : Q (0#64, ()) mH := hret0 mH (uncarveWork o0 o1 i0 i1 i2 clWs0 mH hcl0L hmReg80)
    rcases lrat_hdr_unpack_props hswGe256 hswLeRem hscrFit hmvB hncB with
      ⟨hcapNat, hmvNat, hncNat, hclBufFit, houtPtrFit, hinfoPtrFit⟩
    c0_hstraight; jzr_ hret0H
    have hmStH : (bytes workPtr ws.state.toBytes ⋆ (region scr 80 ⋆ bytes certPtr cert ⋆ array (t
        := i64) (scr + 80#64) [o0, o1] ⋆ array (t := i64) (scr + 96#64) [i0, i1, i2] ⋆ array (t :=
        i64) (scr + 128#64) clWs0 ⋆ RemScr ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff)
        ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t :=
        i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆ bytes in0Ptr in0 ⋆ F)) mH :=
      sep_cast hmReg80 (by dsimp [Rfix]; ac_rfl)
    try c0_hstraight
    refine wp_load_state_u64 48 hmStH (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
    rw [hstFactOff]; c0_hstraight
    let nLitsBv := BitVec.setWidth 64 a1.toBitVec
    have hnLitsBvNat : nLitsBv.toNat = a1.toNat := bv32_setWidth64_toNat _
    refine wp_lrat_clause_loop p c premTerms litMap hParseCl hcertDimEq rfl rfl rfl hdimEndEq
      hdimFit rfl hrest0Eq hrest0Le hmvNat hmvB hncNat hncB hcapNat hcl0L hclBufFit houtPtrFit
      hmReg80 (fun o0' o1' i0' i1' i2' clWs' m' hL hm' => hret0 m' (uncarveWork o0' o1' i0' i1' i2'
      clWs' m' hL hm')) (fun Js _ ciBv nClNat _ cl o0p o1p clWsP mI3 _ hnClLeP hnClBvNat _ hclPL
      hclLits hmI3Full hNext => ?_)
      (fun curIdx _ cnfAcc o0c o1c i0c i1c i2c clWsC mL hcurLe hclCL hpcInv hcnfEnt hmL => ?_)
    · have hmCertI3 : (bytes certPtr cert ⋆ (region scr 80 ⋆ array (t := i64) (scr + 80#64) [o0p,
          o1p] ⋆ array (t := i64) (scr + 96#64) [scr + 128#64, o0p, nLitsBv] ⋆ array (t := i64)
          (scr + 128#64) clWsP ⋆ RemScr ⋆ Rfix)) mI3 := sep_cast hmI3Full (by dsimp [scr]; ac_rfl)
      have hmEntI3 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i64) (scr +
          96#64) [scr + 128#64, o0p, nLitsBv] ⋆ array (t := i64) (scr + 128#64) clWsP ⋆ (region scr
          80 ⋆ array (t := i64) (scr + 80#64) [o0p, o1p] ⋆ RemScr ⋆ array (t := i32) (workPtr +
          BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
          wl.markOff) ws.mark ⋆ F)) mI3 := sep_cast hmI3Full (by dsimp [Rfix, scr]; ac_rfl)
      exact wp_lrat_prem_entails_loop hRd32 hEntails hctx hstEq hstTotN htotND32 hcertFit hstepPtrW
        (by omega) (by rw [hnpEq]; rfl) hpremSz hpremsAt hresPrems hnStepsLeFact hlmPtrEq
        (by rw [hnLitsBvNat]; omega) (by rw [hnLitsBvNat]; exact hdecLm) hLmValid hnClBvNat hnClLeP
        hclLits (by rwa [hclPL]) hinfoPtrFit hmCertI3 hmEntI3 (hret0 mI3 (uncarveWork o0p o1p (scr
        + 128#64) o0p nLitsBv clWsP mI3 hclPL hmI3Full)) hNext
    · have hmSkip : (bytes dimPtr dimBytes ⋆ (RdimRest ⋆ region scr 80 ⋆ array (t := i64) (scr +
          80#64) [o0c, o1c] ⋆ array (t := i64) (scr + 96#64) [i0c, i1c, i2c] ⋆ array (t := i64) (scr
          + 128#64) clWsC ⋆ RemScr ⋆ Rfix)) mL := by
        have h1 := hmL; rw [hcertDimEq] at h1; exact sep_cast h1 (by dsimp [scr]; ac_rfl)
      exact wp_lrat_tail_check hSkip hLrat rfl hswLeRem hscrFit hcertFit hdimPtrEq hlratPtrEq rfl
        rfl hdimEndEq (by rw [hsw32Eq, hdimBLen]) (by rw [hsw32Eq, hlratBLen]) (by omega)
        (by omega) hdisjDL hdimFit hlratFit hcurLe hphDim hpcInv hsubArgs hdecLm hLmValid hdimAuxEq
        hcnfEnt hmSkip (uncarveWork o0c o1c i0c i1c i2c clWsC mL hclCL hmL) hQ
#assert_std3 cpc_lrat_formula_entails_cl_wp
#assert_std3 cpc_check_sub_lrat_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
